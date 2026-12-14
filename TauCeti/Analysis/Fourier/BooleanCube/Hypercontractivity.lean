/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Fourier.BooleanCube.TwoPoint

/-!
# Hypercontractivity on the Boolean cube

This file proves the Bonami–Beckner hypercontractive inequality for the noise operator on the
Boolean cube `ι → ZMod 2`, together with its standard consequences: moment bounds for functions
of bounded Walsh degree, small-set noise sensitivity, and the level-`k` Fourier weight inequalities.

## Main results

* `TauCeti.expect_mul_le_cubeNorm_mul_cubeNorm`: Hölder's inequality for `cubeNorm`.
* `TauCeti.expect_mul_noise_le_cubeNorm_mul_cubeNorm`: the two-function hypercontractive
  inequality `𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g` for `0 ≤ r`,
  `0 ≤ s`, `|ρ| ≤ 1`, and `ρ ^ 2 ≤ r * s`.
* `TauCeti.cubeNorm_noise_le`: **Bonami–Beckner hypercontractivity** on the Boolean cube:
  for `p ≤ q` with `1 < q` and `ρ ^ 2 * (q - 1) ≤ p - 1`, `cubeNorm q (noise ρ f) ≤ cubeNorm p f`.
* `TauCeti.cubeNorm_le_of_degree_le`: for `2 ≤ q` and a function `f` of Walsh degree at most `k`,
  `cubeNorm q f ≤ (q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f`.
* `TauCeti.cubeNorm_two_le_of_degree_le`: for `0 < p ≤ 2` and a function `f` of Walsh degree at
  most `k`, `cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f`.
* `TauCeti.noiseStability_le_rpow`: **small-set noise sensitivity**: for `0 ≤ ρ ≤ 1` and
  `∀ x, |f x| ≤ 1` (in particular for functions taking values in `{-1, 0, 1}` or `{0, 1}`),
  `noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ))`.
* `TauCeti.sum_sq_walshCoeff_le_of_card_le`: **level-`k` inequality**: for `∀ x, |f x| ≤ 1` and
  `(k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹`, the Fourier weight on sets of size at most `k` is at
  most `(2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2`.

## Implementation notes

The proof of `cubeNorm_noise_le` proceeds via the two-function form on `Fin n → ZMod 2` by
induction on `n`, conditioning on the first coordinate and invoking Bonami's two-point inequality
(`TauCeti.twoPointNorm_mul_le`) together with two-point Hölder duality
(`TauCeti.mul_add_mul_le_twoPointNorm_mul_twoPointNorm`), then transporting to an arbitrary finite
index type `ι` via `Fintype.equivFin ι`. Duality with the extremal dual function
`x ↦ sign (noise ρ f x) * |noise ρ f x| ^ (q - 1)` recovers `cubeNorm_noise_le` directly for all
`p ≤ q`, `1 < q`, and `ρ ^ 2 * (q - 1) ≤ p - 1`, without splitting the sign of `ρ` or `p = 1`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapters 9 and 10: Theorems 9.21, 9.22, Section 9.4 (Two-Function
  Hypercontractivity Induction), Section 9.5 (Small-Set Expansion and Level-k Inequalities),
  Section 10.1 (Hypercontractivity and Two-Function Hypercontractivity, Proposition 10.4).
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of Computing
  Library, Graduate Surveys 1 (2008), Theorem 4.1 and Corollary 4.2.
* A. Bonami, *Étude des coefficients de Fourier des fonctions de `L^p(G)`*, Annales de
  l'Institut Fourier 20 (1970).
-/

public section

open Filter Finset Real Topology
open scoped BigOperators

namespace TauCeti

/-! ### One-dimensional and inductive two-function helpers -/

/-- The `p`-th power of `cubeNorm p f` equals `𝔼 x, |f x| ^ p` for `p ≠ 0`. -/
private lemma cubeNorm_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : p ≠ 0)
    (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f ^ p = 𝔼 x, |f x| ^ p := by
  rw [cubeNorm_def]
  exact rpow_inv_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hp

/-- The `L^1` norm on the Boolean cube is the expectation of the absolute value. -/
private lemma cubeNorm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ℝ) :
    cubeNorm 1 f = 𝔼 x, |f x| := by
  simp [cubeNorm_def]

/-- The one-dimensional two-function hypercontractive inequality: for `0 < r`, `r * s ≤ 1`, and
`ρ ^ 2 ≤ r * s`, the noisy inner product on `{0, 1}` is bounded by the product of the `L^(1+r)`
and `L^(1+s)` norms. -/
private lemma twoPoint_twoFunction_le {r s ρ : ℝ} (hr : 0 < r) (hrs : r * s ≤ 1)
    (hρ : ρ ^ 2 ≤ r * s) (u₀ u₁ v₀ v₁ : ℝ) :
    ((1 + ρ) / 2 * (u₀ * v₀) + (1 - ρ) / 2 * (u₀ * v₁) +
      (1 - ρ) / 2 * (u₁ * v₀) + (1 + ρ) / 2 * (u₁ * v₁)) / 2 ≤
      ((|u₀| ^ (1 + r) + |u₁| ^ (1 + r)) / 2) ^ (1 + r)⁻¹ *
        ((|v₀| ^ (1 + s) + |v₁| ^ (1 + s)) / 2) ^ (1 + s)⁻¹ := by
  set p := 1 + r
  set q := (1 + r) / r
  have hpq : p.HolderConjugate q := by
    rw [holderConjugate_iff_eq_conjExponent (by linarith)]
    simp [p, q]
  have hsq : 1 + s ≤ q := by
    rw [le_div_iff₀ hr]
    nlinarith
  have hq₁ : 1 < q := by
    rw [one_lt_div hr]
    linarith
  have hρq : ρ ^ 2 * (q - 1) ≤ (1 + s) - 1 := by
    have hqsub : q - 1 = 1 / r := by
      simp only [q]
      field_simp
      ring
    rw [hqsub, add_sub_cancel_left, mul_one_div, div_le_iff₀ hr]
    linarith
  set a := (u₀ + u₁) / 2
  set b := (u₀ - u₁) / 2
  set c := (v₀ + v₁) / 2
  set d := (v₀ - v₁) / 2
  have hlhs : ((1 + ρ) / 2 * (u₀ * v₀) + (1 - ρ) / 2 * (u₀ * v₁) +
      (1 - ρ) / 2 * (u₁ * v₀) + (1 + ρ) / 2 * (u₁ * v₁)) / 2 = a * c + b * (ρ * d) := by
    simp only [a, b, c, d]
    ring
  have hab₁ : a + b = u₀ := by simp only [a, b]; ring
  have hab₂ : a - b = u₁ := by simp only [a, b]; ring
  have hcd₁ : c + d = v₀ := by simp only [c, d]; ring
  have hcd₂ : c - d = v₁ := by simp only [c, d]; ring
  have hu : twoPointNorm p a b = ((|u₀| ^ p + |u₁| ^ p) / 2) ^ p⁻¹ := by
    rw [twoPointNorm_def, hab₁, hab₂]
  have hv : twoPointNorm (1 + s) c d =
      ((|v₀| ^ (1 + s) + |v₁| ^ (1 + s)) / 2) ^ (1 + s)⁻¹ := by
    rw [twoPointNorm_def, hcd₁, hcd₂]
  rw [hlhs, ← hu, ← hv]
  exact (mul_add_mul_le_twoPointNorm_mul_twoPointNorm hpq a b c (ρ * d)).trans
    (mul_le_mul_of_nonneg_left (twoPointNorm_mul_le hsq hq₁ hρq c d) (twoPointNorm_nonneg _ _ _))

/-- Splitting the expectation on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
private lemma expect_finSucc (n : ℕ) (h : (Fin (n + 1) → ZMod 2) → ℝ) :
    𝔼 x, h x = ((𝔼 y, h (Fin.cons 0 y)) + (𝔼 y, h (Fin.cons 1 y))) / 2 := by
  let e : ZMod 2 × (Fin n → ZMod 2) ≃ (Fin (n + 1) → ZMod 2) := Fin.consEquiv (fun _ ↦ ZMod 2)
  have hsum : ∑ x, h x = (∑ y, h (Fin.cons 0 y)) + (∑ y, h (Fin.cons 1 y)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
    rfl
  have hcard : (Fintype.card (Fin (n + 1) → ZMod 2) : ℝ) =
      2 * (Fintype.card (Fin n → ZMod 2) : ℝ) := by
    rw [Fintype.card_congr e.symm, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    norm_num
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, hsum, hcard]
  ring

/-- Factoring the noise operator on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
private lemma noise_finSucc (n : ℕ) (ρ : ℝ) (g : (Fin (n + 1) → ZMod 2) → ℝ)
    (b : ZMod 2) (y : Fin n → ZMod 2) :
    noise ρ g (Fin.cons b y) =
      ((1 + ρ * (-1) ^ (b + 0).val) / 2) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y +
      ((1 + ρ * (-1) ^ (b + 1).val) / 2) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y := by
  rw [noise_def]
  let e : ZMod 2 × (Fin n → ZMod 2) ≃ (Fin (n + 1) → ZMod 2) := Fin.consEquiv (fun _ ↦ ZMod 2)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have h2 : ∀ F : ZMod 2 → ℝ, ∑ c : ZMod 2, F c = F 0 + F 1 := fun F ↦ by
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
  rw [h2]
  congr 1 <;>
  · simp only [e, Fin.consEquiv_apply, noise_def, mul_sum, noiseKernel_def, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    refine sum_congr rfl fun z _ ↦ by ring

/-- The cube norm on `Fin (n + 1) → ZMod 2` expressed via the two conditional cube norms on
`Fin n → ZMod 2`. -/
private lemma cubeNorm_finSucc (n : ℕ) {p : ℝ} (hp : 0 < p) (f : (Fin (n + 1) → ZMod 2) → ℝ) :
    cubeNorm p f =
      ((|cubeNorm p (fun y ↦ f (Fin.cons 0 y))| ^ p +
        |cubeNorm p (fun y ↦ f (Fin.cons 1 y))| ^ p) / 2) ^ p⁻¹ := by
  rw [abs_of_nonneg (cubeNorm_nonneg _ _), abs_of_nonneg (cubeNorm_nonneg _ _),
    cubeNorm_rpow hp.ne', cubeNorm_rpow hp.ne', cubeNorm_def, expect_finSucc]

/-- Expanding `𝔼 x, f x * noise ρ g x` on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
private lemma expect_mul_noise_finSucc (n : ℕ) (ρ : ℝ) (f g : (Fin (n + 1) → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x =
      ((1 + ρ) / 2 * (𝔼 y, f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
        (1 - ρ) / 2 * (𝔼 y, f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y) +
        (1 - ρ) / 2 * (𝔼 y, f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
        (1 + ρ) / 2 * (𝔼 y, f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y)) / 2 := by
  rw [expect_finSucc]
  have hval0 (y : Fin n → ZMod 2) : f (Fin.cons 0 y) * noise ρ g (Fin.cons 0 y) =
      (1 + ρ) / 2 * (f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
      (1 - ρ) / 2 * (f (Fin.cons 0 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y) := by
    rw [noise_finSucc, show ((0 : ZMod 2) + 0).val = 0 by decide,
      show ((0 : ZMod 2) + 1).val = 1 by decide]
    ring
  have hval1 (y : Fin n → ZMod 2) : f (Fin.cons 1 y) * noise ρ g (Fin.cons 1 y) =
      (1 - ρ) / 2 * (f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 0 z)) y) +
      (1 + ρ) / 2 * (f (Fin.cons 1 y) * noise ρ (fun z ↦ g (Fin.cons 1 z)) y) := by
    rw [noise_finSucc, show ((1 : ZMod 2) + 0).val = 1 by decide,
      show ((1 : ZMod 2) + 1).val = 0 by decide]
    ring
  simp_rw [hval0, hval1, expect_add_distrib, ← mul_expect]
  ring

/-- Two-function hypercontractivity on `Fin n → ZMod 2` for `0 < r`, `0 < s`, `r * s ≤ 1`,
and `ρ ^ 2 ≤ r * s`, proved by induction on the dimension `n`. -/
private lemma expect_mul_noise_le_fin {r s ρ : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s ≤ 1)
    (hρ : ρ ^ 2 ≤ r * s) : ∀ (n : ℕ) (f g : (Fin n → ZMod 2) → ℝ),
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g
  | 0, f, g => by
    have hr0 : 0 < 1 + r := by linarith
    have hs0 : 0 < 1 + s := by linarith
    rw [noise_of_isEmpty, Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one, cubeNorm_def, cubeNorm_def, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Fintype.sum_unique, Fintype.card_unique,
      Nat.cast_one, div_one, div_one, rpow_rpow_inv (abs_nonneg _) hr0.ne',
      rpow_rpow_inv (abs_nonneg _) hs0.ne']
    exact (le_abs_self _).trans_eq (abs_mul _ _)
  | n + 1, f, g => by
    have hρabs : |ρ| ≤ 1 := (sq_le_one_iff_abs_le_one ρ).1 (hρ.trans hrs)
    have h1 : 0 ≤ (1 + ρ) / 2 := by linarith [(abs_le.1 hρabs).1]
    have h2 : 0 ≤ (1 - ρ) / 2 := by linarith [(abs_le.1 hρabs).2]
    set f₀ : (Fin n → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 0 y)
    set f₁ : (Fin n → ZMod 2) → ℝ := fun y ↦ f (Fin.cons 1 y)
    set g₀ : (Fin n → ZMod 2) → ℝ := fun y ↦ g (Fin.cons 0 y)
    set g₁ : (Fin n → ZMod 2) → ℝ := fun y ↦ g (Fin.cons 1 y)
    have ih00 := expect_mul_noise_le_fin hr hs hrs hρ n f₀ g₀
    have ih01 := expect_mul_noise_le_fin hr hs hrs hρ n f₀ g₁
    have ih10 := expect_mul_noise_le_fin hr hs hrs hρ n f₁ g₀
    have ih11 := expect_mul_noise_le_fin hr hs hrs hρ n f₁ g₁
    calc 𝔼 x, f x * noise ρ g x
        ≤ ((1 + ρ) / 2 * (cubeNorm (1 + r) f₀ * cubeNorm (1 + s) g₀) +
            (1 - ρ) / 2 * (cubeNorm (1 + r) f₀ * cubeNorm (1 + s) g₁) +
            (1 - ρ) / 2 * (cubeNorm (1 + r) f₁ * cubeNorm (1 + s) g₀) +
            (1 + ρ) / 2 * (cubeNorm (1 + r) f₁ * cubeNorm (1 + s) g₁)) / 2 := by
          rw [expect_mul_noise_finSucc]
          gcongr
      _ ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
          rw [cubeNorm_finSucc n (by linarith) f, cubeNorm_finSucc n (by linarith) g]
          exact twoPoint_twoFunction_le hr hrs hρ _ _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Hölder's inequality and two-function hypercontractivity -/

/-- **Hölder's inequality** on the Boolean cube: for conjugate exponents `p` and `q`, the uniform
expectation of `f * g` is at most the product of the `L^p` norm of `f` and the `L^q` norm of
`g`. -/
theorem expect_mul_le_cubeNorm_mul_cubeNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * g x ≤ cubeNorm p f * cubeNorm q g := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  have hH := inner_le_Lp_mul_Lq univ f g hpq
  have hpow : (Fintype.card (ι → ZMod 2) : ℝ) ^ p⁻¹ * (Fintype.card (ι → ZMod 2) : ℝ) ^ q⁻¹ =
      Fintype.card (ι → ZMod 2) := by
    rw [← rpow_add hN, hpq.inv_add_inv_eq_one, rpow_one]
  rw [Fintype.expect_eq_sum_div_card, cubeNorm_def, cubeNorm_def,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le,
    div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le,
    div_mul_div_comm, hpow]
  simp only [one_div] at hH
  exact div_le_div_of_nonneg_right hH hN.le

/-- Transporting the noise operator along a bijection of coordinate sets. -/
private lemma noise_comp_piCongr {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (ρ : ℝ)
    (g : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noise ρ (fun y : κ → ZMod 2 ↦ g (y ∘ e)) (x ∘ e.symm) = noise ρ g x := by
  let eC : (ι → ZMod 2) ≃ (κ → ZMod 2) :=
    { toFun := fun z ↦ z ∘ e.symm
      invFun := fun y ↦ y ∘ e
      left_inv := fun z ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun k ↦ by simp }
  rw [noise_def, noise_def, ← Equiv.sum_comp eC]
  refine sum_congr rfl fun y _ ↦ ?_
  have hk : noiseKernel ρ (x ∘ e.symm) (eC y) = noiseKernel ρ x y := by
    rw [noiseKernel_def, noiseKernel_def]
    exact (Fintype.prod_equiv e _ _ fun i ↦ by simp [eC]).symm
  rw [hk]
  congr 1
  exact congrArg g (funext fun i ↦ by simp [eC])

/-- The two-function hypercontractive inequality for strictly positive `r`, `s` with `r * s ≤ 1`,
transported from `Fin (Fintype.card ι)` to an arbitrary finite type `ι`. -/
private lemma expect_mul_noise_le_of_pos {r s ρ : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r * s ≤ 1)
    (hρ : ρ ^ 2 ≤ r * s) (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eC : (ι → ZMod 2) ≃ (Fin (Fintype.card ι) → ZMod 2) :=
    { toFun := fun z ↦ z ∘ e.symm
      invFun := fun y ↦ y ∘ e
      left_inv := fun z ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun k ↦ by simp }
  let f' : (Fin (Fintype.card ι) → ZMod 2) → ℝ := fun y ↦ f (y ∘ e)
  let g' : (Fin (Fintype.card ι) → ZMod 2) → ℝ := fun y ↦ g (y ∘ e)
  have hL : 𝔼 x, f x * noise ρ g x = 𝔼 y, f' y * noise ρ g' y :=
    Fintype.expect_equiv eC _ _ fun x ↦ by
      simp only [f', g', eC, Equiv.coe_fn_mk]
      rw [noise_comp_piCongr e ρ g x]
      congr 2
      exact funext fun i ↦ by simp
  have hNf : cubeNorm (1 + r) f = cubeNorm (1 + r) f' := by
    simp only [cubeNorm_def]
    congr 1
    exact Fintype.expect_equiv eC _ _ fun x ↦ by
      simp only [f', eC, Equiv.coe_fn_mk]
      rw [show (x ∘ e.symm) ∘ e = x from funext fun i ↦ by simp]
  have hNg : cubeNorm (1 + s) g = cubeNorm (1 + s) g' := by
    simp only [cubeNorm_def]
    congr 1
    exact Fintype.expect_equiv eC _ _ fun x ↦ by
      simp only [g', eC, Equiv.coe_fn_mk]
      rw [show (x ∘ e.symm) ∘ e = x from funext fun i ↦ by simp]
  rw [hL, hNf, hNg]
  exact expect_mul_noise_le_fin hr hs hrs hρ (Fintype.card ι) f' g'

/-- The `ρ = 0` case of two-function hypercontractivity:
`𝔼 x, f x * noise 0 g x ≤ ‖f‖_{1+r} ‖g‖_{1+s}` for all `r, s ≥ 0`. -/
private lemma expect_mul_noise_zero_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * noise 0 g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
  calc 𝔼 x, f x * noise 0 g x = (𝔼 x, f x) * (𝔼 y, g y) := by
        simp [noise_zero_left, ← expect_mul]
    _ ≤ |𝔼 x, f x| * |𝔼 y, g y| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ cubeNorm 1 f * cubeNorm 1 g := by
        rw [cubeNorm_one, cubeNorm_one]
        exact mul_le_mul (Finset.abs_expect_le univ f) (Finset.abs_expect_le univ g)
          (abs_nonneg _) (expect_nonneg fun _ _ ↦ abs_nonneg _)
    _ ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g :=
        mul_le_mul (cubeNorm_le_cubeNorm one_pos (by linarith) f)
          (cubeNorm_le_cubeNorm one_pos (by linarith) g)
          (cubeNorm_nonneg _ _) (cubeNorm_nonneg _ _)

/-- **The two-function hypercontractive inequality** on the Boolean cube. For `0 ≤ r`, `0 ≤ s`,
`|ρ| ≤ 1`, and `ρ ^ 2 ≤ r * s`,
`𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g`. -/
theorem expect_mul_noise_le_cubeNorm_mul_cubeNorm {r s ρ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hρ₁ : |ρ| ≤ 1) (hρ : ρ ^ 2 ≤ r * s) (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * noise ρ g x ≤ cubeNorm (1 + r) f * cubeNorm (1 + s) g := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hρ0 : ρ = 0 := by nlinarith [sq_nonneg ρ]
    simpa [hρ0] using expect_mul_noise_zero_le le_rfl hs f g
  rcases hs.eq_or_lt with rfl | hspos
  · have hρ0 : ρ = 0 := by nlinarith [sq_nonneg ρ]
    simpa [hρ0] using expect_mul_noise_zero_le hrpos.le le_rfl f g
  rcases le_or_gt (r * s) 1 with hrs | hrs
  · exact expect_mul_noise_le_of_pos hrpos hspos hrs hρ f g
  · have hr'pos : 0 < s⁻¹ := inv_pos.2 hspos
    have hr'le : s⁻¹ ≤ r := by
      rw [inv_le_iff_one_le_mul₀ hspos]
      exact hrs.le
    have hρsq : ρ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ρ).2 hρ₁
    exact (expect_mul_noise_le_of_pos hr'pos hspos (by rw [inv_mul_cancel₀ hspos.ne'])
      (by rwa [inv_mul_cancel₀ hspos.ne']) f g).trans
      (mul_le_mul_of_nonneg_right (cubeNorm_le_cubeNorm (by linarith) (by linarith) f)
        (cubeNorm_nonneg _ _))

/-! ### Bonami–Beckner hypercontractivity -/

/-- Pointwise dual extremal identities for `h x = sign (u x) * |u x| ^ (q - 1)`. -/
private lemma dual_extremal_pointwise {q q' : ℝ} (hqq' : q.HolderConjugate q') (t : ℝ) :
    ((SignType.sign t : ℝ) * |t| ^ (q - 1)) * t = |t| ^ q ∧
      |(SignType.sign t : ℝ) * |t| ^ (q - 1)| ^ q' = |t| ^ q := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_rpow hqq'.ne_zero, zero_rpow hqq'.sub_one_ne_zero, zero_rpow hqq'.symm.ne_zero]
  have hs : |(SignType.sign t : ℝ)| = 1 := by rcases ht.lt_or_gt with ht | ht <;> simp [ht]
  refine ⟨?_, ?_⟩
  · rw [mul_right_comm, sign_mul_self,
      ← rpow_one_add' (abs_nonneg t) (by linarith [hqq'.lt]), add_sub_cancel]
  · rw [abs_mul, hs, one_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg t) _),
      ← rpow_mul (abs_nonneg t), hqq'.sub_one_mul_conj]

/-- **Bonami–Beckner hypercontractivity** on the Boolean cube. For `p ≤ q` with `1 < q` and
`ρ ^ 2 * (q - 1) ≤ p - 1` (which forces `1 ≤ p` and `|ρ| ≤ 1`), the noise operator `noise ρ` is a
contraction from `L^p` to `L^q`: `cubeNorm q (noise ρ f) ≤ cubeNorm p f`. -/
theorem cubeNorm_noise_le {p q ρ : ℝ} (hpq : p ≤ q) (hq : 1 < q)
    (hρ : ρ ^ 2 * (q - 1) ≤ p - 1) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm q (noise ρ f) ≤ cubeNorm p f := by
  have hp : 1 ≤ p := by linarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 hq.le)]
  have hρ₁ : |ρ| ≤ 1 := (sq_le_one_iff_abs_le_one ρ).1 (by nlinarith)
  set L := cubeNorm q (noise ρ f)
  rcases (cubeNorm_nonneg q (noise ρ f)).eq_or_lt with hL | hL
  · change 0 = L at hL
    rw [← hL]
    exact cubeNorm_nonneg p f
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set q' := q / (q - 1)
  have hqq' : q.HolderConjugate q' := (holderConjugate_iff_eq_conjExponent hq).2 rfl
  set h : (ι → ZMod 2) → ℝ := fun x ↦ (SignType.sign (noise ρ f x) : ℝ) * |noise ρ f x| ^ (q - 1)
  have hLq : L ^ q = 𝔼 x, |noise ρ f x| ^ q := cubeNorm_rpow hq0 _
  have hinner : 𝔼 x, h x * noise ρ f x = L ^ (q - 1) * L := by
    have hpt (x : ι → ZMod 2) : h x * noise ρ f x = |noise ρ f x| ^ q :=
      (dual_extremal_pointwise hqq' (noise ρ f x)).1
    simp_rw [hpt]
    rw [← hLq, ← rpow_add_one hL.ne', sub_add_cancel]
  have hnorm : cubeNorm q' h = L ^ (q - 1) := by
    have hexp : q * q'⁻¹ = q - 1 := by
      rw [← hqq'.one_sub_inv, mul_sub, mul_one, mul_inv_cancel₀ hq0]
    have hpt (x : ι → ZMod 2) : |h x| ^ q' = |noise ρ f x| ^ q :=
      (dual_extremal_pointwise hqq' (noise ρ f x)).2
    rw [cubeNorm_def]
    simp_rw [hpt]
    rw [← hLq, ← rpow_mul hL.le, hexp]
  have hr : 0 ≤ q' - 1 := sub_nonneg.2 hqq'.symm.lt.le
  have hq'sub : q' - 1 = 1 / (q - 1) := by
    simp only [q']
    field_simp
    ring
  have hρrs : ρ ^ 2 ≤ (q' - 1) * (p - 1) := by
    rw [hq'sub, one_div_mul_eq_div, le_div_iff₀ hq1]
    exact hρ
  have key : L ^ (q - 1) * L ≤ L ^ (q - 1) * cubeNorm p f := by
    rw [← hinner, ← hnorm]
    simpa only [add_sub_cancel] using
      expect_mul_noise_le_cubeNorm_mul_cubeNorm hr (sub_nonneg.2 hp) hρ₁ hρrs h f
  exact le_of_mul_le_mul_left key (rpow_pos_of_pos hL _)

/-! ### Moments of functions of bounded degree -/

/-- **Moment comparison for bounded-degree functions (`q ≥ 2`).** If every Walsh coefficient of `f`
on sets of size greater than `k` vanishes, then `cubeNorm q f ≤ (q - 1) ^ (k / 2) * cubeNorm 2 f`
for every `q ≥ 2`. -/
theorem cubeNorm_le_of_degree_le {q : ℝ} (hq : 2 ≤ q) (k : ℕ)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm q f ≤ (q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f := by
  have hq1 : 1 ≤ q - 1 := by linarith
  have hq1pos : 0 < q - 1 := by linarith
  set r := √(q - 1)
  have hrpos : 0 < r := sqrt_pos.2 hq1pos
  have hr_sq : r ^ 2 = q - 1 := sq_sqrt hq1pos.le
  set g : (ι → ZMod 2) → ℝ := fun x ↦ ∑ S, r ^ #S * walshCoeff f S * walsh S x
  have hgcoeff (S : Finset ι) : walshCoeff g S = r ^ #S * walshCoeff f S := by
    have h := walshCoeff_sum_walsh_smul_finset univ (fun T ↦ T) (fun T ↦ r ^ #T * walshCoeff f T) S
    simpa [g, smul_eq_mul, mul_comm] using h
  have hnoise : noise r⁻¹ g = f := by
    apply walshCoeff_injective
    ext S
    rw [walshCoeff_noise, hgcoeff, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hrpos.ne', one_pow,
      one_mul]
  have hstep : cubeNorm q f ≤ cubeNorm 2 g := by
    rw [← hnoise]
    refine cubeNorm_noise_le hq (by linarith) ?_ g
    rw [inv_pow, hr_sq, inv_mul_cancel₀ hq1pos.ne']
    norm_num
  have hsq : cubeNorm 2 g ^ 2 ≤ ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ 2 := by
    have hpow : ((q - 1) ^ ((k : ℝ) / 2)) ^ 2 = (q - 1) ^ k := by
      rw [← rpow_natCast, ← rpow_mul hq1pos.le]
      norm_cast
      rw [div_mul_cancel₀ _ two_ne_zero, rpow_natCast]
    rw [mul_pow, hpow, cubeNorm_two_sq, cubeNorm_two_sq, expect_sq_eq_sum_sq_walshCoeff,
      expect_sq_eq_sum_sq_walshCoeff, mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rw [hgcoeff, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul, hr_sq]
    by_cases hS : #S ≤ k
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hS) (sq_nonneg _)
    · rw [hf S (by omega)]
      simp
  exact hstep.trans
    (le_of_sq_le_sq hsq (mul_nonneg (rpow_nonneg hq1pos.le _) (cubeNorm_nonneg _ _)))

/-- Rescaling the exponent inside `cubeNorm`: for `t > 0` and `r ≠ 0`,
`cubeNorm t⁻¹ (fun x ↦ |f x| ^ (t * r)) = cubeNorm r f ^ (t * r)`. -/
private lemma cubeNorm_rpow_abs {t r : ℝ} (ht : 0 < t) (hr : r ≠ 0) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm t⁻¹ (fun x ↦ |f x| ^ (t * r)) = cubeNorm r f ^ (t * r) := by
  rw [cubeNorm_def, cubeNorm_def,
    ← rpow_mul (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
    inv_inv, inv_mul_eq_div, mul_div_cancel_right₀ _ hr]
  congr 1
  refine expect_congr rfl fun x _ ↦ ?_
  rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), ← rpow_mul (abs_nonneg _),
    mul_comm t r, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]

/-- Hölder log-convexity interpolation between `p < 2` and `q > 2` on the Boolean cube:
`cubeNorm 2 f ^ 2 ≤ cubeNorm p f ^ (θ * p) * cubeNorm q f ^ ((1 - θ) * q)` for
`θ = (q - 2) / (q - p)`. -/
private lemma cubeNorm_two_sq_le_mul {p q : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hq₂ : 2 < q)
    (f : (ι → ZMod 2) → ℝ) :
    cubeNorm 2 f ^ 2 ≤
      cubeNorm p f ^ ((q - 2) / (q - p) * p) * cubeNorm q f ^ ((2 - p) / (q - p) * q) := by
  set θ := (q - 2) / (q - p)
  have hqp : 0 < q - p := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hqp
  have hθ1 : θ < 1 := (div_lt_one hqp).2 (by linarith)
  have h1θ : 1 - θ = (2 - p) / (q - p) := by
    simp only [θ]
    field_simp [hqp.ne']
    ring
  have h1θpos : 0 < 1 - θ := sub_pos.2 hθ1
  have hconj : (θ⁻¹).HolderConjugate (1 - θ)⁻¹ := by
    rw [holderConjugate_iff]
    exact ⟨(one_lt_inv₀ hθ0).2 hθ1, by simp⟩
  have hsplit (x : ι → ZMod 2) :
      |f x| ^ (2 : ℝ) = |f x| ^ (θ * p) * |f x| ^ ((1 - θ) * q) := by
    rw [← rpow_add' (abs_nonneg _)]
    · congr 1
      rw [h1θ]
      simp only [θ]
      field_simp [hqp.ne']
      ring
    · linarith [mul_pos hθ0 hp, mul_pos h1θpos (show (0 : ℝ) < q by linarith)]
  have hbase := expect_mul_le_cubeNorm_mul_cubeNorm hconj
    (fun x ↦ |f x| ^ (θ * p)) (fun x ↦ |f x| ^ ((1 - θ) * q))
  have hL : 𝔼 x, |f x| ^ (θ * p) * |f x| ^ ((1 - θ) * q) = cubeNorm 2 f ^ 2 := by
    rw [cubeNorm_two_sq]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [← hsplit x, rpow_two, sq_abs]
  rw [← h1θ, ← hL, ← cubeNorm_rpow_abs hθ0 hp.ne' f,
    ← cubeNorm_rpow_abs h1θpos (by linarith : q ≠ 0) f]
  exact hbase

/-- Exponential upper bound for the interpolation factor at `q = 2 + ε`. -/
private lemma one_add_rpow_le_exp_of_pos {p ε : ℝ} (hp : 0 < p) (hp₂ : p < 2) (hε : 0 < ε)
    (k : ℕ) :
    (1 + ε) ^ ((2 - p) / (2 + ε - p) * (2 + ε) * (k : ℝ) / (2 * (ε / (2 + ε - p)) * p)) ≤
      Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) := by
  have hqp0 : 2 + ε - p ≠ 0 := by linarith
  have hratio : ε * ((2 - p) / (2 + ε - p) * (2 + ε) * (k : ℝ) /
      (2 * (ε / (2 + ε - p)) * p)) = (2 - p) * (2 + ε) * k / (2 * p) := by
    field_simp [hqp0, hε.ne', hp.ne']
  have hexp_nonneg : 0 ≤ (2 - p) / (2 + ε - p) * (2 + ε) * (k : ℝ) /
      (2 * (ε / (2 + ε - p)) * p) := by
    have : 0 < 2 - p := by linarith
    have : 0 < 2 + ε - p := by linarith
    positivity
  calc (1 + ε) ^ ((2 - p) / (2 + ε - p) * (2 + ε) * (k : ℝ) / (2 * (ε / (2 + ε - p)) * p))
      ≤ (Real.exp ε) ^ ((2 - p) / (2 + ε - p) * (2 + ε) * (k : ℝ) /
          (2 * (ε / (2 + ε - p)) * p)) :=
        rpow_le_rpow (by linarith) (by linarith [add_one_le_exp ε]) hexp_nonneg
    _ = Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) := by rw [← exp_mul, hratio]

/-- Interpolation step for `cubeNorm_two_le_of_degree_le`: for `0 < p < 2`, `ε > 0`, and `f` of
degree at most `k`, `cubeNorm 2 f ≤ exp ((2 - p) * (2 + ε) * k / (2 * p)) * cubeNorm p f`. -/
private lemma cubeNorm_two_le_exp_of_pos {p ε : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hε : 0 < ε) (k : ℕ) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) * cubeNorm p f := by
  rcases (cubeNorm_nonneg 2 f).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (exp_pos _).le (cubeNorm_nonneg _ _)
  set q := 2 + ε
  set θ := ε / (q - p)
  set η := (2 - p) / (q - p)
  have hqp : 0 < q - p := by linarith
  have hθ0 : 0 < θ := div_pos hε hqp
  have hη0 : 0 < η := div_pos (by linarith) hqp
  have hH : cubeNorm 2 f ^ 2 ≤ cubeNorm p f ^ (θ * p) * cubeNorm q f ^ (η * q) := by
    simpa [q, θ, η] using cubeNorm_two_sq_le_mul hp hp₂ (show (2 : ℝ) < q by linarith) f
  have hdeg := cubeNorm_le_of_degree_le (show (2 : ℝ) ≤ q by linarith) k hf
  have hsum2 : θ * p + η * q = 2 := by
    simp only [θ, η, q]
    field_simp [(by linarith : 2 + ε - p ≠ 0)]
    ring
  have hstep : cubeNorm 2 f ^ (θ * p) * cubeNorm 2 f ^ (η * q) ≤
      (cubeNorm p f ^ (θ * p) * (1 + ε) ^ (η * q * (k : ℝ) / 2)) * cubeNorm 2 f ^ (η * q) := by
    rw [← rpow_add hpos, hsum2, rpow_two]
    have h1 : cubeNorm q f ^ (η * q) ≤ ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ (η * q) :=
      rpow_le_rpow (cubeNorm_nonneg _ _) hdeg (by positivity)
    calc cubeNorm 2 f ^ 2
        ≤ cubeNorm p f ^ (θ * p) * ((q - 1) ^ ((k : ℝ) / 2) * cubeNorm 2 f) ^ (η * q) :=
          hH.trans (mul_le_mul_of_nonneg_left h1 (rpow_nonneg (cubeNorm_nonneg _ _) _))
      _ = (cubeNorm p f ^ (θ * p) * (1 + ε) ^ (η * q * (k : ℝ) / 2)) * cubeNorm 2 f ^ (η * q) := by
          rw [mul_rpow (rpow_nonneg (by linarith) _) hpos.le, ← rpow_mul (by linarith),
            show q - 1 = 1 + ε by simp only [q]; ring, ← mul_assoc,
            show (k : ℝ) / 2 * (η * q) = η * q * (k : ℝ) / 2 by ring]
  have hpow : cubeNorm 2 f ^ (θ * p) ≤
      (cubeNorm p f * (1 + ε) ^ (η * q * (k : ℝ) / (2 * θ * p))) ^ (θ * p) := by
    rw [mul_rpow (cubeNorm_nonneg _ _) (rpow_nonneg (by linarith) _), ← rpow_mul (by linarith),
      show η * q * (k : ℝ) / (2 * θ * p) * (θ * p) = η * q * (k : ℝ) / 2 by
        field_simp [(mul_pos hθ0 hp).ne']]
    exact le_of_mul_le_mul_right hstep (rpow_pos_of_pos hpos _)
  have hmain : cubeNorm 2 f ≤ (1 + ε) ^ (η * q * (k : ℝ) / (2 * θ * p)) * cubeNorm p f := by
    have h1 := rpow_le_rpow (rpow_nonneg hpos.le _) hpow (inv_nonneg.2 (mul_pos hθ0 hp).le)
    rw [rpow_rpow_inv hpos.le (mul_pos hθ0 hp).ne',
      rpow_rpow_inv (mul_nonneg (cubeNorm_nonneg _ _) (rpow_nonneg (by linarith) _))
        (mul_pos hθ0 hp).ne', mul_comm] at h1
    exact h1
  exact hmain.trans (mul_le_mul_of_nonneg_right (one_add_rpow_le_exp_of_pos hp hp₂ hε k)
    (cubeNorm_nonneg _ _))

/-- **Reverse moment comparison for bounded-degree functions (`0 < p ≤ 2`).** If every Walsh
coefficient of `f` on sets of size greater than `k` vanishes, then
`cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f`. In particular, for `p = 1`,
`cubeNorm 2 f ≤ Real.exp k * cubeNorm 1 f`. -/
theorem cubeNorm_two_le_of_degree_le {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (k : ℕ)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ S : Finset ι, k < #S → walshCoeff f S = 0) :
    cubeNorm 2 f ≤ Real.exp ((2 / p - 1) * k) * cubeNorm p f := by
  rcases hp₂.eq_or_lt with rfl | hplt
  · norm_num
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp ((2 - p) * (2 + ε) * k / (2 * p)) * cubeNorm p f)
      (𝓝[>] 0) (𝓝 (Real.exp ((2 / p - 1) * k) * cubeNorm p f)) := by
    have heq : (2 - p) * (2 + 0) * (k : ℝ) / (2 * p) = (2 / p - 1) * k := by
      field_simp [hp₀.ne']
      ring
    rw [← heq]
    refine Continuous.tendsto ?_ 0 |>.mono_left nhdsWithin_le_nhds
    fun_prop
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact cubeNorm_two_le_exp_of_pos hp₀ hplt hε k hf

/-! ### Small-set noise sensitivity and level-`k` inequalities -/

/-- **Small sets are noise sensitive.** For `0 ≤ ρ ≤ 1` and a function `f` with `|f x| ≤ 1`
everywhere (in particular, with values in `{-1, 0, 1}` or `{0, 1}`),
`noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ))`. -/
theorem noiseStability_le_rpow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
  have h1ρ : 1 ≤ 1 + ρ := by linarith
  have hhc : cubeNorm 2 (noise √ρ f) ≤ cubeNorm (1 + ρ) f :=
    cubeNorm_noise_le (by linarith) one_lt_two (by rw [sq_sqrt hρ₀]; linarith) f
  have hpow : cubeNorm (1 + ρ) f ^ 2 = (𝔼 x, |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := by
    rw [cubeNorm_def, ← rpow_natCast,
      ← rpow_mul (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)]
    congr 1
    push_cast
    ring
  calc noiseStability ρ f = cubeNorm 2 (noise √ρ f) ^ 2 :=
        noiseStability_eq_cubeNorm_sq (sq_sqrt hρ₀) f
    _ ≤ cubeNorm (1 + ρ) f ^ 2 :=
        pow_le_pow_left₀ (cubeNorm_nonneg _ _) hhc 2
    _ = (𝔼 x, |f x| ^ (1 + ρ)) ^ (2 / (1 + ρ)) := hpow
    _ ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
        refine rpow_le_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)
          (expect_le_expect fun x _ ↦ ?_) (by positivity)
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' (abs_nonneg (f x)) (hf x)
          zero_le_one h1ρ

/-- **Level-`k` inequality.** For `f` with `|f x| ≤ 1` everywhere (in particular, with values in
`{0, 1}` or `{-1, 0, 1}`) and `(k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹`, the Fourier weight on sets
of size at most `k` is at most
`(2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2`. -/
theorem sum_sq_walshCoeff_le_of_card_le {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (k : ℕ) (hkα : (k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹) :
    ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤
      (2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2 := by
  set α := 𝔼 x, |f x|
  have hα0 : 0 ≤ α := expect_nonneg fun _ _ ↦ abs_nonneg _
  have hα1 : α ≤ 1 := (expect_le_expect fun x _ ↦ hf x).trans_eq (by simp [expect_const])
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hfilter : ({S : Finset ι | #S ≤ 0} : Finset (Finset ι)) = {∅} := by
      ext S
      simp
    rw [hfilter, sum_singleton, walshCoeff_empty, pow_zero, one_mul]
    exact sq_le_sq.2 (by rw [abs_of_nonneg hα0]; exact Finset.abs_expect_le univ f)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlogpos : 0 < Real.log α⁻¹ := by linarith
  have hαpos : 0 < α := by
    rcases hα0.eq_or_lt with h | h
    · simp [← h] at hlogpos
    · exact h
  set ρ := (k : ℝ) / (2 * Real.log α⁻¹)
  have hρpos : 0 < ρ := div_pos hkpos (by linarith)
  have hρle : ρ ≤ 1 := (div_le_one (by linarith)).2 hkα
  have hstab : ρ ^ k * ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤ noiseStability ρ f := by
    rw [mul_sum, noiseStability_eq_sum]
    refine (sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρpos.le hρle (mem_filter.1 hS).2) (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun S ↦ mul_nonneg (pow_nonneg hρpos.le _) (sq_nonneg _))
  have hrpow : α ^ (2 / (1 + ρ)) ≤ Real.exp k * α ^ 2 := by
    have hexp_le : 2 - 2 * ρ ≤ 2 / (1 + ρ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ρ]
    refine (rpow_le_rpow_of_exponent_ge hαpos hα1 hexp_le).trans_eq ?_
    rw [rpow_def_of_pos hαpos, show (2 : ℝ) - 2 * ρ = -(2 * ρ) + 2 by ring, mul_add, exp_add]
    congr 1
    · rw [mul_neg, ← neg_mul, ← log_inv, mul_comm, show 2 * ρ * Real.log α⁻¹ = k by
        simp only [ρ]
        rw [mul_right_comm, mul_div_cancel₀ _ (by positivity)]]
    · rw [← rpow_def_of_pos hαpos, rpow_two]
  have hdiv : ∑ S with #S ≤ k, walshCoeff f S ^ 2 ≤ (ρ⁻¹) ^ k * (Real.exp k * α ^ 2) := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hρpos k), mul_comm]
    exact hstab.trans ((noiseStability_le_rpow hρpos.le hρle hf).trans hrpow)
  refine hdiv.trans_eq ?_
  rw [← mul_assoc, show Real.exp (k : ℝ) = Real.exp 1 ^ k by rw [← Real.exp_natCast_mul, mul_one],
    ← mul_pow]
  congr 2
  simp only [ρ]
  field_simp

end TauCeti
