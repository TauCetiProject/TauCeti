/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Algebra.BigOperators.Expect
import TauCeti.Analysis.MeanInequalities.Expect
import TauCeti.Data.ZMod.Two

/-!
# `L^p` norms on the Boolean cube

For a real exponent `p` and a real function `f` on a finite cube `ι → ZMod 2` with the uniform
probability measure, `cubeNorm p f = (𝔼 x, |f x| ^ p) ^ p⁻¹` is the `L^p` norm of `f`. These
normalized norms are the ones in which the noise operator contracts and in which the
hypercontractive inequality on the cube is stated.

## Main definitions

* `TauCeti.cubeNorm p f`: the `L^p` norm of a real function on the cube.

## Main results

* `TauCeti.cubeNorm_rpow`, `TauCeti.cubeNorm_one`, `TauCeti.cubeNorm_comp_equiv`: basic power,
  `L^1`, and coordinate-reindexing identities for `cubeNorm`.
* `TauCeti.expect_finSucc`, `TauCeti.cubeNorm_finSucc`: splitting expectations and `cubeNorm` on
  `Fin (n + 1) → ZMod 2` along the first coordinate.
* `TauCeti.cubeNorm_le_cubeNorm`: for `0 < p ≤ q`, `cubeNorm p f ≤ cubeNorm q f`, because the
  measure is a probability measure.
* `TauCeti.expect_mul_le_cubeNorm_mul_cubeNorm`: Hölder's inequality for `cubeNorm`.
* `TauCeti.cubeNorm_rpow_le_rpow_mul_rpow`: log-convexity (Lyapunov's inequality) for `cubeNorm`.
* `TauCeti.cubeNorm_add_le`: Minkowski's inequality `cubeNorm p (f + g) ≤ cubeNorm p f +
  cubeNorm p g` for `1 ≤ p`.
* `TauCeti.cubeNorm_walsh`: Walsh characters have norm `1`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 1.4.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `L^p` norm `(𝔼 x, |f x| ^ p) ^ p⁻¹` of a real function on the cube, for the uniform
probability measure. It is a norm for `1 ≤ p`. -/
noncomputable def cubeNorm (p : ℝ) (f : (ι → ZMod 2) → ℝ) : ℝ :=
  (𝔼 x, |f x| ^ p) ^ p⁻¹

lemma cubeNorm_def (p : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f = (𝔼 x, |f x| ^ p) ^ p⁻¹ := (rfl)

lemma cubeNorm_nonneg (p : ℝ) (f : (ι → ZMod 2) → ℝ) : 0 ≤ cubeNorm p f :=
  rpow_nonneg (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) _

/-- The `p`-th power of `cubeNorm p f` equals `𝔼 x, |f x| ^ p` for every real `p`. -/
lemma cubeNorm_rpow (p : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f ^ p = 𝔼 x, |f x| ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [cubeNorm_def]
    exact rpow_inv_rpow (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hp

/-- The `L^1` norm on the Boolean cube is the expectation of the absolute value. -/
@[simp] lemma cubeNorm_one (f : (ι → ZMod 2) → ℝ) : cubeNorm 1 f = 𝔼 x, |f x| := by
  simp [cubeNorm_def]

/-- Reindexing the coordinates of the Boolean cube preserves `cubeNorm`. -/
lemma cubeNorm_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ℝ) (e : ι ≃ κ)
    (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p (fun y : κ → ZMod 2 ↦ f (y ∘ e)) = cubeNorm p f := by
  simp only [cubeNorm_def]
  congr 1
  exact (Fintype.expect_equiv (e.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x ↦ by
    have hcomp : (e.arrowCongr (Equiv.refl (ZMod 2)) x) ∘ e = x :=
      funext fun i ↦ by simp [Equiv.arrowCongr_apply]
    rw [hcomp]).symm

/-- The `L^2` norm squared is the mean square. -/
lemma cubeNorm_two_sq (f : (ι → ZMod 2) → ℝ) : cubeNorm 2 f ^ 2 = 𝔼 x, f x ^ 2 := by
  have h : 0 ≤ 𝔼 x, f x ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [cubeNorm_def, rpow_two, sq_abs]
  exact_mod_cast rpow_inv_natCast_pow h two_ne_zero

/-- A Walsh character has norm `1` in every `L^p`. -/
@[simp] lemma cubeNorm_walsh (p : ℝ) (S : Finset ι) : cubeNorm p (walsh S) = 1 := by
  simp [cubeNorm_def]

/-- The norm is absolutely homogeneous. -/
lemma cubeNorm_smul {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p (c • f) = |c| * cubeNorm p f := by
  simp_rw [cubeNorm_def, Pi.smul_apply, smul_eq_mul, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_expect]
  rw [mul_rpow (rpow_nonneg (abs_nonneg _) _)
      (expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _),
    rpow_rpow_inv (abs_nonneg _) hp]

/-- **Monotonicity in the exponent.** On the cube with its uniform probability measure, the
`L^p` norm increases with `p`. -/
theorem cubeNorm_le_cubeNorm {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm p f ≤ cubeNorm q f := by
  have hq : 0 < q := hp.trans_le hpq
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hA : 0 ≤ 𝔼 x, |f x| ^ p := expect_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _
  -- Jensen's inequality for the convex function `t ↦ t ^ (q / p)` and the uniform weights.
  have hJ : (𝔼 x, |f x| ^ p) ^ (q / p) ≤ 𝔼 x, |f x| ^ q := by
    have h := rpow_arith_mean_le_arith_mean_rpow univ (fun _ ↦ N⁻¹) (fun x ↦ |f x| ^ p)
      (fun _ _ ↦ inv_nonneg.2 hN.le) (by simp [N])
      (fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) ((one_le_div hp).2 hpq)
    simp_rw [← rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne', ← mul_sum] at h
    simpa only [Fintype.expect_eq_sum_div_card, inv_mul_eq_div, N] using h
  calc cubeNorm p f = ((𝔼 x, |f x| ^ p) ^ (q / p)) ^ q⁻¹ := by
        rw [cubeNorm_def, ← rpow_mul hA, div_mul_eq_mul_div, mul_inv_cancel₀ hq.ne', one_div]
    _ ≤ cubeNorm q f := rpow_le_rpow (rpow_nonneg hA _) hJ (inv_nonneg.2 hq.le)

/-- **Hölder's inequality** on the Boolean cube: for conjugate exponents `p` and `q`, the uniform
expectation of `f * g` is at most the product of the `L^p` norm of `f` and the `L^q` norm of
`g`. -/
theorem expect_mul_le_cubeNorm_mul_cubeNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * g x ≤ cubeNorm p f * cubeNorm q g := by
  calc 𝔼 x, f x * g x ≤ 𝔼 x, |f x| * |g x| :=
        expect_le_expect fun x _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ (𝔼 x, |f x| ^ p) ^ (1 / p) * (𝔼 x, |g x| ^ q) ^ (1 / q) :=
        Real.expect_mul_le_rpow_mul_rpow univ hpq (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    _ = cubeNorm p f * cubeNorm q g := by simp only [cubeNorm_def, one_div]

/-- **Log-convexity (Lyapunov's inequality)** for `cubeNorm`: for `0 ≤ p`, `0 ≤ q`, and
`0 ≤ θ ≤ 1`,
`cubeNorm (θ * p + (1 - θ) * q) f ^ (θ * p + (1 - θ) * q) ≤
  cubeNorm p f ^ (θ * p) * cubeNorm q f ^ ((1 - θ) * q)`. -/
theorem cubeNorm_rpow_le_rpow_mul_rpow {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (f : (ι → ZMod 2) → ℝ) :
    cubeNorm (θ * p + (1 - θ) * q) f ^ (θ * p + (1 - θ) * q) ≤
      cubeNorm p f ^ (θ * p) * cubeNorm q f ^ ((1 - θ) * q) := by
  set N : ℝ := (Fintype.card (ι → ZMod 2) : ℝ)
  have hN : 0 ≤ N⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hlyap := Real.lyapunov_inequality_of_nonneg (s := univ) (w := fun _ ↦ N⁻¹)
    (f := fun x ↦ |f x|) (fun _ _ ↦ hN) (fun _ _ ↦ abs_nonneg _) hp hq hθ₀ hθ₁
  have hsum_eq (r : ℝ) : ∑ x : ι → ZMod 2, N⁻¹ * |f x| ^ r = 𝔼 x, |f x| ^ r := by
    rw [← mul_sum, inv_mul_eq_div, Fintype.expect_eq_sum_div_card]
  have hexp_rpow (r t : ℝ) : (𝔼 x, |f x| ^ r) ^ t = cubeNorm r f ^ (t * r) := by
    rw [← cubeNorm_rpow, ← rpow_mul (cubeNorm_nonneg _ _), mul_comm]
  rw [hsum_eq, hsum_eq, hsum_eq, ← cubeNorm_rpow, hexp_rpow, hexp_rpow] at hlyap
  exact hlyap

/-- **Minkowski's inequality** on the cube: for `1 ≤ p`, the `L^p` norm satisfies the triangle
inequality. -/
theorem cubeNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : (ι → ZMod 2) → ℝ) :
    cubeNorm p (f + g) ≤ cubeNorm p f + cubeNorm p g := by
  have hN : (0 : ℝ) < Fintype.card (ι → ZMod 2) := Nat.cast_pos.2 Fintype.card_pos
  have h := Lp_add_le univ f g hp
  simp_rw [cubeNorm_def, Pi.add_apply, Fintype.expect_eq_sum_div_card,
    div_rpow (sum_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _) hN.le, ← add_div, ← one_div]
  gcongr

omit [Fintype ι] [DecidableEq ι] in
/-- Splitting the expectation on `Fin (n + 1) → ZMod 2` along the first coordinate. -/
lemma expect_finSucc (n : ℕ) (h : (Fin (n + 1) → ZMod 2) → ℝ) :
    𝔼 x, h x = ((𝔼 y, h (Fin.cons 0 y)) + (𝔼 y, h (Fin.cons 1 y))) / 2 := by
  have h1 : 𝔼 x, h x = 𝔼 p : ZMod 2 × (Fin n → ZMod 2), h (Fin.cons p.1 p.2) :=
    (Fintype.expect_equiv (Fin.consEquiv fun _ ↦ ZMod 2) _ _ fun p ↦ by
      rw [Fin.consEquiv_apply]).symm
  rw [h1, expect_prod_type, Fintype.expect_eq_sum_div_card, ZMod.sum_univ_two, ZMod.card,
    Nat.cast_ofNat]

omit [Fintype ι] [DecidableEq ι] in
/-- The cube norm on `Fin (n + 1) → ZMod 2` expressed via the two conditional cube norms on
`Fin n → ZMod 2`. -/
lemma cubeNorm_finSucc (n : ℕ) (p : ℝ) (f : (Fin (n + 1) → ZMod 2) → ℝ) :
    cubeNorm p f =
      ((cubeNorm p (fun y ↦ f (Fin.cons 0 y)) ^ p +
        cubeNorm p (fun y ↦ f (Fin.cons 1 y)) ^ p) / 2) ^ p⁻¹ := by
  rw [cubeNorm_rpow, cubeNorm_rpow, cubeNorm_def, expect_finSucc]

end TauCeti
