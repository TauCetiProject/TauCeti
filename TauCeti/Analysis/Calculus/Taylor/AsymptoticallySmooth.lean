/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Taylor approximation of asymptotically smooth kernels

A kernel `κ : E → E → F` on a real normed space is **asymptotically smooth** on `X × Y` if it is
smooth off the diagonal and its directional derivatives in the first variable satisfy
`‖D^p κ(·, y)(x) (t, …, t)‖ ≤ C p! p ^ ρ γ ^ p ‖x - y‖ ^ (-p - s)` for `p ≥ 1`, unit vectors `t`,
`x ∈ X`, `y ∈ Y` and `x ≠ y`. An example is the logarithmic kernel `log ‖x - y‖` in the plane
(Hackbusch, Example 4.16).

If `X` is star-shaped about `x₀`, within distance `R` of `x₀` and at distance at least `δ > 0` from
`Y`, then the Taylor polynomial of degree `n` of `κ(·, y)` about `x₀` approximates `κ(x, y)` on
`X × Y` with error at most `C (n + 1) ^ ρ (γ R / δ) ^ (n + 1) δ ^ (-s)`, when `n + 1 + s ≥ 0`. On a
space of dimension `d` this approximation is separable: it is a sum of `r = (n + d).choose d`
products of a function of `x` and a function of `y`. If `γ R / δ ≤ η < 1`, the error decays like
`exp (-c r ^ (1 / d))` in the number `r` of terms.

## Main declarations

* `TauCeti.IsAsymptoticallySmooth`: asymptotically smooth kernels, with
  `TauCeti.IsAsymptoticallySmooth.mono`, `TauCeti.IsAsymptoticallySmooth.add` and
  `TauCeti.IsAsymptoticallySmooth.const_smul`.
* `TauCeti.IsAsymptoticallySmooth.contDiffAt`: smoothness in the first variable off the diagonal.
* `TauCeti.IsAsymptoticallySmooth.mul_pow_nonneg`: the sign of the constants.
* `TauCeti.IsAsymptoticallySmooth.norm_iteratedFDeriv_apply_le`: the derivative bound for
  directions of any length.
* `TauCeti.exists_taylorPolynomial_kernel_eq_sum_smul`: separability of the Taylor polynomials of
  a kernel.
* `TauCeti.IsAsymptoticallySmooth.norm_sub_taylorPolynomial_le`: the Taylor error bound.
* `TauCeti.exists_norm_sub_taylorPolynomial_le_exp_of_isAsymptoticallySmooth`: the error in terms of
  the number of terms.

## References

* W. Hackbusch, *Hierarchical Matrices: Algorithms and Analysis*, Springer Series in Computational
  Mathematics 49, Springer (2015), (4.10)–(4.12), (4.17), (4.18), Example 4.16, Theorem 4.17,
  Lemma 4.18 and Theorem 5.8.
-/

public section

open scoped ContDiff Nat
open Set

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ κ' : E → E → F} {X X' Y Y' : Set E} {C C' γ ρ s R δ : ℝ} {x x₀ y : E}

/-- A kernel `κ` is **asymptotically smooth** on `X × Y`, with constants `C`, `γ`, `ρ` and `s`, if
it is smooth off the diagonal and
`‖D^p κ(·, y)(x) (t, …, t)‖ ≤ C p! p ^ ρ γ ^ p ‖x - y‖ ^ (-p - s)` for all `x ∈ X` and `y ∈ Y` with
`x ≠ y`, all unit vectors `t` and all `p ≥ 1`. -/
@[mk_iff]
structure IsAsymptoticallySmooth (κ : E → E → F) (X Y : Set E) (C γ ρ s : ℝ) : Prop where
  /-- The kernel is smooth off the diagonal. -/
  contDiffOn : ContDiffOn ℝ ∞ (Function.uncurry κ) {z | z.1 ≠ z.2}
  /-- The bound on the directional derivatives in the first variable. -/
  norm_iteratedFDeriv_apply_le_of_norm_eq_one :
    ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → ∀ t : E, ‖t‖ = 1 → ∀ p : ℕ, 1 ≤ p →
    ‖iteratedFDeriv ℝ p (fun ξ ↦ κ ξ y) x (fun _ ↦ t)‖ ≤
      C * p ! * (p : ℝ) ^ ρ * γ ^ p * ‖x - y‖ ^ (-(p : ℝ) - s)

namespace IsAsymptoticallySmooth

/-- Asymptotic smoothness passes to smaller sets. -/
theorem mono (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    IsAsymptoticallySmooth κ X' Y' C γ ρ s :=
  ⟨hκ.contDiffOn, fun x hx y hy ↦
    hκ.norm_iteratedFDeriv_apply_le_of_norm_eq_one x (hX hx) y (hY hy)⟩

/-- An asymptotically smooth kernel is smooth in its first variable off the diagonal. -/
theorem contDiffAt (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun ξ ↦ κ ξ y) x :=
  (hκ.contDiffOn.contDiffAt ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)

/-- The sum of two asymptotically smooth kernels sharing `γ`, `ρ` and `s` is asymptotically
smooth with constant `C + C'`. -/
theorem add (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s)
    (hκ' : IsAsymptoticallySmooth κ' X Y C' γ ρ s) :
    IsAsymptoticallySmooth (κ + κ') X Y (C + C') γ ρ s := by
  refine ⟨hκ.contDiffOn.add hκ'.contDiffOn, fun x hx y hy hxy t ht p hp ↦ ?_⟩
  have h := iteratedFDeriv_add_apply (i := p) ((hκ.contDiffAt hxy).of_le (mod_cast le_top))
    ((hκ'.contDiffAt hxy).of_le (mod_cast le_top))
  simp only [Pi.add_apply]
  rw [← Pi.add_def, h, add_apply]
  refine (norm_add_le_of_le
    (hκ.norm_iteratedFDeriv_apply_le_of_norm_eq_one x hx y hy hxy t ht p hp)
    (hκ'.norm_iteratedFDeriv_apply_le_of_norm_eq_one x hx y hy hxy t ht p hp)).trans_eq (by ring)

/-- A bounded scalar action preserves asymptotic smoothness, scaling the constant by `‖c‖`. -/
theorem const_smul {A : Type*} [SeminormedRing A] [Module A F] [IsBoundedSMul A F]
    (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (c : A) :
    IsAsymptoticallySmooth (c • κ) X Y (‖c‖ * C) γ ρ s := by
  have : SMulCommClass ℝ A F := (ContinuousConstSMul.smulCommClass_real A F).symm
  refine ⟨hκ.contDiffOn.const_smul c, fun x hx y hy hxy t ht p hp ↦ ?_⟩
  have h := iteratedFDeriv_const_smul_apply (i := p) (a := c)
    ((hκ.contDiffAt hxy).of_le (mod_cast le_top))
  simp only [Pi.smul_apply]
  rw [← Pi.smul_def, h, smul_apply]
  apply (norm_smul_le _ _).trans
  exact (mul_le_mul_of_nonneg_left
    (hκ.norm_iteratedFDeriv_apply_le_of_norm_eq_one x hx y hy hxy t ht p hp)
    (norm_nonneg c)).trans_eq (by ring)

/-- If `X × Y` contains a point off the diagonal, the constants of an asymptotically smooth kernel
satisfy `0 ≤ C γ ^ p` for `p ≥ 1`. -/
theorem mul_pow_nonneg (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hx : x ∈ X) (hy : y ∈ Y)
    (hxy : x ≠ y) {p : ℕ} (hp : 1 ≤ p) : 0 ≤ C * γ ^ p := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h := (norm_nonneg _).trans (hκ.norm_iteratedFDeriv_apply_le_of_norm_eq_one x hx y hy hxy
    (‖x - y‖⁻¹ • (x - y))
    (norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.2 hxy)) p hp)
  have : (0 : ℝ) < p := mod_cast hp
  have hq : 0 < p ! * (p : ℝ) ^ ρ * ‖x - y‖ ^ (-(p : ℝ) - s) := by positivity
  exact nonneg_of_mul_nonneg_left (h.trans_eq (by ring)) hq

/-- The derivative bound of an asymptotically smooth kernel for a direction `v` of any length. -/
theorem norm_iteratedFDeriv_apply_le (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hx : x ∈ X)
    (hy : y ∈ Y) (hxy : x ≠ y) (v : E) {p : ℕ} (hp : 1 ≤ p) :
    ‖iteratedFDeriv ℝ p (fun ξ ↦ κ ξ y) x (fun _ ↦ v)‖ ≤
      C * p ! * (p : ℝ) ^ ρ * γ ^ p * ‖x - y‖ ^ (-(p : ℝ) - s) * ‖v‖ ^ p := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousMultilinearMap.map_coord_zero _ ⟨0, hp⟩ rfl]
    simp [Nat.one_le_iff_ne_zero.1 hp]
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h := (iteratedFDeriv ℝ p (fun ξ ↦ κ ξ y) x).map_smul_univ (fun _ ↦ ‖v‖)
      fun _ ↦ ‖v‖⁻¹ • v
    simp only [smul_inv_smul₀ hv', Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, norm_smul, norm_pow, norm_norm, mul_comm]
    gcongr
    exact hκ.norm_iteratedFDeriv_apply_le_of_norm_eq_one x hx y hy hxy _
      (norm_smul_inv_norm (𝕜 := ℝ) hv) p hp

/-- **Taylor error for an asymptotically smooth kernel.** Let `X` be star-shaped about `x₀`, at
distance at least `δ > 0` from `y ∈ Y`, and let `x ∈ X` be within distance `R` of `x₀`. If
`n + 1 + s ≥ 0`, the Taylor polynomial of degree `n` of `κ(·, y)` about `x₀` approximates `κ(x, y)`
with error at most `C (n + 1) ^ ρ (γ R / δ) ^ (n + 1) δ ^ (-s)`. -/
theorem norm_sub_taylorPolynomial_le (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s)
    (hX : StarConvex ℝ x₀ X) {n : ℕ} (hns : 0 ≤ (n : ℝ) + 1 + s) (hδ : 0 < δ) (hx : x ∈ X)
    (hy : y ∈ Y) (hsep : ∀ ξ ∈ X, δ ≤ ‖ξ - y‖) (hR : ‖x - x₀‖ ≤ R) :
    ‖κ x y - taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x‖ ≤
      C * ((n : ℝ) + 1) ^ ρ * (γ * R / δ) ^ (n + 1) * δ ^ (-s) := by
  have hne : ∀ ξ ∈ X, ξ ≠ y := fun ξ hξ ↦
    sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans_le (hsep ξ hξ)))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ X := fun t ht ↦
    hX.add_smul_sub_mem hx ht.1 ht.2
  have hC := hκ.mul_pow_nonneg hx hy (hne x hx) (Nat.le_add_left 1 n)
  have h := norm_map_add_sub_sum_iteratedFDeriv_le_of_apply_le (n := n) (y := x - x₀)
    (B := (n + 1)! *
      (C * γ ^ (n + 1) * ((n : ℝ) + 1) ^ ρ * δ ^ (-((n : ℝ) + 1) - s) * R ^ (n + 1)))
    (fun t ht ↦ (hκ.contDiffAt (hne _ (hseg t ht))).of_le (mod_cast le_top)) fun t ht ↦ by
      have hξ := hseg t (Ioo_subset_Icc_self ht)
      refine (hκ.norm_iteratedFDeriv_apply_le hξ hy (hne _ hξ) (x - x₀)
        (Nat.le_add_left 1 n)).trans ?_
      have hpow : ‖x₀ + t • (x - x₀) - y‖ ^ (-((n : ℝ) + 1) - s) ≤ δ ^ (-((n : ℝ) + 1) - s) :=
        Real.rpow_le_rpow_of_nonpos hδ (hsep _ hξ) (by linarith)
      calc _ = (n + 1)! * (C * γ ^ (n + 1) * ((n : ℝ) + 1) ^ ρ *
            ‖x₀ + t • (x - x₀) - y‖ ^ (-((n : ℝ) + 1) - s) * ‖x - x₀‖ ^ (n + 1)) := by
            push_cast; ring
        _ ≤ _ := by gcongr
  rw [add_sub_cancel, ← taylorPolynomial_apply] at h
  refine h.trans_eq ?_
  rw [mul_div_cancel_left₀ _ (by positivity), sub_eq_add_neg, Real.rpow_add hδ,
    Real.rpow_neg hδ.le, ← Nat.cast_add_one, Real.rpow_natCast, div_pow, mul_pow]
  ring

end IsAsymptoticallySmooth

/-- **Exponential accuracy of the Taylor approximation in the number of terms.** For `η < 1` and
`d : ℕ` there are positive constants `c₁` and `c₂`, depending only on `ρ`, `η` and `d`, such that
for every asymptotically smooth kernel `κ` on `X × Y`, with `X` star-shaped about `x₀`, within
distance `R` of `x₀` and at distance at least `δ > 0` from `Y`, with `γ R / δ ≤ η`, the Taylor
polynomials of degree `n` with `n + 1 + s ≥ 0` have error at most
`c₁ |C| δ ^ (-s) exp (-c₂ r ^ (1 / d))` on `X × Y`, where `r = (n + d).choose d`. If `d` is the
dimension of `E`, then `r` is the number of terms in
`TauCeti.exists_taylorPolynomial_kernel_eq_sum_smul`. -/
theorem exists_norm_sub_taylorPolynomial_le_exp_of_isAsymptoticallySmooth (ρ : ℝ) {η : ℝ}
    (hη : η < 1) (d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : E → E → F} {X Y : Set E}
        {C γ s R δ : ℝ} {x₀ : E} {n : ℕ},
        IsAsymptoticallySmooth κ X Y C γ ρ s → StarConvex ℝ x₀ X → 0 ≤ (n : ℝ) + 1 + s → 0 < δ →
        (∀ x ∈ X, ∀ y ∈ Y, δ ≤ ‖x - y‖) → (∀ x ∈ X, ‖x - x₀‖ ≤ R) → γ * R / δ ≤ η →
        ∀ x ∈ X, ∀ y ∈ Y, ‖κ x y - taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x‖ ≤
          c₁ * |C| * δ ^ (-s) * Real.exp (-c₂ * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_rpow_mul_pow_le_exp_neg_choose ρ hη d
  refine ⟨c₁, c₂, hc₁, hc₂,
    fun {E F} _ _ _ _ {κ X Y C γ s R δ x₀ n} hκ hX hns hδ hsep hR hle x hx y hy ↦ ?_⟩
  refine (hκ.norm_sub_taylorPolynomial_le hX hns hδ hx hy (fun ξ hξ ↦ hsep ξ hξ y hy)
    (hR x hx)).trans ?_
  have hxy : x ≠ y := sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans_le (hsep x hx y hy)))
  have hC (p : ℕ) (hp : 1 ≤ p) := hκ.mul_pow_nonneg hx hy hxy hp
  -- A negative `γ` is possible only for `C = 0`.
  rcases lt_or_ge γ 0 with hγ | hγ
  · have h1 := hC 1 le_rfl
    have h2 := hC 2 one_le_two
    have hC0 : C = 0 := le_antisymm (by nlinarith) (by nlinarith [sq_pos_of_neg hγ])
    simp [hC0]
  · have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
    calc _ ≤ |C| * ((n : ℝ) + 1) ^ ρ * (γ * R / δ) ^ (n + 1) * δ ^ (-s) := by
          gcongr; exact le_abs_self C
      _ = |C| * δ ^ (-s) * (((n : ℝ) + 1) ^ ρ * (γ * R / δ) ^ (n + 1)) := by ring
      _ ≤ |C| * δ ^ (-s) * (c₁ * Real.exp (-c₂ * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹)) := by
          exact mul_le_mul_of_nonneg_left (h n _ (by positivity) hle) (by positivity)
      _ = _ := by ring

end TauCeti
