/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Integral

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
  norm_iteratedFDeriv_le : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → ∀ t : E, ‖t‖ = 1 → ∀ p : ℕ, 1 ≤ p →
    ‖iteratedFDeriv ℝ p (fun ξ ↦ κ ξ y) x (fun _ ↦ t)‖ ≤
      C * p ! * (p : ℝ) ^ ρ * γ ^ p * ‖x - y‖ ^ (-(p : ℝ) - s)

/-- **Separability of the Taylor polynomials of a kernel.** On a space `E` of finite dimension `d`,
the Taylor polynomial of degree `n` about `x₀` of `κ(·, y)` is a sum of `(n + d).choose d` products
of a real function of `x` and a function of `y`. No regularity of `κ` is needed. -/
theorem exists_taylorPolynomial_kernel_eq_sum_smul [FiniteDimensional ℝ E] {G : Type*}
    (κ : E → G → F) (x₀ : E) (n : ℕ) :
    ∃ (p : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → E → ℝ)
      (c : Fin ((n + Module.finrank ℝ E).choose (Module.finrank ℝ E)) → G → F),
      ∀ x y, taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x = ∑ i, p i x • c i y := by
  obtain ⟨p, hp⟩ := exists_taylorPolynomial_eq_sum_smul (F := F) n x₀
  choose c hc using fun y ↦ hp fun ξ ↦ κ ξ y
  exact ⟨p, fun i y ↦ c y i, fun x y ↦ hc y x⟩

namespace IsAsymptoticallySmooth

/-- Asymptotic smoothness passes to smaller sets. -/
theorem mono (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    IsAsymptoticallySmooth κ X' Y' C γ ρ s :=
  ⟨hκ.contDiffOn, fun x hx y hy ↦ hκ.norm_iteratedFDeriv_le x (hX hx) y (hY hy)⟩

/-- An asymptotically smooth kernel is smooth in its first variable off the diagonal. -/
theorem contDiffAt (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hxy : x ≠ y) :
    ContDiffAt ℝ ∞ (fun ξ ↦ κ ξ y) x :=
  (hκ.contDiffOn.contDiffAt ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)

/-- The sum of two asymptotically smooth kernels with the same exponents is asymptotically
smooth. -/
theorem add (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s)
    (hκ' : IsAsymptoticallySmooth κ' X Y C' γ ρ s) :
    IsAsymptoticallySmooth (κ + κ') X Y (C + C') γ ρ s := by
  refine ⟨hκ.contDiffOn.add hκ'.contDiffOn, fun x hx y hy hxy t ht p hp ↦ ?_⟩
  have h := iteratedFDeriv_add_apply (i := p) ((hκ.contDiffAt hxy).of_le (mod_cast le_top))
    ((hκ'.contDiffAt hxy).of_le (mod_cast le_top))
  simp only [Pi.add_apply]
  rw [← Pi.add_def, h, add_apply]
  refine (norm_add_le_of_le (hκ.norm_iteratedFDeriv_le x hx y hy hxy t ht p hp)
    (hκ'.norm_iteratedFDeriv_le x hx y hy hxy t ht p hp)).trans_eq (by ring)

/-- A real multiple of an asymptotically smooth kernel is asymptotically smooth. -/
theorem const_smul (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (c : ℝ) :
    IsAsymptoticallySmooth (c • κ) X Y (|c| * C) γ ρ s := by
  refine ⟨hκ.contDiffOn.const_smul c, fun x hx y hy hxy t ht p hp ↦ ?_⟩
  have h := iteratedFDeriv_const_smul_apply (i := p) (a := c)
    ((hκ.contDiffAt hxy).of_le (mod_cast le_top))
  simp only [Pi.smul_apply]
  rw [← Pi.smul_def, h, smul_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hκ.norm_iteratedFDeriv_le x hx y hy hxy t ht p hp)
    (abs_nonneg c)).trans_eq (by ring)

/-- If `X × Y` contains a point off the diagonal, the constants of an asymptotically smooth kernel
satisfy `0 ≤ C γ ^ p` for `p ≥ 1`. -/
theorem mul_pow_nonneg (hκ : IsAsymptoticallySmooth κ X Y C γ ρ s) (hx : x ∈ X) (hy : y ∈ Y)
    (hxy : x ≠ y) {p : ℕ} (hp : 1 ≤ p) : 0 ≤ C * γ ^ p := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have h := (norm_nonneg _).trans (hκ.norm_iteratedFDeriv_le x hx y hy hxy (‖x - y‖⁻¹ • (x - y))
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
    exact hκ.norm_iteratedFDeriv_le x hx y hy hxy _ (norm_smul_inv_norm (𝕜 := ℝ) hv) p hp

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

/-- For `0 ≤ r ≤ η < 1`, the factor `(n + 1) ^ ρ r ^ (n + 1)` decays exponentially in the
`d`-th root of `(n + d).choose d`, uniformly in `r`. -/
private theorem exists_rpow_mul_pow_le_exp_neg_choose (ρ : ℝ) {η : ℝ} (hη : η < 1) (d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ η →
      ((n : ℝ) + 1) ^ ρ * r ^ (n + 1) ≤
        c₁ * Real.exp (-c₂ * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
  -- Write `η ≤ exp (-2 b)` with `b > 0`; one factor `exp (-b (n + 1))` absorbs `(n + 1) ^ ρ`.
  obtain ⟨a, haη, ha1⟩ := exists_between (max_lt hη one_pos)
  have ha0 : 0 < a := (le_max_right _ _).trans_lt haη
  set b := -Real.log a / 2 with hb
  have hb0 : 0 < b := by have := Real.log_neg ha0 ha1; linarith
  have hab : a = Real.exp (-b + -b) := by
    rw [hb, neg_div, neg_neg, add_halves, Real.exp_log ha0]
  obtain ⟨K, hK⟩ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ρ b hb0).comp
    tendsto_natCast_atTop_atTop).bddAbove_range
  refine ⟨max K 1 * Real.exp (b * d), b, by positivity, hb0, fun n r hr hrη ↦ ?_⟩
  have hK' : ((n : ℝ) + 1) ^ ρ * Real.exp (-b * ((n : ℝ) + 1)) ≤ K := by
    simpa using hK (mem_range_self (n + 1))
  have hroot : ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹ ≤ (n : ℝ) + 1 + d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · calc ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹ ≤ (((n : ℝ) + d) ^ d) ^ (d : ℝ)⁻¹ := by
            gcongr; exact_mod_cast Nat.choose_le_pow (n + d) d
        _ = (n : ℝ) + d := Real.pow_rpow_inv_natCast (by positivity) hd
        _ ≤ _ := by linarith
  calc ((n : ℝ) + 1) ^ ρ * r ^ (n + 1) ≤ ((n : ℝ) + 1) ^ ρ * a ^ (n + 1) := by
        gcongr; exact hrη.trans ((le_max_left _ _).trans haη.le)
    _ = ((n : ℝ) + 1) ^ ρ * Real.exp (-b * ((n : ℝ) + 1)) * Real.exp (-b * ((n : ℝ) + 1)) := by
        rw [hab, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ max K 1 * Real.exp (b * d + -b * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
        gcongr
        · exact hK'.trans (le_max_left _ _)
        · nlinarith
    _ = _ := by rw [Real.exp_add, mul_assoc]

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
      ∀ {κ : E → E → F} {X Y : Set E} {C γ s R δ : ℝ} {x₀ : E} {n : ℕ},
        IsAsymptoticallySmooth κ X Y C γ ρ s → StarConvex ℝ x₀ X → 0 ≤ (n : ℝ) + 1 + s → 0 < δ →
        (∀ x ∈ X, ∀ y ∈ Y, δ ≤ ‖x - y‖) → (∀ x ∈ X, ‖x - x₀‖ ≤ R) → γ * R / δ ≤ η →
        ∀ x ∈ X, ∀ y ∈ Y, ‖κ x y - taylorPolynomial n (fun ξ ↦ κ ξ y) x₀ x‖ ≤
          c₁ * |C| * δ ^ (-s) * Real.exp (-c₂ * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_rpow_mul_pow_le_exp_neg_choose ρ hη d
  refine ⟨c₁, c₂, hc₁, hc₂, fun {κ X Y C γ s R δ x₀ n} hκ hX hns hδ hsep hR hle x hx y hy ↦ ?_⟩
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
