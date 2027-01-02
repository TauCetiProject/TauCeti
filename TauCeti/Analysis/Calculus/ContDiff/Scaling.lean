/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Derivative bounds for expanding cutoffs

Subtracting a constant from `χ (R⁻¹ • ·)` leaves every positive-order derivative unchanged.
For `R ≥ 1`, a bound `B` on the `i`-th derivative of `χ` therefore gives a bound `B / R` on
the corresponding derivative of the cutoff error. No regularity of `χ` is assumed.
Including order zero, the same hypotheses give a uniform bound `B + ‖c‖` after subtracting
an arbitrary constant `c`.

The `B / R` estimate is shared by the Sobolev and Schwartz-space cutoff approximations. It is
extracted from the derivative scaling argument in
`TauCeti/Analysis/Distribution/SchwartzSpace/Cutoff.lean`, using
`ContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le`.

Measured in units of a scale `h > 0`, the derivatives of a function placed at scale `h` about a
centre `x` are those of the function itself:
`h ^ i * ‖Dⁱ (χ (h⁻¹ • (· - x))) y‖ = ‖Dⁱ χ (h⁻¹ • (y - x))‖`
(`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub`). This identity is used for changes of
chart in the semiclassical Sobolev norms. A function placed at a larger scale `ρ ≥ h`, such as a
cutoff to a ball of radius comparable to `ρ`, therefore satisfies the semiclassical bounds at scale
`h` of the function itself (`TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le`).
For a compactly supported `C^r` function `χ`, the derivatives of `χ (ε⁻¹ • (· - y))` of order
`l ≤ r` are therefore bounded by `ε⁻ˡ` times a constant independent of `ε` and `y`
(`TauCeti.exists_norm_iteratedFDeriv_comp_inv_smul_sub_le`).

Conversely, shrinking a `C¹` map `V` vanishing at the origin makes it `C¹`-small: for all small
`ρ > 0`, the map `z ↦ V (ρ • z)` and its derivative are uniformly small on the unit ball
(`TauCeti.exists_pos_forall_norm_comp_smul_lt`).
-/

public section

namespace TauCeti

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a positive derivative order and `R ≥ 1`, subtracting a constant from an expanding
cutoff gives a derivative bound `B / R`, where `B` bounds that derivative of the cutoff. -/
theorem norm_iteratedFDeriv_comp_inv_smul_sub_const_le {χ : E → F} {i : ℕ} (hi : i ≠ 0)
    {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ χ (R⁻¹ • y) - c) x‖ ≤ B / R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let g : E ≃L[ℝ] E := .smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR0.ne'))
  have hgχ : χ ∘ g = fun y ↦ χ (R⁻¹ • y) := by ext; simp [g]
  have hg : ‖(g : E →L[ℝ] E)‖ ≤ R⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun y ↦ by simp [g, norm_smul, abs_of_pos hR0]
  -- The constant disappears after the first derivative.
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [fderiv_sub_const]
  -- Scaling by `R⁻¹` is a continuous linear equivalence, so no smoothness of `χ` is needed.
  rw [← iteratedFDeriv_succ_eq_comp_right, ← hgχ]
  refine (g.norm_iteratedFDeriv_comp_right_le χ x (n + 1)).trans ?_
  rw [div_eq_mul_inv, mul_comm B]
  exact mul_le_mul ((pow_le_of_le_one (norm_nonneg _) (hg.trans
    (inv_le_one_of_one_le₀ hR)) hi).trans hg) (hB _) (norm_nonneg _) (inv_pos.2 hR0).le

/-- For any derivative order and `R ≥ 1`, subtracting a constant from an expanding cutoff
gives a derivative bound `B + ‖c‖`, where `B` bounds that derivative of the cutoff. -/
theorem norm_iteratedFDeriv_comp_inv_smul_sub_const_le_add_norm {χ : E → F} {i : ℕ} {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ χ (R⁻¹ • y) - c) x‖ ≤ B + ‖c‖ := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_sub_le _ _).trans (add_le_add (by simpa using hB (R⁻¹ • x)) le_rfl)
  · exact (norm_iteratedFDeriv_comp_inv_smul_sub_const_le hi hB hR c x).trans
      ((div_le_self ((norm_nonneg _).trans (hB 0)) hR).trans (le_add_of_nonneg_right
        (norm_nonneg c)))

/-- Measured in units of a scale `h > 0`, the `i`-th derivative of a function placed at scale `h`
about a centre `x`, `y ↦ χ (h⁻¹ • (y - x))`, has the norm of the `i`-th derivative of `χ` at the
corresponding point. No regularity of `χ` is assumed. -/
theorem pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub (χ : E → F) {h : ℝ} (hh : 0 < h) (x : E)
    (i : ℕ) (y : E) :
    h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (h⁻¹ • (y - x))) y‖ =
      ‖iteratedFDeriv ℝ i χ (h⁻¹ • (y - x))‖ := by
  rw [iteratedFDeriv_comp_sub (f := fun w ↦ χ (h⁻¹ • w)), norm_iteratedFDeriv_comp_const_smul]
  simp [abs_of_pos hh, hh.ne']

/-- At every scale `h ≤ ρ`, a function placed at scale `ρ` about a centre `x`,
`y ↦ χ (ρ⁻¹ • (y - x))`, obeys the bound of `χ` in units of `h`: if `‖Dⁱ χ‖ ≤ B` everywhere, then
`hⁱ ‖Dⁱ (χ (ρ⁻¹ • (· - x)))‖ ≤ B` everywhere. No regularity of `χ` is assumed. -/
theorem pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le (χ : E → F) {h ρ B : ℝ} (hh : 0 < h)
    (hρ : h ≤ ρ) (x : E) {i : ℕ} (hB : ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ B) (y : E) :
    h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖ ≤ B :=
  calc h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖
      ≤ ρ ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hρ i) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i χ (ρ⁻¹ • (y - x))‖ :=
        pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub χ (hh.trans_le hρ) x i y
    _ ≤ B := hB _

/-- Each derivative of order `l ≤ r` of a rescaled compactly supported `C^r` function costs a factor
`ε⁻ˡ`, uniformly in the centre and the scale. -/
theorem exists_norm_iteratedFDeriv_comp_inv_smul_sub_le {χ : E → F} {r : ℕ}
    (hχ : ContDiff ℝ r χ) (hχc : HasCompactSupport χ) :
    ∃ c, 0 ≤ c ∧ ∀ (y : E) (ε : ℝ), 0 < ε → ∀ l ≤ r, ∀ z,
      ‖iteratedFDeriv ℝ l (fun z ↦ χ (ε⁻¹ • (z - y))) z‖ ≤ ε⁻¹ ^ l * c := by
  obtain ⟨c, hc0, hc⟩ := hχc.exists_bound_iteratedFDeriv_of_contDiff hχ
  refine ⟨c, hc0, fun y ε hε l hl z ↦ ?_⟩
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hε l)]
  exact pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le χ hε le_rfl y (hc l hl) z

open Metric Filter Topology in
/-- Small rescalings `z ↦ V (ρ • z)` of a `C¹` map vanishing at `0` are `C¹`-small on the unit
ball. -/
theorem exists_pos_forall_norm_comp_smul_lt {V : E → F} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffOn ℝ 1 V (ball 0 r)) (hV0 : V 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ z ∈ ball (0 : E) 1,
      ρ • z ∈ ball (0 : E) r ∧ ‖V (ρ • z)‖ < ε ∧ ‖fderiv ℝ (fun z ↦ V (ρ • z)) z‖ ≤ ε := by
  have h0 := isOpen_ball.mem_nhds (mem_ball_self hr : (0 : E) ∈ _)
  have h1 : ∀ᶠ z in 𝓝 (0 : E), ‖V z‖ < ε := by
    have := (hV.continuousOn.continuousAt h0).norm
    rw [ContinuousAt, hV0, norm_zero] at this
    exact this.eventually_lt_const hε
  have h2 : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ V z‖ < ‖fderiv ℝ V 0‖ + 1 :=
    ((hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt h0).norm
      |>.eventually_lt_const (lt_add_one _)
  obtain ⟨r', hr', h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and h0)
  set B := ‖fderiv ℝ V 0‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (min r' (ε / B)), by positivity, min_le_left _ _, fun ρ hρ hρ₀ z hz ↦ ?_⟩
  have hρr := hρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρε := (le_div_iff₀ hB).1 (hρ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmem : ρ • z ∈ ball (0 : E) r' := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz)).trans_le hρr
  obtain ⟨⟨h3, h4⟩, h5⟩ := h _ hmem
  refine ⟨h5, h3, ?_⟩
  rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hρ.le]
  exact (by gcongr : ρ * ‖fderiv ℝ V (ρ • z)‖ ≤ ρ * B).trans hρε

end TauCeti
