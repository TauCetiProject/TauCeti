/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import TauCeti.MeasureTheory.Integral.Lebesgue.PowerTail

/-!
# The squared error of a Bessel length cutoff

The cutoff equals one up to half its outer radius and decreases linearly to zero at
that radius. A bounded, integrable envelope for the Bessel function weighted by a
power of its scaled length controls the squared error of cutting the function.

The cutoff and exponents follow `New.IsDecayMajorant.lintegral_sq_besselCut_sub_le`
in `New/Spanning/Bessel/CutTailBound.lean` of lsernau/grh-lean (commit `72fead1`).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The linear Bessel cutoff with outer radius `R`: the ramp `2 - 2t/R` clipped to `[0,1]`. -/
noncomputable def besselCutoff (R t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (2 - 2 * t / R)

/-- The real scalar used by the cutoff. -/
theorem coe_besselCutoff (R t : ℝ) :
    (besselCutoff R t : ℝ) = max 0 (min 1 (2 - 2 * t / R)) := by
  rw [besselCutoff, Set.coe_projIcc, max_comm, min_comm]

/-- The cutoff is continuous in the length. -/
@[fun_prop]
theorem continuous_besselCutoff (R : ℝ) : Continuous (besselCutoff R) := by
  exact continuous_projIcc.comp (by fun_prop)

/-- For a positive radius the cutoff equals one exactly on the inner half. -/
theorem besselCutoff_eq_one_iff {R t : ℝ} (hR : 0 < R) :
    besselCutoff R t = 1 ↔ t ≤ R / 2 := by
  have h₁ : (1 : Set.Icc (0 : ℝ) 1) = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext rfl
  rw [besselCutoff, h₁, Set.projIcc_eq_right zero_lt_one, le_sub_comm, div_le_iff₀ hR,
    le_div_iff₀ (by norm_num : 0 < (2 : ℝ))]
  norm_num [mul_comm]

/-- For a positive radius the cutoff vanishes exactly at and beyond the outer radius. -/
theorem besselCutoff_eq_zero_iff {R t : ℝ} (hR : 0 < R) :
    besselCutoff R t = 0 ↔ R ≤ t := by
  have h₀ : (0 : Set.Icc (0 : ℝ) 1) = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext rfl
  rw [besselCutoff, h₀, Set.projIcc_eq_left zero_lt_one, sub_nonpos, le_div_iff₀ hR,
    mul_le_mul_iff_right₀ (by norm_num : 0 < (2 : ℝ))]

/-- Multiplying by the cutoff changes a vector by at most its norm. -/
theorem eNorm_besselCutoff_smul_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (R t : ℝ) (v : E) : ‖(besselCutoff R t : ℝ) • v - v‖ₑ ≤ ‖v‖ₑ := by
  let c := besselCutoff R t
  calc
    _ = ‖(1 - (c : ℝ)) • v‖ₑ := by rw [sub_smul, one_smul, eNorm_sub_rev]
    _ ≤ _ := by
      rw [eNorm_smul, Real.eNorm_of_nonneg (sub_nonneg.mpr c.property.2)]
      have hc : ENNReal.ofReal (1 - (c : ℝ)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (sub_le_self (1 : ℝ) c.property.1)
      calc
        _ ≤ 1 * ‖v‖ₑ := by gcongr
        _ = _ := one_mul _

/-- A Bessel function with envelope `A` for its norm weighted by the `3r³f`-th power of the
scaled length `max(1, L / b^(6n))` has squared cutoff error at most `D / b^(2r³f)`.
The envelope is bounded by `a`, and its mass times `a` is at most `b^(400r²) * D`.
The rank budget holds in particular when `r ≥ 100` and `f ≥ 1`. Only the original function
needs the decay bound, not the cut function. -/
theorem lintegral_sq_besselCut_sub_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (W : α → E) (L : α → ℝ≥0)
    {b a : ℝ≥0} {D : ℝ≥0∞} {n r f : ℕ} (hb : 2 ≤ b) (hrf : 100 * r ^ 2 ≤ r ^ 3 * f)
    {A : α → ℝ≥0∞} (hA : ∀ᵐ x ∂μ, A x ≤ a)
    (hdecay : ∀ᵐ x ∂μ, ((max 1 (L x / b ^ (6 * n)) : ℝ≥0) : ℝ≥0∞) ^ (3 * r ^ 3 * f) *
      ‖W x‖ₑ ≤ A x)
    (hmass : (a : ℝ≥0∞) * ∫⁻ x, A x ∂μ ≤ (b : ℝ≥0∞) ^ (400 * r ^ 2) * D) :
    ∫⁻ x, ‖(besselCutoff ((b : ℝ) ^ (6 * n + 2)) (L x) : ℝ) • W x - W x‖ₑ ^ 2 ∂μ ≤
      D / (b : ℝ≥0∞) ^ (2 * r ^ 3 * f) := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  let B : ℝ≥0∞ := b
  let C : ℝ≥0∞ := (b⁻¹ : ℝ≥0)
  let g (x : α) : ℝ≥0∞ := ‖(besselCutoff ((b : ℝ) ^ (6 * n + 2)) (L x) : ℝ) • W x - W x‖ₑ
  have hcut : ∀ᵐ x ∂μ, g x ≠ 0 → b ≤ max 1 (L x / b ^ (6 * n)) := ae_of_all _ fun x hx ↦ by
    apply le_max_of_le_right
    apply (le_div_iff₀ (pow_pos hb₀ _)).mpr
    by_contra! h
    have hsize : (L x : ℝ) ≤ (b : ℝ) ^ (6 * n + 2) / 2 := by
      have h' : (L x : ℝ) < (b : ℝ) * (b : ℝ) ^ (6 * n) := by exact_mod_cast h
      have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      rw [le_div_iff₀ (by norm_num), pow_add, pow_two]
      have hbL : 0 ≤ (b : ℝ) * b ^ (6 * n) := by positivity
      nlinarith only [h', mul_le_mul_of_nonneg_right hb' hbL]
    exact hx (by simp [g, (besselCutoff_eq_one_iff (by positivity)).2 hsize])
  have hg : ∀ᵐ x ∂μ, ((max 1 (L x / b ^ (6 * n)) : ℝ≥0) : ℝ≥0∞) ^ (3 * r ^ 3 * f) * g x ≤ A x := by
    filter_upwards [hdecay] with x hx
    refine le_trans ?_ hx
    gcongr
    exact eNorm_besselCutoff_smul_sub_le _ _ _
  have hcost : 400 * r ^ 2 ≤ 4 * (r ^ 3 * f) := by
    calc
      _ = 4 * (100 * r ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hrf
  have hCB : C * B = 1 := by rw [← ENNReal.coe_mul, inv_mul_cancel₀ hb₀.ne', ENNReal.coe_one]
  refine (lintegral_sq_le_of_weighted_le hb₀.ne' hcut hg hA).trans ?_
  calc
    _ ≤ C ^ (2 * (3 * r ^ 3 * f)) * (B ^ (400 * r ^ 2) * D) := by gcongr
    _ ≤ C ^ (2 * (3 * r ^ 3 * f)) * (B ^ (4 * (r ^ 3 * f)) * D) := by
      have hB : 1 ≤ B := ENNReal.one_le_coe_iff.mpr (one_le_two.trans hb)
      gcongr
    _ = C ^ (2 * r ^ 3 * f) * D := by
      rw [show 2 * (3 * r ^ 3 * f) = 2 * r ^ 3 * f + 4 * (r ^ 3 * f) by ring, pow_add,
        mul_assoc, ← mul_assoc (C ^ (4 * (r ^ 3 * f))), ← mul_pow, hCB, one_pow, one_mul]
    _ = _ := by
      rw [div_eq_mul_inv, mul_comm D, ENNReal.inv_pow, ← ENNReal.coe_inv hb₀.ne']

end TauCeti
