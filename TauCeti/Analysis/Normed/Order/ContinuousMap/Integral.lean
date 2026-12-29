/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Normed.Order.Lattice.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Lattice
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Integral bounds for positive operators on continuous functions

A positive operator on real continuous functions transfers pointwise lower bounds in
`L¹` to norm bounds in its range. This allows scalar synthesis estimates to be applied
to continuous representatives of vectors in a Banach lattice.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.14, pp. 86–87.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0}
  [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Lower synthesis bounds for positive operators.** Let `F` be an integrable function with
values in `C(K, G)`. If `|g t|` is at most `B` times the `L¹` norm of `ω ↦ F ω t` at every point
`t`, then for a positive operator `J` from `C(K, ℝ)` into a Banach lattice, `‖J g‖` is at most
`B ∫ ω, ‖J |F ω|‖`, where `|F ω|` is the function `t ↦ ‖F ω t‖`. -/
theorem ContinuousLinearMap.eNorm_apply_le_mul_lintegral_of_monotone {K G : Type*}
    [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup G]
    (J : C(K, ℝ) →L[ℝ] E) (hJ : Monotone J) {F : Ω → C(K, G)} (hF : Integrable F P)
    {g : C(K, ℝ)} (hg : ∀ t, ‖g t‖ₑ ≤ B * eLpNorm (fun ω ↦ F ω t) 1 P) :
    ‖J g‖ₑ ≤ B * ∫⁻ ω, ‖J ⟨fun t ↦ ‖F ω t‖, (F ω).continuous.norm⟩‖ₑ ∂P := by
  let N : C(K, G) → C(K, ℝ) := (⟨norm, continuous_norm⟩ : C(G, ℝ)).comp
  have hN : Integrable (fun ω ↦ N (F ω)) P := by
    refine hF.mono ((ContinuousMap.continuous_postcomp _).comp_aestronglyMeasurable
      hF.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ by
      simpa [N] using (F ω).norm_coe_le_norm t
  have hle : |g| ≤ (B : ℝ) • ∫ ω, N (F ω) ∂P := ContinuousMap.le_def.2 fun t ↦ by
    have hev : Integrable (fun ω ↦ F ω t) P :=
      hF.mono ((continuous_eval_const t).comp_aestronglyMeasurable hF.aestronglyMeasurable)
        (.of_forall fun ω ↦ (F ω).norm_coe_le_norm t)
    have h := hg t
    rw [eLpNorm_one_eq_lintegral_eNorm hev.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hev, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    simpa [ContinuousMap.integral_apply hN, N] using h
  calc ‖J g‖ₑ ≤ ‖(B : ℝ) • J (∫ ω, N (F ω) ∂P)‖ₑ := by
        rw [eNorm_le_iff_norm_le, ← map_smul]
        exact norm_le_norm_of_abs_le_abs
          (((TauCeti.abs_apply_le_apply_abs J hJ g).trans (hJ hle)).trans (le_abs_self _))
    _ = B * ‖∫ ω, J (N (F ω)) ∂P‖ₑ := by
        rw [J.integral_comp_comm hN, eNorm_smul]
        simp
    _ ≤ B * ∫⁻ ω, ‖J (N (F ω))‖ₑ ∂P := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
