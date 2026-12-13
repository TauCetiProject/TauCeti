/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Submersion

/-!
# Checks: pullback of `W^{1,p}_loc` by submersions

These Checks test the hypotheses of the pullback theorem
`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`, which asks the `C¹` map `θ` to have
surjective derivative at every point.

* A constant map into a nontrivial space is not a submersion
  (`TauCeti.Examples.not_surjective_fderiv_const`), and it does not pull null sets back to null
  sets: the point `{c}` is null, while its preimage is the whole source, of positive measure
  (`TauCeti.Examples.measure_singleton_eq_zero_and_measure_preimage_const_ne_zero`).
* Every map into a zero-dimensional space is a `C¹` submersion, so the theorem includes the
  projection onto a point (`TauCeti.Examples.memW1pLoc_comp_of_subsingleton`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Examples

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A constant map into a nontrivial space has derivative `0`, which is not surjective. -/
theorem not_surjective_fderiv_const [Nontrivial E] (c : E) (x : E₀) :
    ¬ Function.Surjective (fderiv ℝ (fun _ : E₀ ↦ c) x) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  rw [fderiv_const_apply]
  intro h
  obtain ⟨w, hw⟩ := h v
  exact hv (by simpa using hw.symm)

variable [MeasurableSpace E₀] [BorelSpace E₀] [FiniteDimensional ℝ E₀] {μ₀ : Measure E₀}
  [μ₀.IsAddHaarMeasure] [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E₀] [BorelSpace E₀] [FiniteDimensional ℝ E₀] in
/-- **A constant map does not pull null sets back to null sets.** For a nontrivial target, the
point `{c}` is null, but its preimage under the constant map `c` is the whole source, which has
positive measure. -/
theorem measure_singleton_eq_zero_and_measure_preimage_const_ne_zero [Nontrivial E] [BorelSpace E]
    (c : E) :
    μ {c} = 0 ∧ μ₀ ((fun _ : E₀ ↦ c) ⁻¹' {c}) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · -- The segment `[0, v]` is compact and infinite, so its points cannot all have mass `μ {c}`.
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    by_contra h
    exact (isCompact_Icc.image (continuous_id.smul continuous_const)).measure_lt_top.ne
      (((Icc_infinite (zero_lt_one' ℝ)).image (smul_left_injective ℝ hv).injOn).meas_eq_top
        ⟨_, h, fun x _ ↦ ((Measure.addHaar_singleton μ c).trans
          (Measure.addHaar_singleton μ x).symm).le⟩)
  rw [preimage_const_of_mem rfl]
  exact (Measure.measure_univ_pos.2 (NeZero.ne μ₀)).ne'

/-- **Projection onto a point.** Every map into a zero-dimensional space is a `C¹` submersion, so
the pullback theorem applies to it: every `u ∈ W^{1,p}_loc(Ω; F)` pulls back to
`W^{1,p}_loc(Ω₀; F)`. -/
theorem memW1pLoc_comp_of_subsingleton [Subsingleton E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E}
    {Ω₀ : Opens E₀} {u : E → F} {θ : E₀ → E} (hu : MemW1pLoc p Ω u μ)
    (hmaps : MapsTo θ Ω₀ Ω) :
    MemW1pLoc p Ω₀ (fun x ↦ u (θ x)) μ₀ :=
  hu.comp_contDiffOn_of_surjective_fderiv contDiffOn_of_subsingleton
    (fun _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩) hmaps

end TauCeti.Examples
