/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
public import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Geometry.Manifold.Sard.RegularLevelSelection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Quantitative selection of regular superlevel sets

Every interval of levels of a smooth scalar function contains a regular value whose superlevel
set has perimeter at most the total variation divided by the interval's length. The same holds
for a function smooth on an open set `U`, with a level regular on `U` and perimeter and variation
measured in an open subset of `U`. For a compactly
supported function and a positive interval, the selected superlevel set has compact closure,
and its frontier is precisely the regular level set. These are the regular-value and perimeter
estimates used when approximating sets of finite perimeter by bounded open sets with smooth
boundary.

The selection combines the scalar BV coarea formula with
`TauCeti.Manifold.exists_regularLevel_le_setLAverage` from
`TauCeti.Geometry.Manifold.Sard.RegularLevelSelection`, which rests on Sard's theorem and the
first-moment method. No identification of perimeter with surface measure is asserted here.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §5.2.2.
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u : E → ℝ} {Ω : Opens E} {a b : ℝ}

/-- A function smooth on an open set `U` has a level in every nonempty interval `(a, b)` that is
regular on `U` and whose superlevel set has perimeter in any open `Ω ⊆ U` at most the variation of
the function on `Ω` divided by `b - a`. The estimate also holds when the variation is infinite. -/
theorem ContDiffOn.exists_mem_Ioo_surjective_fderiv_perimeter_le {U : Set E}
    (hu : ContDiffOn ℝ ∞ u U) (hU : IsOpen U) (hΩU : (Ω : Set E) ⊆ U) (hab : a < b) :
    ∃ t ∈ Ioo a b, (∀ x ∈ U, u x = t → Surjective (fderiv ℝ u x)) ∧
      TauCeti.perimeter μ Ω {x | t < u x} ≤
        TauCeti.totalVariationOn μ Ω u / ENNReal.ofReal (b - a) := by
  have hI₀ : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact fun h ↦ (not_le.mpr (sub_pos.mpr hab)) (ENNReal.ofReal_eq_zero.mp h)
  have hI : volume (Ioo a b) ≠ ⊤ := by simp [Real.volume_Ioo]
  have huΩ : ContinuousOn u Ω := hu.continuousOn.mono hΩU
  have hmeas : Measurable (fun t ↦ TauCeti.perimeter μ Ω {x | t < u x}) :=
    TauCeti.measurable_perimeter_setOf_lt (huΩ.aemeasurable Ω.isOpen.measurableSet)
  obtain ⟨t, htI, -, hreg, -, ht⟩ :=
    TauCeti.Manifold.exists_regularLevel_le_setLAverage
      (I := 𝓘(ℝ, E)) (D := U) (n := ∞) (J := Empty) (T := Ioo a b) (B := ∅)
      hI₀ hI hmeas.aemeasurable (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
      (fun x hx ↦ contMDiffAt_iff_contDiffAt.mpr ((hu x hx).contDiffAt (hU.mem_nhds hx)))
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (fun i ↦ nomatch i) (fun i ↦ nomatch i)
      (γ' := fun i ↦ nomatch i) (fun i ↦ nomatch i) measure_empty
  refine ⟨t, htI, fun x hx hxt ↦ TauCeti.isRegularPoint_iff_surjective_fderiv.mp
    (hreg x hx hxt), ht.trans ?_⟩
  rw [setLAverage_eq, Real.volume_Ioo]
  gcongr
  exact (setLIntegral_le_lintegral (Ioo a b) _).trans_eq
    (TauCeti.totalVariationOn_eq_lintegral_perimeter
      (huΩ.locallyIntegrableOn Ω.isOpen.measurableSet)).symm

/-- A smooth function has a regular value in every nonempty interval such that the perimeter
of its superlevel set is at most its variation divided by the interval's length. The estimate
also holds when the variation is infinite. -/
theorem ContDiff.exists_mem_Ioo_surjective_fderiv_perimeter_le (hu : ContDiff ℝ ∞ u)
    (hab : a < b) :
    ∃ t ∈ Ioo a b, (∀ x, u x = t → Surjective (fderiv ℝ u x)) ∧
      TauCeti.perimeter μ Ω {x | t < u x} ≤
        TauCeti.totalVariationOn μ Ω u / ENNReal.ofReal (b - a) := by
  obtain ⟨t, ht, hreg, hP⟩ :=
    hu.contDiffOn.exists_mem_Ioo_surjective_fderiv_perimeter_le (μ := μ) isOpen_univ
      (subset_univ _) hab
  exact ⟨t, ht, fun x ↦ hreg x (mem_univ x), hP⟩

/-- For a compactly supported smooth function, a positive interval contains a regular value
whose strict superlevel set has compact closure and the quantitative perimeter bound. Its
frontier is the corresponding regular level set. -/
theorem ContDiff.exists_mem_Ioo_isCompact_closure_perimeter_le (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (ha : 0 ≤ a) (hab : a < b) :
    ∃ t ∈ Ioo a b, (∀ x, u x = t → Surjective (fderiv ℝ u x)) ∧
      IsCompact (closure {x | t < u x}) ∧
      frontier {x | t < u x} = {x | u x = t} ∧
      TauCeti.perimeter μ Ω {x | t < u x} ≤
        TauCeti.totalVariationOn μ Ω u / ENNReal.ofReal (b - a) := by
  obtain ⟨t, ht, hreg, hP⟩ := hu.exists_mem_Ioo_surjective_fderiv_perimeter_le
    (μ := μ) (Ω := Ω) hab
  refine ⟨t, ht, hreg, ?_, ?_, hP⟩
  · refine hc.isCompact.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun x hx ↦ subset_tsupport u ?_) (isClosed_tsupport u)
    exact ne_of_gt (lt_trans (lt_of_le_of_lt ha ht.1) hx)
  · exact (isOpen_lt continuous_const hu.continuous).frontier_setOfPred_lt_eq_of_fderiv_ne_zero
      (isClosed_le continuous_const hu.continuous) fun x hx ↦
        ContinuousLinearMap.surjective_iff_ne_zero.mp (hreg x hx)
