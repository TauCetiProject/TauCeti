/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Density.Chart
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Mass of a density on a chart overlap

Fix a basis and an additive Haar measure on the model space of a C¹ manifold.
`TauCeti.RoughDensity.setLIntegral_ofReal_inChartAt_changeChart` is the integral form of
the absolute Jacobian law `TauCeti.RoughDensity.inChartAt_changeChart`. On any subset of
the overlap of two preferred charts, integrating the positive part of the coefficient in
either chart gives the same mass, possibly infinite. The model space carries its Borel
σ-algebra and the manifold needs no measurable structure.

For a nonnegative density, `TauCeti.RoughDensity.inChartAt_nonneg` ensures that taking
the positive part leaves the coefficient unchanged. With Haar measure normalized by the
basis, the equality gives the overlap identity needed to glue the local measures of a
smooth positive density.
-/

public section

open MeasureTheory Set Module
open scoped Manifold

namespace TauCeti.RoughDensity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {m : ℕ}

/-- On a C¹ manifold with corners, the positive parts of the coefficients of a rough density
have equal lower integrals over the two coordinate images of any subset of a preferred chart
overlap. Both charts use the same model basis and additive Haar measure. Neither the set nor
the coefficients need be measurable. -/
theorem setLIntegral_ofReal_inChartAt_changeChart (μ : RoughDensity I M m)
    (b : Basis (Fin m) ℝ E) (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    (∫⁻ y in (extChartAt I α) '' s, ENNReal.ofReal (μ.inChartAt b α y) ∂ν) =
      ∫⁻ y in (extChartAt I β) '' s, ENNReal.ofReal (μ.inChartAt b β y) ∂ν := by
  have := b.finiteDimensional_of_finite
  let mass (a : M) := ∫⁻ y in (extChartAt I a) '' s, ENNReal.ofReal (μ.inChartAt b a y) ∂ν
  suffices h : ∀ a c : M, s ⊆ (extChartAt I a).source ∩ (extChartAt I c).source →
      mass c ≤ mass a from
    le_antisymm (h β α (fun _ hx ↦ (hsub hx).symm)) (h α β hsub)
  intro a c hs
  -- The measurable hull preserves the restricted measure even at infinite mass.
  -- Intersect it with the overlap image so the chart transition is defined throughout.
  let U := (extChartAt I a).source ∩ (extChartAt I c).source
  have hU : MeasurableSet ((extChartAt I a) '' U) :=
    (isOpen_extChartAt_source c).measurableSet_image_extChartAt_source_inter a
  let t := (extChartAt I a) '' U ∩ toMeasurable ν ((extChartAt I a) '' s)
  have ht : MeasurableSet t := hU.inter (measurableSet_toMeasurable ν _)
  have hd := hasFDerivWithinAt_extChartAt_coordChange a c (s := U) Subset.rfl
  have hi := injOn_extChartAt_coordChange a c (s := U) Subset.rfl
  dsimp only [mass]
  rw [← extChartAt_coordChange_image a c hs,
    ← Measure.restrict_toMeasurable_of_sfinite ((extChartAt I a) '' s)]
  calc
    _ ≤ ∫⁻ y in ((extChartAt I a).symm ≫ extChartAt I c) '' t,
          ENNReal.ofReal (μ.inChartAt b c y) ∂ν :=
      lintegral_mono_set (image_mono (subset_inter (image_mono hs) (subset_toMeasurable ν _)))
    _ ≤ ∫⁻ y in t, ENNReal.ofReal (μ.inChartAt b a y) ∂ν := by
      refine lintegral_image_ofReal_le_of_abs_det_mul_le ν ht.nullMeasurableSet
        (fun y hy ↦ (hd y hy.1).mono inter_subset_left) (hi.mono inter_subset_left) ?_
      rintro _ ⟨⟨x, hx, rfl⟩, _⟩
      rw [PartialEquiv.trans_apply, (extChartAt I a).left_inv hx.1, ContinuousLinearMap.det]
      exact (μ.inChartAt_changeChart b hx.1 hx.2).ge
    _ ≤ _ := lintegral_mono_set inter_subset_right

end TauCeti.RoughDensity
