/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Orientations of chart sources

Every manifold is covered by orientable open sets: the source of a preferred chart, as an open
subset, carries the orientation pulled back from an orientation of the model vector space along the
extended chart (`TauCeti.Manifold.Orientation.modelChartSource`). It is the only orientation from
which the extended chart preserves orientation
(`TauCeti.Manifold.Orientation.eq_modelChartSource_iff`). So notions that are defined on oriented
manifolds can be tested locally on any manifold.
-/

public section

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι]

variable (I) in
/-- The model orientation of the source of the preferred chart at `c`: the pullback of the constant
orientation `o` of the model vector space along the extended chart. -/
def modelChartSource (o : _root_.Orientation ℝ E ι) (hι : Fintype.card ι = Module.finrank ℝ E)
    (c : M) : Orientation I (chartSourceOpens H c) ι :=
  (model (I := 𝓘(ℝ, E)) o hι).pullback
    (f := extChartAt I c ∘ (Subtype.val : chartSourceOpens H c → M))
    ((contMDiffOn_extChartAt (x := c)).comp_contMDiff contMDiff_subtypeVal
      fun x ↦ mem_chartSourceOpens.1 x.property)
    (fun x ↦ isInvertible_mfderiv_comp
      (isInvertible_mfderiv_extChartAt
        (by rw [extChartAt_source]; exact mem_chartSourceOpens.1 x.property))
      ((isLocalDiffeomorph_subtype_val (n := 1) x).isInvertible_mfderiv one_ne_zero)) hι

/-- The extended chart preserves orientation from the model orientation of the chart source to the
constant orientation of the model vector space. -/
theorem isOrientationPreservingAt_extChartAt_modelChartSource (o : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) (c : M) (x : chartSourceOpens H c) :
    IsOrientationPreservingAt (modelChartSource I o hι c) (model (I := 𝓘(ℝ, E)) o hι)
      (extChartAt I c ∘ Subtype.val) x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- The model orientation of the chart source is the only orientation from which the extended chart
preserves orientation at every point. -/
theorem eq_modelChartSource_iff {o : _root_.Orientation ℝ E ι}
    {hι : Fintype.card ι = Module.finrank ℝ E} {c : M}
    {o' : Orientation I (chartSourceOpens H c) ι} :
    o' = modelChartSource I o hι c ↔ ∀ x, IsOrientationPreservingAt o' (model (I := 𝓘(ℝ, E)) o hι)
      (extChartAt I c ∘ Subtype.val) x :=
  eq_pullback_iff _ _ _ _

/-- The opposite orientation of the model vector space gives the opposite model orientation of the
chart source. -/
@[simp]
theorem modelChartSource_neg (o : _root_.Orientation ℝ E ι)
    (hι : Fintype.card ι = Module.finrank ℝ E) (c : M) :
    modelChartSource I (-o) hι c = -modelChartSource I o hι c := by
  have hmodel : model (I := 𝓘(ℝ, E)) (-o) hι = -model o hι := by
    ext x
    rw [orientationAt_neg, orientationAt_model, orientationAt_model]
    -- The tangent space of `E` at `x` is `E`.
    rfl
  rw [modelChartSource, hmodel, pullback_neg, modelChartSource]

/-- The source of a preferred chart, as an open subset, is orientable. -/
theorem nonempty_orientation_chartSourceOpens (hι : Fintype.card ι = Module.finrank ℝ E) (c : M) :
    Nonempty (Orientation I (chartSourceOpens H c) ι) := by
  classical
  exact ⟨modelChartSource I (((Module.finBasisOfFinrankEq ℝ E hι.symm).reindex
    (Fintype.equivFin ι).symm).orientation) hι c⟩

end TauCeti.Manifold.Orientation
