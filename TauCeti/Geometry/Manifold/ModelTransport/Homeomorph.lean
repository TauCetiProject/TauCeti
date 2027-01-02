/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Changing the model space along a homeomorphism

Following every chart of a charted space `M` on `H` with an open partial homeomorphism
`e : OpenPartialHomeomorph H H'` defined on all of `H`, such as an open embedding, gives charts of
`M` on `H'` (`OpenPartialHomeomorph.chartedSpaceComp`), whose chart at a point is the chart of `M`
followed by `e` (`OpenPartialHomeomorph.chartAt_chartedSpaceComp`); its atlas consists of the
charts of `M` followed by `e` (`OpenPartialHomeomorph.atlas_chartedSpaceComp`).

The case of a homeomorphism `Φ : H ≃ₜ H'` is `Homeomorph.chartedSpaceComp`, with
`Homeomorph.chartAt_chartedSpaceComp` and `Homeomorph.atlas_chartedSpaceComp`;
`Homeomorph.chartedSpaceComp_def` identifies it with the general construction. Changing the model
along the identity does nothing (`Homeomorph.chartedSpaceComp_refl`), and changing it along `Φ` and
then along `Ψ` is changing it along the composite (`Homeomorph.chartedSpaceComp_chartedSpaceComp`).
The case of the homeomorphism from `H` to its copy in another universe is `ChartedSpace.ulift`.
-/

public section

open Set
open scoped Manifold

universe w

variable {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']

namespace OpenPartialHomeomorph

/-- The charts of `M` modelled on `H'` obtained by following each chart of `M` with an open
partial homeomorphism `e` of models defined on all of `H`: the composite charts
`ChartedSpace.comp H' H M`, where `H` carries the single chart `e`. -/
@[instance_reducible]
def chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H' M :=
  letI := e.singletonChartedSpace he
  ChartedSpace.comp H' H M

/-- The chart of `e.chartedSpaceComp he M` at `x` is the chart of `M` at `x` followed by `e`. -/
theorem chartAt_chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    @chartAt H' _ M _ (e.chartedSpaceComp he M) x = chartAt H x ≫ₕ e := by
  rw [chartedSpaceComp, chartAt_comp, singletonChartedSpace_chartAt_eq]

/-- The atlas of `e.chartedSpaceComp he M` consists of the charts of `M` followed by `e`. -/
theorem atlas_chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    @atlas H' _ M _ (e.chartedSpaceComp he M) = (· ≫ₕ e) '' atlas H M := by
  rw [chartedSpaceComp]
  -- `ChartedSpace.comp` stores its atlas as `image2 trans (atlas H M) (atlas H' H)`, and the
  -- atlas of the single chart `e` is that chart alone; both are fields, not rewrite targets.
  change image2 OpenPartialHomeomorph.trans (atlas H M) {e} = _
  exact image2_singleton_right

end OpenPartialHomeomorph

namespace Homeomorph

/-- The charts of `M` modelled on `H'` obtained by following each chart of `M` with a
homeomorphism of models `Φ`: the composite charts `ChartedSpace.comp H' H M`, where `H` carries
the single chart `Φ`. -/
@[instance_reducible]
def chartedSpaceComp (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    ChartedSpace H' M :=
  Φ.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M

/-- The charts `Φ.chartedSpaceComp M` are the change of model along the open partial
homeomorphism `Φ.toOpenPartialHomeomorph`, which is defined on all of `H`. -/
theorem chartedSpaceComp_def (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Φ.chartedSpaceComp M = Φ.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M := by
  rw [chartedSpaceComp]

/-- The chart of `Φ.chartedSpaceComp M` at `x` is the chart of `M` at `x` followed by `Φ`. -/
theorem chartAt_chartedSpaceComp (Φ : H ≃ₜ H') {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) :
    @chartAt H' _ M _ (Φ.chartedSpaceComp M) x = chartAt H x ≫ₕ Φ.toOpenPartialHomeomorph :=
  Φ.toOpenPartialHomeomorph.chartAt_chartedSpaceComp _ x

/-- The atlas of `Φ.chartedSpaceComp M` consists of the charts of `M` followed by `Φ`. -/
theorem atlas_chartedSpaceComp (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :
    @atlas H' _ M _ (Φ.chartedSpaceComp M) = (· ≫ₕ Φ.toOpenPartialHomeomorph) '' atlas H M :=
  Φ.toOpenPartialHomeomorph.atlas_chartedSpaceComp _ M

/-- Following the charts of `M` with the identity does not change them. -/
@[simp]
theorem chartedSpaceComp_refl (M : Type*) [TopologicalSpace M] [h : ChartedSpace H M] :
    (Homeomorph.refl H).chartedSpaceComp M = h :=
  ChartedSpace.ext (by simp [atlas_chartedSpaceComp]) (by ext1 x; simp [chartAt_chartedSpaceComp])

/-- Following the charts of `M` with `Φ` and then with `Ψ` is following them with the composite. -/
theorem chartedSpaceComp_chartedSpaceComp {H'' : Type*} [TopologicalSpace H''] (Φ : H ≃ₜ H')
    (Ψ : H' ≃ₜ H'') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    letI := Φ.chartedSpaceComp M
    Ψ.chartedSpaceComp M = (Φ.trans Ψ).chartedSpaceComp M := by
  let := Φ.chartedSpaceComp M
  refine ChartedSpace.ext ?_ ?_
  · simp [atlas_chartedSpaceComp, image_image, OpenPartialHomeomorph.trans_assoc]
  · ext1 x
    simp [chartAt_chartedSpaceComp, OpenPartialHomeomorph.trans_assoc]

end Homeomorph

/-- The charts of `M` with values in a copy of the model space `H` in another universe. Theorems
stated for a model space in the universe of `M` apply to these charts. -/
@[instance_reducible]
def ChartedSpace.ulift (H : Type*) [TopologicalSpace H] (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : ChartedSpace (ULift.{w} H) M :=
  Homeomorph.ulift.symm.chartedSpaceComp M
