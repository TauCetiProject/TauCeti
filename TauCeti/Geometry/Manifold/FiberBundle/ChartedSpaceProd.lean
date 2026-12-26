/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Prod

/-!
# Charts of the total space of a fibre bundle with values in a product

Mathlib charts the total space of a fibre bundle with fibre `F` over a charted space modelled on
`HB` by the trivializations of the bundle followed by the charts of the base
(`FiberBundle.chartedSpace`), with values in the type synonym `ModelProd HB F`. The same charts
take values in the product `HB × F`: they are the charts `TauCeti.chartedSpaceOfModelProd` of
Mathlib's charts of the total space. When the base is modelled on a normed space `E` and the fibre
`F` is a normed space, this reads the total space as modelled on the normed space `E × F`, as
needed, for instance, to give it a homological orientation modelled on `E × F`.

Like `TauCeti.chartedSpaceProd` for products of charted spaces,
`TauCeti.chartedSpaceTotalSpaceProd` is not a global instance: it would give the total space a
second charted-space structure. It is meant to be used as a local instance.

## Main definitions

* `TauCeti.chartedSpaceTotalSpaceProd`: the charts of the total space of a fibre bundle, with
  values in `HB × F`.

## Main results

* `TauCeti.chartedSpaceTotalSpaceProd_chartAt`: its chart at a point is Mathlib's chart there, the
  trivialization at the base point followed by the chart of the base.
-/

public section

open Bundle

namespace TauCeti

variable (HB F : Type*) {B : Type*} (E : B → Type*) [TopologicalSpace HB] [TopologicalSpace B]
  [ChartedSpace HB B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The charts of the total space of a fibre bundle with fibre `F` over a charted space modelled on
`HB`, with values in the product `HB × F` rather than in Mathlib's type synonym `ModelProd HB F`
(`FiberBundle.chartedSpace`): the charts `TauCeti.chartedSpaceOfModelProd` of the total space. It
is meant to be used as a local instance. -/
noncomputable abbrev chartedSpaceTotalSpaceProd : ChartedSpace (HB × F) (TotalSpace F E) :=
  chartedSpaceOfModelProd HB F (TotalSpace F E)

variable {HB F E} in
/-- The chart at `x` of the total space, with values in `HB × F`, is Mathlib's chart at `x`
(`FiberBundle.chartedSpace_chartAt`): the trivialization at the base point followed by the chart
of the base. -/
theorem chartedSpaceTotalSpaceProd_chartAt (x : TotalSpace F E) :
    letI := chartedSpaceTotalSpaceProd HB F E
    chartAt (HB × F) x =
      (trivializationAt F E x.proj).toOpenPartialHomeomorph.trans
        ((chartAt HB x.proj).prod (OpenPartialHomeomorph.refl F)) :=
  FiberBundle.chartedSpace_chartAt x

end TauCeti
