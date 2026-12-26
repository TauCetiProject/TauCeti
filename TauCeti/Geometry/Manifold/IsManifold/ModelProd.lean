/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Prod

/-!
# Product models with corners read in the product of the model spaces

Mathlib's product `I.prod I'` of models with corners takes values in the type synonym
`ModelProd H H'` of `H × H'`. A construction for a model `I : ModelWithCorners 𝕜 F F` on a normed
space `F` applies to `I.prod I'` for `I` on `E` and `I'` on `E'`, with `F = E × E'`, once the
hypotheses on `I.prod I'` are known for the product topology of `E × E'` and for the charts
`TauCeti.chartedSpaceOfModelProd` with values in `E × E'`. Instance search does not find Mathlib's
instances for the synonym in this form. This file states them.

Like `TauCeti.chartedSpaceOfModelProd`, these statements are not global instances. They are meant to
be used as local instances. Since both apply to factors that are products themselves, they cover
iterated products such as `𝓘(𝕜, E).prod (𝓘(𝕜, E').prod I)`.

## Main results

* `TauCeti.boundaryless_prod_of_boundaryless`: a product of boundaryless models is boundaryless,
  read in `H × H'`.
* `TauCeti.isManifold_prod_chartedSpaceOfModelProd`: a manifold for a product model is one for the
  charts with values in `H × H'`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 E E' H H' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H]
  [TopologicalSpace H'] (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')

/-- The product of two boundaryless models with corners is boundaryless as a model on `H × H'` with
the product topology, rather than on Mathlib's type synonym `ModelProd H H'`. -/
theorem boundaryless_prod_of_boundaryless [I.Boundaryless] [I'.Boundaryless] :
    @ModelWithCorners.Boundaryless 𝕜 _ (E × E') _ _ (H × H') instTopologicalSpaceProd
      (I.prod I') :=
  ModelWithCorners.range_eq_univ_prod I I'

/-- A `C^n` manifold for the product model `I.prod I'` is one for the charts
`TauCeti.chartedSpaceOfModelProd` with values in `H × H'`. For the models `𝓘(𝕜, E)` and `𝓘(𝕜, E')`
see also `TauCeti.isManifold_chartedSpaceOfModelProd`, which moreover replaces the product model by
`𝓘(𝕜, E × E')`. -/
theorem isManifold_prod_chartedSpaceOfModelProd {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd H H') M] {n : WithTop ℕ∞} [h : IsManifold (I.prod I') n M] :
    @IsManifold 𝕜 _ (E × E') _ _ (H × H') instTopologicalSpaceProd (I.prod I') n M _
      (chartedSpaceOfModelProd H H' M) :=
  h

end TauCeti
