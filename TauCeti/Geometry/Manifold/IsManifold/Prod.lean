/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Spaces charted on a product model, read in the product of normed spaces

Mathlib's product model `I.prod I'` takes values in the type synonym `ModelProd H H'`, so a space
`M` built from a product, such as a product `M × N` of charted spaces (`prodChartedSpace`), a
quotient of a product manifold or a mapping torus `(ℝ × F) / ℤ`, is charted on `ModelProd E E'`
for the product model `𝓘(𝕜, E).prod 𝓘(𝕜, E')`. When `E` and `E'` are normed spaces, the same
charts take values in the normed space `E × E'` (`TauCeti.chartedSpaceOfModelProd`), and the
product model is `𝓘(𝕜, E × E')` (`modelWithCornersSelf_prod`). Constructions defined only for
manifolds modelled on a normed space `F` with the model `𝓘(𝕜, F)` apply to `M` through these
charts: they are `C^n`-compatible for `𝓘(𝕜, E × E')` when they are for the product model
(`TauCeti.isManifold_chartedSpaceOfModelProd`), manifold derivatives of maps into or out of `M`
are the same for the two models, and so are local diffeomorphisms into `M`.

For a product `M × N` of manifolds modelled on `E` and `E'`, these are the product charts
(`TauCeti.chartedSpaceProd`), which are `C^n`-compatible when the charts of the factors are
(`TauCeti.isManifold_chartedSpaceProd`). For the total space of a fibre bundle, they are the charts
`TauCeti.chartedSpaceTotalSpaceProd` of `TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd`.

`TauCeti.chartedSpaceOfModelProd` and `TauCeti.chartedSpaceProd` are not global instances: the
first would let instance search loop between `E × E'` and `ModelProd E E'`, and on a product of
normed spaces the second would compete with the charts of the normed space itself. They are meant
to be used as local instances.

## Main declarations

* `TauCeti.chartedSpaceOfModelProd`: the charts of `M`, with values in `H × H'` rather than in
  `ModelProd H H'`.
* `TauCeti.isManifold_chartedSpaceOfModelProd`: they form a `C^n` atlas for the model
  `𝓘(𝕜, E × E')`.
* `TauCeti.mfderiv_chartedSpaceOfModelProd_left`, `TauCeti.mfderiv_chartedSpaceOfModelProd_right`
  and `TauCeti.isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff`: manifold derivatives of maps
  into or out of `M`, and local diffeomorphisms into `M`, do not depend on which of the two models
  is used.
* `TauCeti.boundaryless_prod_of_boundaryless` and `TauCeti.isManifold_prod_chartedSpaceOfModelProd`:
  for general models `I` and `I'`, the product model `I.prod I'` read in `H × H'` is boundaryless
  when `I` and `I'` are, and `M` is a manifold for it when it is one for the charts with values in
  `ModelProd H H'`. Instance search does not find Mathlib's instances for the synonym in this form;
  they also cover iterated products such as `𝓘(𝕜, E).prod (𝓘(𝕜, E').prod I)`.
* `TauCeti.chartedSpaceProd`: the product charts of `M × N`, with values in `H × H'`.
* `TauCeti.chartedSpaceProd_chartAt` and `TauCeti.extChartAt_chartedSpaceProd`: the preferred
  (extended) chart at a point of `M × N` is the product of the preferred (extended) charts.
* `TauCeti.isManifold_chartedSpaceProd`: they form a `C^n` atlas for the model `𝓘(𝕜, E × E')`.
-/

public section

open scoped Manifold

namespace TauCeti

section

variable (H H' M : Type*) [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace (ModelProd H H') M]

/-- The charts of a space charted on Mathlib's type synonym `ModelProd H H'`, with values in
`H × H'`. For normed spaces `H` and `H'`, they make `M` a manifold for the model `𝓘(𝕜, H × H')`
whenever it is one for the product model (`TauCeti.isManifold_chartedSpaceOfModelProd`). -/
noncomputable abbrev chartedSpaceOfModelProd : ChartedSpace (H × H') M :=
  ‹ChartedSpace (ModelProd H H') M›

end

section ModelProd

attribute [local instance] chartedSpaceOfModelProd

variable {𝕜 E E' F M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G] {I : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace (ModelProd E E') M] [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- The charts of `M` with values in `E × E'` are `C^n`-compatible for the model `𝓘(𝕜, E × E')`
when they are for the product model. -/
theorem isManifold_chartedSpaceOfModelProd [h : IsManifold (𝓘(𝕜, E).prod 𝓘(𝕜, E')) n M] :
    IsManifold 𝓘(𝕜, E × E') n M := by
  rw [modelWithCornersSelf_prod]
  exact h

/-- The manifold derivative of a map out of `M` is the same for the model `𝓘(𝕜, E × E')` as for the
product model. -/
theorem mfderiv_chartedSpaceOfModelProd_left (g : M → N) (x : M) :
    mfderiv 𝓘(𝕜, E × E') I g x = mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, E')) I g x := by
  rw [modelWithCornersSelf_prod]

/-- The manifold derivative of a map into `M` is the same for the model `𝓘(𝕜, E × E')` as for the
product model. -/
theorem mfderiv_chartedSpaceOfModelProd_right (g : N → M) (y : N) :
    mfderiv I 𝓘(𝕜, E × E') g y = mfderiv I (𝓘(𝕜, E).prod 𝓘(𝕜, E')) g y := by
  rw [modelWithCornersSelf_prod]

/-- A map into `M` is a `C^n` local diffeomorphism for the model `𝓘(𝕜, E × E')` exactly when it is
one for the product model. -/
theorem isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff {g : N → M} :
    IsLocalDiffeomorph I 𝓘(𝕜, E × E') n g ↔ IsLocalDiffeomorph I (𝓘(𝕜, E).prod 𝓘(𝕜, E')) n g := by
  rw [modelWithCornersSelf_prod]

end ModelProd

section ModelProdModel

variable {𝕜 E E' H H' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H]
  [TopologicalSpace H'] (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')

/-- The product of two boundaryless models with corners is boundaryless as a model on `H × H'` with
the product topology, rather than on Mathlib's type synonym `ModelProd H H'`. Like
`TauCeti.chartedSpaceOfModelProd`, this is meant to be used as a local instance. -/
theorem boundaryless_prod_of_boundaryless [I.Boundaryless] [I'.Boundaryless] :
    @ModelWithCorners.Boundaryless 𝕜 _ (E × E') _ _ (H × H') instTopologicalSpaceProd
      (I.prod I') :=
  ModelWithCorners.range_eq_univ_prod I I'

/-- A `C^n` manifold for the product model `I.prod I'` is one for the charts
`TauCeti.chartedSpaceOfModelProd` with values in `H × H'`. Like `TauCeti.chartedSpaceOfModelProd`,
this is meant to be used as a local instance. For the models `𝓘(𝕜, E)` and `𝓘(𝕜, E')` see also
`TauCeti.isManifold_chartedSpaceOfModelProd`, which moreover replaces the product model by
`𝓘(𝕜, E × E')`. -/
theorem isManifold_prod_chartedSpaceOfModelProd {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd H H') M] {n : WithTop ℕ∞} [h : IsManifold (I.prod I') n M] :
    @IsManifold 𝕜 _ (E × E') _ _ (H × H') instTopologicalSpaceProd (I.prod I') n M _
      (chartedSpaceOfModelProd H H' M) :=
  h

end ModelProdModel

section

variable (H H' M N : Type*) [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The product charts of `M × N`, with values in `H × H'` rather than in Mathlib's type synonym
`ModelProd H H'`: the charts `TauCeti.chartedSpaceOfModelProd` of Mathlib's product charts
`prodChartedSpace`. For normed spaces `H` and `H'`, they make `M × N` a manifold for the model
`𝓘(𝕜, H × H')` (`TauCeti.isManifold_chartedSpaceProd`). -/
noncomputable abbrev chartedSpaceProd : ChartedSpace (H × H') (M × N) :=
  chartedSpaceOfModelProd H H' (M × N)

end

attribute [local instance low] chartedSpaceProd

section

variable {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- The preferred chart of `M × N` at `x`, for the product charts with values in `H × H'`, is the
product of the preferred charts at `x.1` and at `x.2`. -/
@[simp, mfld_simps]
theorem chartedSpaceProd_chartAt (x : M × N) :
    chartAt (H × H') x = (chartAt H x.1).prod (chartAt H' x.2) :=
  (rfl)

end

variable {𝕜 E E' M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {n : WithTop ℕ∞}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N]

/-- The product charts of `M × N` are `C^n`-compatible for the model `𝓘(𝕜, E × E')`. -/
theorem isManifold_chartedSpaceProd [IsManifold 𝓘(𝕜, E) n M] [IsManifold 𝓘(𝕜, E') n N] :
    IsManifold 𝓘(𝕜, E × E') n (M × N) :=
  isManifold_chartedSpaceOfModelProd

/-- The preferred extended chart of `M × N` at `x`, for the model `𝓘(𝕜, E × E')` and the product
charts with values in `E × E'`, is the product of the preferred extended charts at `x.1` and at
`x.2`. This is not a `simp` lemma: `simp` unfolds `extChartAt` on the left-hand side, and then
closes the goal with `TauCeti.chartedSpaceProd_chartAt`. -/
theorem extChartAt_chartedSpaceProd (x : M × N) :
    extChartAt 𝓘(𝕜, E × E') x = (extChartAt 𝓘(𝕜, E) x.1).prod (extChartAt 𝓘(𝕜, E') x.2) := by
  rw [modelWithCornersSelf_prod]
  exact extChartAt_prod x

end TauCeti
