/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Spaces charted on a product model, read in the product of normed spaces

Mathlib's product model `I.prod I'` takes values in the type synonym `ModelProd H H'`, so a space
`M` built from a product, such as a quotient of a product manifold or a mapping torus
`(ℝ × F) / ℤ`, is charted on `ModelProd E E'` for the product model `𝓘(𝕜, E).prod 𝓘(𝕜, E')`. When
`E` and `E'` are normed spaces, the same charts take values in the normed space `E × E'`
(`TauCeti.chartedSpaceOfModelProd`), and the product model is `𝓘(𝕜, E × E')`
(`modelWithCornersSelf_prod`). Constructions defined only for manifolds modelled on a normed space
`F` with the model `𝓘(𝕜, F)` apply to `M` through these charts: they are `C^n`-compatible for
`𝓘(𝕜, E × E')` when they are for the product model
(`TauCeti.isManifold_chartedSpaceOfModelProd`), manifold derivatives of maps into or out of `M`
are the same for the two models, and so are local diffeomorphisms into `M`.

`TauCeti.chartedSpaceOfModelProd` is not a global instance: it would let instance search loop
between `E × E'` and `ModelProd E E'`. It is meant to be used as a local instance.

## Main declarations

* `TauCeti.chartedSpaceOfModelProd`: the charts of `M`, with values in `H × H'` rather than in
  `ModelProd H H'`.
* `TauCeti.isManifold_chartedSpaceOfModelProd`: they form a `C^n` atlas for the model
  `𝓘(𝕜, E × E')`.
* `TauCeti.mfderiv_chartedSpaceOfModelProd_left`, `TauCeti.mfderiv_chartedSpaceOfModelProd_right`
  and `TauCeti.isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff`: manifold derivatives of maps
  into or out of `M`, and local diffeomorphisms into `M`, do not depend on which of the two models
  is used.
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

end TauCeti
