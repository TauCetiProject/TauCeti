/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Images of product sets under extended product charts

The preferred extended chart of a product manifold `M × M'` at `(α, β)` maps a product set
`s ×ˢ t` to the product of the images of `s` and `t` in the preferred extended charts of the
factors (`TauCeti.extChartAt_prod_image_prod`). This complements the componentwise formulas
`TauCeti.extChartAt_prod_apply` and `TauCeti.extChartAt_prod_symm_apply`; it is the form used in
chart computations of measures on products.

A pair of maps `x ↦ (f x, g x)` into a product manifold, read in the preferred extended charts, is
the pair of the chart representatives of `f` and `g` (`TauCeti.writtenInExtChartAt_prodMk`); this
is the form of Mathlib's `writtenInExtChartAt_prod` for a single source.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The preferred chart of `M × M'` at `(α, β)` maps a product set `s ×ˢ t` to the product of the
images of `s` and `t` in the preferred charts of the factors. -/
theorem extChartAt_prod_image_prod (α : M) (β : M') (s : Set M) (t : Set M') :
    extChartAt (I.prod I') (α, β) '' (s ×ˢ t) =
      (extChartAt I α '' s) ×ˢ (extChartAt I' β '' t) := by
  rw [extChartAt_prod, PartialEquiv.prod_coe, prod_image_image_eq]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The chart representative of a pair of maps `x ↦ (f x, g x)` into `M' × N`, in the preferred
extended charts, is the pair of the chart representatives of `f` and `g`. -/
theorem writtenInExtChartAt_prodMk {f : M → M'} {g : M → N} {x : M} :
    writtenInExtChartAt I (I'.prod J) x (fun x ↦ (f x, g x)) =
      fun y ↦ (writtenInExtChartAt I I' x f y, writtenInExtChartAt I J x g y) := by
  ext y <;> simp [writtenInExtChartAt]

end TauCeti
