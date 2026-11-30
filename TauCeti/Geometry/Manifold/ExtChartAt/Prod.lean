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

`TauCeti.continuousOn_prod_extChartAt_symm` and
`TauCeti.isOpen_inter_preimage_prod_extChartAt_symm` give continuity and open preimages of the
inverse-chart pullback `q ↦ (q.1, (q.2.1, (extChartAt I α).symm q.2.2))` on `P × (Q × E)`.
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

/-- The inverse-chart pullback map `q ↦ (q.1, (q.2.1, (extChartAt I α).symm q.2.2))` is
continuous where `q.2.2 ∈ (extChartAt I α).target`. -/
theorem continuousOn_prod_extChartAt_symm {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (α : M) :
    ContinuousOn (fun q : P × (Q × E) ↦ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)))
      {q | q.2.2 ∈ (extChartAt I α).target} :=
  continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
    ((continuousOn_extChartAt_symm α).comp (continuous_snd.comp continuous_snd).continuousOn
      fun _ hq ↦ hq))

/-- Lifting an open set `W ⊆ P × (Q × M)` through the chart at `α` yields an open subset of
`P × (Q × E)`. -/
theorem isOpen_inter_preimage_prod_extChartAt_symm [I.Boundaryless] {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] (α : M) {W : Set (P × (Q × M))} (hW : IsOpen W) :
    IsOpen {q : P × (Q × E) |
      q.2.2 ∈ (extChartAt I α).target ∧ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)) ∈ W} :=
  (continuousOn_prod_extChartAt_symm (I := I) α).isOpen_inter_preimage
    ((isOpen_extChartAt_target α).preimage (continuous_snd.comp continuous_snd)) hW

end TauCeti
