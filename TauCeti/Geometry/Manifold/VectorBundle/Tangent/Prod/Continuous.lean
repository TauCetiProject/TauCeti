/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Continuous vector fields on a product manifold

A tangent vector of `M × N` at `p` is a pair of tangent vectors of the factors at `p.1` and `p.2`
(`TauCeti.Manifold.tangentSpaceProdEquiv`). This file shows that this identification preserves
continuity on total spaces: vector fields along the two factors assemble to a continuous vector
field along `M × N`.

## Main results

* `TauCeti.Manifold.continuous_mk_tangentSpaceProdEquiv_symm`: a pair of continuous vector fields
  along the two factors gives a continuous vector field along `M × N`.
-/

public section

open Bundle Manifold
open scoped Manifold

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- **Vector fields along the two factors give a vector field along the product.** If
`z ↦ (x z, a z)` and `z ↦ (y z, b z)` are continuous maps into the tangent bundles of `M` and `N`,
then `z ↦ ((x z, y z), (a z, b z))` is continuous into the tangent bundle of `M × N`. -/
theorem continuous_mk_tangentSpaceProdEquiv_symm
    {Z : Type*} [TopologicalSpace Z] {f : Z → M × N} {a : ∀ z, TangentSpace I (f z).1}
    {b : ∀ z, TangentSpace J (f z).2}
    (ha : Continuous fun z ↦ (⟨(f z).1, a z⟩ : TangentBundle I M))
    (hb : Continuous fun z ↦ (⟨(f z).2, b z⟩ : TangentBundle J N)) :
    Continuous fun z ↦ (⟨f z, (tangentSpaceProdEquiv (f z)).symm (a z, b z)⟩ :
      TangentBundle (I.prod J) (M × N)) := by
  simp_rw [mk_tangentSpaceProdEquiv_symm]
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp (ha.prodMk hb)

end TauCeti.Manifold
