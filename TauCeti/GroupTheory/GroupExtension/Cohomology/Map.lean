/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Pushing factor sets forward along a coefficient map

An equivariant homomorphism `f : M →*[G] N` of `G`-modules pushes a factor set `α` of `G` with
values in `M` forward to the factor set `TauCeti.FactorSet.map α f` with values in `N`. On
cohomology classes this is Mathlib's map `groupCohomology.map (MonoidHom.id G) φ 2`, for `f` read as
the morphism of representations `φ = MulDistribMulActionHom.toRepHom f`
(`TauCeti.FactorSet.cohomologyClass_map`).

## Main results

* `TauCeti.FactorSet.cohomologyClass_map`: **the class of the pushforward is the image of the class
  under `groupCohomology.map (MonoidHom.id G) f.toRepHom 2`.**
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti

namespace FactorSet

variable {G M N : Type} [Group G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- **Naturality of the class of a factor set in the coefficients**: the class of the pushforward
of `α` along `f` is the image of the class of `α` under the map `H²(G, M) → H²(G, N)` induced by
`f`. -/
theorem cohomologyClass_map (α : FactorSet G M) :
    (α.map f).cohomologyClass =
      groupCohomology.map (MonoidHom.id G) f.toRepHom 2 α.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, H2π_comp_map_apply]
  congr 1
  ext p
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, coe_toCocycles₂, coe_toCocycles₂,
    MulDistribMulActionHom.toRepHom_hom_apply]
  simp only [map_apply, MonoidHom.id_apply, toMul_ofMul]
  -- Both sides are now `Additive.ofMul (f (α _))`; they differ only in the type of the equation,
  -- the carrier of `Rep.ofMulDistribMulAction G N`, which is `Additive N` by definition.
  rfl

end FactorSet

end TauCeti
