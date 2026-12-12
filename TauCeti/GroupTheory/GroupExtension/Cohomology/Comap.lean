/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The class of the pullback of a factor set

Let `f : G' →* G` be a homomorphism and let `M` carry actions of `G` and `G'` with
`g' • m = f g' • m`. A factor set `α` of `G` with values in `M` pulls back to the factor set
`(g'₁, g'₂) ↦ α (f g'₁, f g'₂)` of `G'` (`TauCeti.FactorSet.comap`, defined with the twisted
products in `TauCeti/GroupTheory/GroupExtension/Of/FactorSet.lean`). On cohomology classes this is
Mathlib's map `groupCohomology.map f φ 2 : H²(G, M) → H²(G', M)`, for the identity of `M` read as
the morphism of representations `φ = TauCeti.Rep.resOfMulDistribMulActionHom f hf` from the
restriction along `f` of the `G`-module `M` to the `G'`-module `M`
(`TauCeti.FactorSet.cohomologyClass_comap`).

## Main results

* `TauCeti.FactorSet.cohomologyClass_comap`: **the class of the pullback is the image of the class
  under `groupCohomology.map f (TauCeti.Rep.resOfMulDistribMulActionHom f hf) 2`.**
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti

namespace FactorSet

variable {G G' M : Type} [Group G] [Group G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- **Naturality of the class of a factor set**: the class of the pullback of `α` along `f` is the
image of the class of `α` under the map `H²(G, M) → H²(G', M)` induced by `f`. -/
theorem cohomologyClass_comap (α : FactorSet G M) :
    (α.comap f hf).cohomologyClass =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f hf) 2 α.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, H2π_comp_map_apply]
  congr 1
  ext p
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, coe_toCocycles₂, coe_toCocycles₂]
  simp only [comap_apply]
  exact (Rep.resOfMulDistribMulActionHom_hom_apply f hf _).symm

end FactorSet

end TauCeti
