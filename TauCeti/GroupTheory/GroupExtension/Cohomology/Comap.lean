/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Restriction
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

In particular the class of the restriction of a group extension to a subgroup `H` of the quotient
is the restriction of its class to `H`.

## Main results

* `TauCeti.FactorSet.cohomologyClass_comap`: **the class of the pullback is the image of the class
  under `groupCohomology.map f (TauCeti.Rep.resOfMulDistribMulActionHom f hf) 2`.**
* `GroupExtension.InducesAction.cohomologyClass_factorSet_restrict`: the class of the restriction
  of an extension to a subgroup is the restriction of its class.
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

namespace GroupExtension

open TauCeti TauCeti.GroupExtension

variable {M G : Type} {E : Type*} [CommGroup M] [Group E] [Group G] [MulDistribMulAction G M]
  {S : GroupExtension M E G}

/-- **The class of the restriction of an extension to a subgroup** `H` of the quotient is the
restriction of its class to `H`. -/
theorem InducesAction.cohomologyClass_factorSet_restrict (hS : S.InducesAction) (σ : S.Section)
    (hσ : σ 1 = 1) (H : Subgroup G) :
    (factorSet (σ.restrict H) ((σ.restrict_one_eq_one_iff H).2 hσ)
        (hS.restrict H)).cohomologyClass =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.ofMulDistribMulAction G M))) 2
        (factorSet σ hσ hS).cohomologyClass := by
  have hH (g : H) (m : M) : g • m = H.subtype g • m := Subgroup.smul_def g m
  have h : factorSet (σ.restrict H) ((σ.restrict_one_eq_one_iff H).2 hσ) (hS.restrict H) =
      (factorSet σ hσ hS).comap H.subtype hH := by
    ext p
    rw [FactorSet.comap_apply, coe_factorSet, coe_factorSet]
    exact σ.factorSetFun_restrict H _ _
  -- The representation of `H` on `M` is the restriction of that of `G` by definition, so the
  -- identity of the restriction is a morphism between the two.
  have hid : Rep.resOfMulDistribMulActionHom H.subtype hH =
      𝟙 (Rep.res H.subtype (Rep.ofMulDistribMulAction G M)) :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x : Additive M ↦
      Rep.resOfMulDistribMulActionHom_hom_apply H.subtype hH x
  exact (congrArg _ h).trans <| (FactorSet.cohomologyClass_comap _ hH _).trans <|
    congrArg (fun φ ↦ groupCohomology.map H.subtype φ 2 (factorSet σ hσ hS).cohomologyClass) hid

end GroupExtension
