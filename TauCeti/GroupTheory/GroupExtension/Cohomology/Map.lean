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

* `TauCeti.GroupExtension.exists_hom_iff_map_cohomologyClass_eq`: a prescribed kernel map
  extends over the identity on the quotient precisely when it takes one class to the other.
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

namespace GroupExtension

variable {G M N : Type} [Group G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] {E E' : Type*} [Group E] [Group E']
  {S : GroupExtension M E G} {T : GroupExtension N E' G}

/-- A homomorphism over the identity on the quotient and a prescribed equivariant
map on the kernels exists exactly when the coefficient map sends the source
extension class to the target extension class. -/
theorem exists_hom_iff_map_cohomologyClass_eq (f : M →*[G] N)
    (σ : S.Section) (τ : T.Section) (hσ : σ 1 = 1) (hτ : τ 1 = 1)
    (hS : S.InducesAction) (hT : T.InducesAction) :
    (∃ φ : E →* E', φ.comp S.inl = T.inl.comp f.toMonoidHom ∧ T.rightHom.comp φ = S.rightHom) ↔
      groupCohomology.map (MonoidHom.id G) f.toRepHom 2 (factorSet σ hσ hS).cohomologyClass =
        (factorSet τ hτ hT).cohomologyClass := by
  rw [← FactorSet.cohomologyClass_map]
  constructor
  · rintro ⟨φ, hin, hout⟩
    let υ : T.Section := ⟨fun g ↦ φ (σ g), fun g ↦
      (DFunLike.congr_fun hout (σ g)).trans (by simp)⟩
    have hυ : υ 1 = 1 := by simp [υ, hσ]
    have hfac : (factorSet σ hσ hS).map f = factorSet υ hυ hT := by
      ext ⟨g, h⟩
      apply T.inl_injective
      rw [FactorSet.map_apply, coe_factorSet, coe_factorSet]
      exact (DFunLike.congr_fun hin _).symm.trans
        (σ.map_inl_factorSetFun υ φ (MonoidHom.id G) (fun _ ↦ rfl) g h)
    rw [hfac]
    exact cohomologyClass_factorSet_eq υ τ hυ hτ hT
  · intro h
    obtain ⟨e⟩ := (nonempty_equiv_groupExtension_iff _ τ hτ hT).2 h.symm
    refine ⟨e.symm.toMulEquiv.toMonoidHom.comp (toFactorSetMapHom σ hσ hS f), ?_, ?_⟩
    · ext m
      have he := e.symm.map_inl (f m)
      rw [FactorSet.groupExtension_inl] at he
      exact (congrArg e.symm (DFunLike.congr_fun
        (toFactorSetMapHom_comp_inl σ hσ hS f) m)).trans he
    · ext x
      have he := e.symm.rightHom_map (toFactorSetMapHom σ hσ hS f x)
      rw [FactorSet.groupExtension_rightHom] at he
      exact he.trans (DFunLike.congr_fun (rightHom_comp_toFactorSetMapHom σ hσ hS f) x)

end GroupExtension

end TauCeti
