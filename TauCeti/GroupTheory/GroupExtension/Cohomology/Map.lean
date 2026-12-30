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
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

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
* `groupCohomology.map_toRepHom_two_eq_card_nsmul`: the norm of a finite normal subgroup
  `N` multiplies `H²(G, M)` by the order of `N`.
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

namespace groupCohomology

open TauCeti

variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- **The norm of a finite normal subgroup `N` acts on `H²(G, M)` as the order of `N`**: if
`f : M →*[G] M` is `m ↦ ∏ n : N, n • m`, then the map it induces on `H²(G, M)` is multiplication by
the cardinality of `N`. -/
theorem map_toRepHom_two_eq_card_nsmul (N : Subgroup G) [N.Normal] [Fintype N]
    (f : M →*[G] M) (hf : ∀ m, f m = ∏ n : N, (n : G) • m)
    (x : groupCohomology (Rep.ofMulDistribMulAction G M) 2) :
    groupCohomology.map (MonoidHom.id G) f.toRepHom 2 x = Nat.card N • x := by
  obtain ⟨α, rfl⟩ := FactorSet.exists_cohomologyClass_eq x
  rw [← FactorSet.cohomologyClass_map, eq_comm, FactorSet.nsmul_cohomologyClass_eq_iff]
  refine ⟨fun g ↦ ∏ n : N, (α (g, n) / α (n, g)), fun g h ↦ ?_⟩
  -- `sum_smul_apply_of_isCocycle₂` computes the norm of a value of `α`, written additively.
  have key := congrArg Additive.toMul
    (TauCeti.groupCohomology.sum_smul_apply_of_isCocycle₂ N α.isCocycle₂_ofMul g h)
  simp only [toMul_add, toMul_sub, toMul_sum, toMul_nsmul, Additive.toMul_smul, toMul_ofMul] at key
  simp only [FactorSet.map_apply, hf, key, div_mul_cancel_left, Finset.prod_div_distrib, smul_div',
    mul_inv, inv_div, div_div_div_eq, mul_comm]

end groupCohomology

namespace TauCeti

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
    rw [← factorSet_monoidHomComp σ hσ hS hT f φ hin hout]
    exact cohomologyClass_factorSet_eq _ τ _ hτ hT
  · intro h
    obtain ⟨e⟩ := (nonempty_equiv_groupExtension_iff _ τ hτ hT).2 h.symm
    refine ⟨e.symm.toMulEquiv.toMonoidHom.comp (toFactorSetMapHom σ hσ hS f), ?_, ?_⟩
    · ext m
      have hin := DFunLike.congr_fun (toFactorSetMapHom_comp_inl σ hσ hS f) m
      simp only [MonoidHom.comp_apply] at hin
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        GroupExtension.Equiv.toMulEquiv_eq_coe, GroupExtension.Equiv.coe_toMulEquiv]
      rw [hin, ← FactorSet.groupExtension_inl, GroupExtension.Equiv.map_inl]
    · ext x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        GroupExtension.Equiv.toMulEquiv_eq_coe, GroupExtension.Equiv.coe_toMulEquiv,
        GroupExtension.Equiv.rightHom_map, FactorSet.groupExtension_rightHom]
      simpa only [MonoidHom.comp_apply] using
        DFunLike.congr_fun (rightHom_comp_toFactorSetMapHom σ hσ hS f) x

end GroupExtension

end TauCeti
