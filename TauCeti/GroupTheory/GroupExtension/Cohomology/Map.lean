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
import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
import TauCeti.GroupTheory.GroupExtension.Lift
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Pushing factor sets forward along a coefficient map

An equivariant homomorphism `f : M →*[G] N` of `G`-modules pushes a factor set `α` of `G` with
values in `M` forward to the factor set `TauCeti.FactorSet.map α f` with values in `N`. On
cohomology classes this is Mathlib's map `groupCohomology.map (MonoidHom.id G) φ 2`, for `f` read as
the morphism of representations `φ = MulDistribMulActionHom.toRepHom f`
(`TauCeti.FactorSet.cohomologyClass_map`).

More generally, a homomorphism `q : G' →* G` and a homomorphism `f : M →* N` that is equivariant
along `q` transport `α` to the factor set `TauCeti.FactorSet.mapAlong` of `G'` with values in `N`.
Its class is the image of the class of `α` under `groupCohomology.map q`
(`TauCeti.FactorSet.cohomologyClass_mapAlong`).

## Main results

* `TauCeti.GroupExtension.exists_hom_iff_map_cohomologyClass_eq`: a prescribed kernel map
  extends over the identity on the quotient precisely when it takes one class to the other.
* `TauCeti.FactorSet.cohomologyClass_map`: **the class of the pushforward is the image of the class
  under `groupCohomology.map (MonoidHom.id G) f.toRepHom 2`.**
* `TauCeti.FactorSet.cohomologyClass_mapAlong`: the class of `α.mapAlong q f hf` is the image of the
  class of `α` under the map `H²(G, M) → H²(G', N)` given by `q` and `f`.
* `groupCohomology.map_toRepHom_two_eq_card_nsmul`: the norm of a finite normal subgroup
  `N` multiplies `H²(G, M)` by the order of `N`.
* `TauCeti.GroupExtension.map_cohomologyClass_factorSet_eq_map`: a homomorphism of extensions over
  `q` identifies the image of the class of the source with the pullback along `q` of the class of
  the target.
* `TauCeti.GroupExtension.map_cohomologyClass_factorSet_eq_natCard_nsmul`: if a homomorphism of
  extensions over `q` is the norm of `q.ker` on the kernels, then the class of the target inflates
  to the class of the source multiplied by the order of `q.ker`.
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

/-- **The class of the transport of a factor set** is the image of its class under the map
`H²(G, M) → H²(G', N)` given by `q` and `f`. -/
theorem cohomologyClass_mapAlong {G G' M N : Type} [Group G] [Group G'] [CommGroup M] [CommGroup N]
    [MulDistribMulAction G M] [MulDistribMulAction G' N] (α : FactorSet G M)
    (q : G' →* G) (f : M →* N) (hf : ∀ g m, f (q g • m) = g • f m) :
    (α.mapAlong q f hf).cohomologyClass =
      groupCohomology.map q (Rep.mapOfMulDistribMulAction q f hf) 2 α.cohomologyClass := by
  let : MulDistribMulAction G' M := MulDistribMulAction.compHom M q
  let f' : M →*[G'] N := { f with map_smul' := hf }
  have h : α.mapAlong q f hf = (α.comap q fun _ _ ↦ rfl).map f' :=
    FactorSet.ext fun p ↦ by
      rw [mapAlong_apply, map_apply, comap_apply]
      rfl
  rw [h, cohomologyClass_map, cohomologyClass_comap, ← ModuleCat.comp_apply,
    ← groupCohomology.map_comp]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr (by simp)
    (congrArg (·.hom.toLinearMap)
      (Rep.mapOfMulDistribMulAction_eq_comp q (fun _ _ ↦ rfl) f')) 2)) _).symm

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

section Inflation

variable {G H M N : Type} [Group G] [Group H] [CommGroup M] [CommGroup N] [MulDistribMulAction H M]
  [MulDistribMulAction G N] {E E' : Type*} [Group E] [Group E']
  {S : GroupExtension M E H} {T : GroupExtension N E' G}

/-- **Naturality of extension classes.** Let `φ` be a homomorphism from an extension `S` of `H` by
`M` to an extension `T` of `G` by `N`, over `q : H →* G`, and let `f : M →*[H] N` be its restriction
to the kernels, for the action of `H` on `N` through `q`. Then the image of the class of `S` under
`f` is the pullback along `q` of the class of `T`. -/
theorem map_cohomologyClass_factorSet_eq_map (q : H →* G) [MulDistribMulAction H N]
    (hq : ∀ (h : H) (n : N), h • n = q h • n) (f : M →*[H] N) (φ : E →* E')
    (hin : φ.comp S.inl = T.inl.comp f.toMonoidHom)
    (hout : T.rightHom.comp φ = q.comp S.rightHom) (hS : S.InducesAction) (hT : T.InducesAction)
    (σ : S.Section) (hσ : σ 1 = 1) (τ : T.Section) (hτ : τ 1 = 1) :
    groupCohomology.map (MonoidHom.id H) f.toRepHom 2 (factorSet σ hσ hS).cohomologyClass =
      groupCohomology.map q (Rep.resOfMulDistribMulActionHom q hq) 2
        (factorSet τ hτ hT).cohomologyClass := by
  have hin' (m : M) : φ (S.inl m) = T.inl (f m) := DFunLike.congr_fun hin m
  -- `φ` carries the section `σ` to the section `τ`, up to a cochain `u` with values in `N`.
  choose u hu using σ.exists_map_section_eq_inl_mul τ φ q hout
  have key (g h : H) : f (factorSetFun σ (g, h)) =
      u g * q g • u h * (u (g * h))⁻¹ * factorSetFun τ (q g, q h) := by
    apply T.inl_injective
    rw [← hin', inl_factorSetFun, mul_right_comm _ _ (factorSetFun τ _)]
    simp only [map_mul, map_inv, hu, τ.inl_smul hT, inl_factorSetFun]
    group
  rw [← FactorSet.cohomologyClass_map, ← FactorSet.cohomologyClass_comap]
  refine (FactorSet.cohomologyClass_eq_iff _ _).2 ⟨u, fun g h ↦ ?_⟩
  simp only [FactorSet.map_apply, FactorSet.comap_apply, coe_factorSet, key, hq]
  rw [mul_div_cancel_right, div_eq_mul_inv]
  ac_rfl

/-- **Inflation of extension classes along a norm.** Let `φ` be a homomorphism from an extension `S`
of `H` by `M` to an extension `T` of `G` by `N`, over `q : H →* G`, and let `i : N →* M` be
equivariant along `q`. Suppose that `φ` followed by `i` is the norm `m ↦ ∏ k : q.ker, k • m` of the
kernel of `q` on `M`. Then the class of `T` inflates to the class of `S` multiplied by the order of
the kernel of `q`. -/
theorem map_cohomologyClass_factorSet_eq_natCard_nsmul (q : H →* G) [Fintype q.ker]
    (f : M →* N) (i : N →* M) (hi : ∀ (h : H) (n : N), i (q h • n) = h • i n)
    (hif : ∀ m, i (f m) = ∏ k : q.ker, (k : H) • m) (φ : E →* E')
    (hin : φ.comp S.inl = T.inl.comp f) (hout : T.rightHom.comp φ = q.comp S.rightHom)
    (hS : S.InducesAction) (hT : T.InducesAction) (σ : S.Section) (hσ : σ 1 = 1)
    (τ : T.Section) (hτ : τ 1 = 1) :
    groupCohomology.map q (Rep.mapOfMulDistribMulAction q i hi) 2
        (factorSet τ hτ hT).cohomologyClass =
      Nat.card q.ker • (factorSet σ hσ hS).cohomologyClass := by
  have hin' (m : M) : φ (S.inl m) = T.inl (f m) := DFunLike.congr_fun hin m
  have hout' (e : E) : T.rightHom (φ e) = q (S.rightHom e) := DFunLike.congr_fun hout e
  have hf (h : H) (m : M) : f (h • m) = q h • f m := by
    obtain ⟨e, rfl⟩ := S.rightHom_surjective h
    apply T.inl_injective
    rw [← hout', hT.inl_smul, ← hin', ← hin', hS.inl_smul, map_mul, map_mul, map_inv]
  -- the action of `H` on `N` through `q`, for which `f` and `i` are equivariant
  let _ : MulDistribMulAction H N := .compHom N q
  let f' : M →*[H] N := { f with map_smul' := hf }
  let i' : N →*[H] M := { i with map_smul' := hi }
  have h := map_cohomologyClass_factorSet_eq_map q (fun _ _ ↦ rfl) f' φ hin hout hS hT σ hσ τ hτ
  rw [← groupCohomology.map_toRepHom_two_eq_card_nsmul q.ker (i'.comp f') hif]
  rw [MulDistribMulActionHom.toRepHom_comp, groupCohomology.map_id_comp, ModuleCat.comp_apply, h,
    ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr (by simp)
    (congrArg (·.hom.toLinearMap)
      (Rep.mapOfMulDistribMulAction_eq_comp q (fun _ _ ↦ rfl) i')) 2)) _

end Inflation

end GroupExtension

end TauCeti
