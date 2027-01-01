/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.GroupTheory.Coset.Transport
import TauCeti.GroupTheory.GroupExtension.Equiv.Cocycles
import TauCeti.GroupTheory.GroupExtension.LiftObstruction
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Restriction
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic

/-!
# The relative Weil group of an intermediate field

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois. This file constructs a continuous homomorphism
`W_{L/E} → W_{L/K}` of relative Weil groups. It is the identity on the idele classes `C_L`, and it
lies over the inclusion `Gal(L/E) → Gal(L/K)`. The first property implies the second one, and it
determines the homomorphism up to conjugation by an element of `C_L`. The homomorphism is an open
embedding, and its image is the inverse image of `Gal(L/E)`, a subgroup of index `[E:K]`.
Representations of `W_{L/K}` are restricted to `W_{L/E}` along this homomorphism.

The homomorphism exists because the fundamental class of `L/K` restricts to the fundamental class of
`L/E`. It is unique up to conjugation because `H¹(Gal(L/E), C_L) = 0`. A homomorphism that is the
identity on `C_L` lies over the inclusion because `Gal(L/K)` acts faithfully on `C_L`.

The inclusions are compatible with each other in a tower, and with the transition maps
`W_{M/K} → W_{L/K}`, up to conjugation by `C_L`. If the transfer `W_{L/E} → C_L` sends `w` to the
image of an idele class `c` of `E`, then the transfer `W_{L/K} → C_L` sends the image of `w` to the
image of the norm `N_{E/K} c`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilInclusion K E L`: the inclusion `W_{L/E} → W_{L/K}`.
* `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroup K E L`: its image, an open subgroup of finite
  index, and `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroupEquiv K L`: the topological
  isomorphism of `W_{L/E}` with this image.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `relativeGlobalWeilInclusion_inl`, `rightHom_relativeGlobalWeilInclusion`: it is the identity on
  `C_L`, and it lies over the inclusion `Gal(L/E) → Gal(L/K)`.
* `isOpenEmbedding_relativeGlobalWeilInclusion`, `range_relativeGlobalWeilInclusion`,
  `index_range_relativeGlobalWeilInclusion`: it is an open embedding onto the inverse image of
  `Gal(L/E)`, which has index `[E:K]`.
* `existsUnique_relativeGlobalWeilInclusion_comp_eq`: a homomorphism to `W_{L/K}` with values over
  `Gal(L/E)` factors uniquely through it.
* `rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq`: a homomorphism `W_{L/E} → W_{L/K}`
  that is the identity on `C_L` lies over the inclusion `Gal(L/E) → Gal(L/K)`.
* `exists_eq_conj_relativeGlobalWeilInclusion`: it is unique up to conjugation by `C_L`.
* `exists_relativeGlobalWeilInclusion_self_eq_conj`,
  `exists_relativeGlobalWeilInclusion_comp_eq_conj`: for `E = K` it is a conjugation by `C_L`, and
  in a tower the inclusions are compatible up to such a conjugation.
* `exists_relativeGlobalWeilTransition_relativeGlobalWeilInclusion_eq_conj`: it commutes with the
  transition maps up to conjugation by `C_L`.
* `relativeGlobalWeilTransition_relativeGlobalWeilInclusion`: the transition map
  `W_{M/K} → W_{L/K}` restricts on `W_{M/L}` to the reciprocity map to `C_L`.
* `transfer_relativeGlobalWeilInclusion`: the transfers are related by the norm `N_{E/K}`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K E L : Type) [Field K] [Field E] [Field L] [NumberField K] [NumberField E]
  [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [IsGalois K L]
  [IsGalois E L]

omit [NumberField E] [IsGalois E L] in
/-- The inverse image of `Gal(L/E)` in the relative Weil extension of `L/K` induces the Galois
action of `Gal(L/E)` on the idele classes of `L`. -/
private theorem inducesAction_pullback_relativeGlobalWeilExtension :
    ((relativeGlobalWeilExtension K L).pullback
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))).InducesAction := by
  have h := GroupExtension.InducesAction.pullback (N := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L)
    (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))
  refine inducesAction_iff.2 fun e c ↦ ?_
  let := MulDistribMulAction.compHom (IdeleClassGroup (𝓞 L) L)
    (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))
  -- By the definition of `MulDistribMulAction.compHom`, `σ` acts as `restrictScalarsHom K σ`.
  exact (inducesAction_iff.1 h e c).trans (ideleClass_restrictScalars_smul K _ c)

/-- The class of the inverse image of `Gal(L/E)` is the fundamental class of `L/E`. -/
private theorem cohomologyClass_factorSet_pullback_relativeGlobalWeilExtension
    (σ : ((relativeGlobalWeilExtension K L).pullback
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))).Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ (inducesAction_pullback_relativeGlobalWeilExtension K E L)).cohomologyClass =
      ideleClassFundamentalClass E L := by
  rw [← liftObstruction_eq_cohomologyClass_factorSet,
    liftObstruction_eq_map_cohomologyClass_factorSet (M := IdeleClassGroup (𝓞 L) L)
      (hS := inducesAction_relativeGlobalWeilExtension K L)
      (σ := normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom)
      (hσ := normalizeSection_one _), cohomologyClass_factorSet_relativeGlobalWeilExtension,
    ← ideleClassRes_ideleClassFundamentalClass K E L, ideleClassRes_apply]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ?_) _
  refine groupCohomology.map_congr rfl ?_ 2
  -- Both coefficient maps are the identity of `C_L`.
  exact LinearMap.ext fun c : Additive (IdeleClassGroup (𝓞 L) L) ↦
    (Rep.resOfMulDistribMulActionHom_hom_apply _ _ c).trans
    (Rep.mapOfMulDistribMulAction_hom_apply _ (MonoidHom.id _) _ c).symm

/-- A homomorphism `W_{L/E} → W_{L/K}` that is the identity on `C_L` and lies over the inclusion of
Galois groups. -/
private theorem exists_relativeGlobalWeilInclusion :
    ∃ φ : RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L,
      φ.comp (relativeGlobalWeilExtension E L).inl = (relativeGlobalWeilExtension K L).inl ∧
      (relativeGlobalWeilExtension K L).rightHom.comp φ =
        (AlgEquiv.restrictScalarsHom K).comp (relativeGlobalWeilExtension E L).rightHom := by
  let S := (relativeGlobalWeilExtension K L).pullback
    (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K))
  obtain ⟨e⟩ := (nonempty_equiv_relativeGlobalWeilExtension_iff
    (inducesAction_pullback_relativeGlobalWeilExtension K E L)
    (normalizeSection S.surjInvRightHom) (normalizeSection_one _)).2 (by
      rw [cohomologyClass_factorSet_pullback_relativeGlobalWeilExtension,
        ideleClassInv_ideleClassFundamentalClass])
  refine ⟨((relativeGlobalWeilExtension K L).pullbackSnd _).comp e.symm.toMulEquiv.toMonoidHom,
    MonoidHom.ext fun c ↦ ?_, MonoidHom.ext fun w ↦ ?_⟩
  · exact (congrArg _ (e.symm.map_inl c)).trans
      (DFunLike.congr_fun (pullbackSnd_comp_inl _ _) c)
  · exact (DFunLike.congr_fun (rightHom_comp_pullbackSnd _ _) _).trans
      (congrArg (AlgEquiv.restrictScalarsHom K) (e.symm.rightHom_map w))

/-- **The inclusion `W_{L/E} → W_{L/K}`** of the relative Weil group of an intermediate field `E` of
a finite Galois extension `L/K` of number fields. It is a choice of a continuous homomorphism that
is the identity on `C_L` and lies over the inclusion `Gal(L/E) → Gal(L/K)`. Such a homomorphism is
unique up to conjugation by an element of `C_L` (`exists_eq_conj_relativeGlobalWeilInclusion`). -/
def relativeGlobalWeilInclusion : RelativeGlobalWeilGroup E L →ₜ* RelativeGlobalWeilGroup K L where
  toMonoidHom := (exists_relativeGlobalWeilInclusion K E L).choose
  continuous_toFun := by
    refine (continuous_relativeGlobalWeilGroup_iff _).2 ?_
    rw [(exists_relativeGlobalWeilInclusion K E L).choose_spec.1]
    exact (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous

/-- The inclusion `W_{L/E} → W_{L/K}` is the identity on the idele classes of `L`. -/
@[simp]
theorem relativeGlobalWeilInclusion_inl (c : IdeleClassGroup (𝓞 L) L) :
    relativeGlobalWeilInclusion K E L ((relativeGlobalWeilExtension E L).inl c) =
      (relativeGlobalWeilExtension K L).inl c :=
  DFunLike.congr_fun (exists_relativeGlobalWeilInclusion K E L).choose_spec.1 c

/-- The inclusion `W_{L/E} → W_{L/K}` lies over the inclusion `Gal(L/E) → Gal(L/K)`. -/
@[simp]
theorem rightHom_relativeGlobalWeilInclusion (w : RelativeGlobalWeilGroup E L) :
    (relativeGlobalWeilExtension K L).rightHom (relativeGlobalWeilInclusion K E L w) =
      ((relativeGlobalWeilExtension E L).rightHom w).restrictScalars K :=
  DFunLike.congr_fun (exists_relativeGlobalWeilInclusion K E L).choose_spec.2 w

/-- `relativeGlobalWeilInclusion_inl` as an equality of homomorphisms. -/
theorem relativeGlobalWeilInclusion_comp_inl :
    (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).comp
      (relativeGlobalWeilExtension E L).inl = (relativeGlobalWeilExtension K L).inl :=
  MonoidHom.ext (relativeGlobalWeilInclusion_inl K E L)

/-- `rightHom_relativeGlobalWeilInclusion` as an equality of homomorphisms. -/
theorem rightHom_comp_relativeGlobalWeilInclusion :
    (relativeGlobalWeilExtension K L).rightHom.comp (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L) =
      (AlgEquiv.restrictScalarsHom K).comp (relativeGlobalWeilExtension E L).rightHom :=
  MonoidHom.ext (rightHom_relativeGlobalWeilInclusion K E L)

/-- The inclusion `W_{L/E} → W_{L/K}` is injective. -/
theorem relativeGlobalWeilInclusion_injective :
    Function.Injective (relativeGlobalWeilInclusion K E L) :=
  injective_of_comp_inl_eq (MonoidHom.id _) Function.injective_id
    (relativeGlobalWeilInclusion K E L : RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L)
    (AlgEquiv.restrictScalarsHom K) (AlgEquiv.restrictScalarsHom_injective K)
    ((relativeGlobalWeilInclusion_comp_inl K E L).trans (MonoidHom.comp_id _).symm)
    (rightHom_comp_relativeGlobalWeilInclusion K E L)

/-- **The image of `W_{L/E}` in `W_{L/K}`** is the inverse image of `Gal(L/E)`. -/
theorem range_relativeGlobalWeilInclusion :
    (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range =
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range.comap
        (relativeGlobalWeilExtension K L).rightHom :=
  range_eq_comap_range_of_comp_inl_eq (MonoidHom.id _) Function.surjective_id _ _
    ((relativeGlobalWeilInclusion_comp_inl K E L).trans (MonoidHom.comp_id _).symm)
    (rightHom_comp_relativeGlobalWeilInclusion K E L)

/-- The index of `W_{L/E}` in `W_{L/K}` is `[E:K]`. -/
theorem index_range_relativeGlobalWeilInclusion :
    (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range.index =
      Module.finrank K E := by
  rw [range_relativeGlobalWeilInclusion,
    Subgroup.index_comap_of_surjective _ (relativeGlobalWeilExtension K L).rightHom_surjective,
    AlgEquiv.index_range_restrictScalarsHom K E L]

/-- **`W_{L/E}` is an open subgroup of `W_{L/K}`**, with its own topology. -/
theorem isOpenEmbedding_relativeGlobalWeilInclusion :
    Topology.IsOpenEmbedding (relativeGlobalWeilInclusion K E L) := by
  refine .of_continuous_injective_isOpenMap (relativeGlobalWeilInclusion K E L).continuous
    (relativeGlobalWeilInclusion_injective K E L) ?_
  refine (IsTopologicalGroup.isOpenMap_iff_nhds_one
    (f := (relativeGlobalWeilInclusion K E L :
      RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L))).2 ?_
  -- Neighbourhoods of `1` in both groups are those of `C_L`.
  have hE := (isOpenEmbedding_inl_relativeGlobalWeilExtension E L).map_nhds_eq 1
  have hK := (isOpenEmbedding_inl_relativeGlobalWeilExtension K L).map_nhds_eq 1
  rw [map_one] at hE hK
  rw [← hE, ← hK, Filter.map_map]
  exact (Filter.map_congr (.of_forall fun c ↦ (relativeGlobalWeilInclusion_inl K E L c).symm)).le

/-- **The universal property of the inclusion**: a homomorphism to `W_{L/K}` whose values lie over
`Gal(L/E)` factors uniquely through `W_{L/E}`. -/
theorem existsUnique_relativeGlobalWeilInclusion_comp_eq {X : Type*} [MulOneClass X]
    (f : X →* RelativeGlobalWeilGroup K L)
    (hf : ∀ x, (relativeGlobalWeilExtension K L).rightHom (f x) ∈
      (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).range) :
    ∃! g : X →* RelativeGlobalWeilGroup E L,
      (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).comp g = f := by
  refine (f.existsUnique_comp_eq_iff_of_injective _
    (relativeGlobalWeilInclusion_injective K E L)).2 fun x ↦ ?_
  exact MonoidHom.mem_range.1 ((range_relativeGlobalWeilInclusion K E L).ge (hf x))

variable {K E L}

/-- A homomorphism `W_{L/E} → W_{L/K}` that is the identity on `C_L` lies over the inclusion
`Gal(L/E) → Gal(L/K)`, since `Gal(L/K)` acts faithfully on `C_L`. -/
theorem rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq
    {φ : RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L}
    (hinl : φ.comp (relativeGlobalWeilExtension E L).inl = (relativeGlobalWeilExtension K L).inl)
    (w : RelativeGlobalWeilGroup E L) :
    (relativeGlobalWeilExtension K L).rightHom (φ w) =
      AlgEquiv.restrictScalarsHom K ((relativeGlobalWeilExtension E L).rightHom w) := by
  have hinl' := DFunLike.congr_fun hinl
  refine FaithfulSMul.eq_of_smul_eq_smul fun c : IdeleClassGroup (𝓞 L) L ↦ ?_
  refine .trans ?_ (ideleClass_restrictScalars_smul K _ c).symm
  rw [← inducesAction_iff.1 (inducesAction_relativeGlobalWeilExtension K L),
    ← inducesAction_iff.1 (inducesAction_relativeGlobalWeilExtension E L)]
  refine (relativeGlobalWeilExtension K L).inl_injective ?_
  rw [inl_conjAct_comm, ← hinl' c, ← hinl', MonoidHom.comp_apply, MonoidHom.comp_apply,
    inl_conjAct_comm, map_mul, map_mul, map_inv]

/-- `rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq` as an equality of homomorphisms. -/
theorem rightHom_relativeGlobalWeilExtension_comp_of_comp_inl_eq
    {φ : RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L}
    (hinl : φ.comp (relativeGlobalWeilExtension E L).inl = (relativeGlobalWeilExtension K L).inl) :
    (relativeGlobalWeilExtension K L).rightHom.comp φ =
      (AlgEquiv.restrictScalarsHom K).comp (relativeGlobalWeilExtension E L).rightHom :=
  MonoidHom.ext (rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq hinl)

/-- **Uniqueness of the inclusion**: a homomorphism `W_{L/E} → W_{L/K}` that is the identity on
`C_L` is the inclusion followed by the conjugation by an element of `C_L`. -/
theorem exists_eq_conj_relativeGlobalWeilInclusion
    {φ : RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L}
    (hinl : φ.comp (relativeGlobalWeilExtension E L).inl = (relativeGlobalWeilExtension K L).inl) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, φ w =
      (relativeGlobalWeilExtension K L).inl c * relativeGlobalWeilInclusion K E L w *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨α, hα, -⟩ := existsUnique_relativeGlobalWeilInclusion_comp_eq K E L φ fun w ↦
    ⟨_, (rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq hinl w).symm⟩
  replace hα (w) : relativeGlobalWeilInclusion K E L (α w) = φ w := DFunLike.congr_fun hα w
  have hαinl : α.comp (relativeGlobalWeilExtension E L).inl =
      (relativeGlobalWeilExtension E L).inl := MonoidHom.ext fun c ↦
    relativeGlobalWeilInclusion_injective K E L <| (hα _).trans <|
      (DFunLike.congr_fun hinl c).trans (relativeGlobalWeilInclusion_inl K E L c).symm
  have hαright : (relativeGlobalWeilExtension E L).rightHom.comp α =
      (relativeGlobalWeilExtension E L).rightHom := MonoidHom.ext fun w ↦
    AlgEquiv.restrictScalarsHom_injective K <|
      (rightHom_relativeGlobalWeilInclusion K E L _).symm.trans <|
        (congrArg _ (hα w)).trans (rightHom_relativeGlobalWeilExtension_apply_of_comp_inl_eq hinl w)
  let e : (relativeGlobalWeilExtension E L).Equiv (relativeGlobalWeilExtension E L) :=
    Equiv.ofMonoidHom α hαinl hαright
  have : Subsingleton (groupCohomology.H1 (ideleClassRep E L)) :=
    subsingleton_groupCohomology_one_ideleClassRep E L
  have hE := inducesAction_relativeGlobalWeilExtension E L
  let u := InducesAction.equivCocycles (B := IdeleClassGroup (𝓞 L) L) hE
    (GroupExtension.Equiv.refl _) e
  have hu : _root_.groupCohomology.IsMulCoboundary₁ u.val :=
    groupCohomology.isMulCoboundary₁_of_subsingleton_H1 u.property
  obtain ⟨c, hc⟩ := (InducesAction.isMulCoboundary₁_equivCocycles_iff
    (B := IdeleClassGroup (𝓞 L) L) hE (GroupExtension.Equiv.refl _) e).1 hu
  refine ⟨c, fun w ↦ ?_⟩
  -- By definition `e` is `α`, as a function.
  have he : e w = α w := rfl
  have h := hc w
  rw [he, GroupExtension.Equiv.refl_apply, MulAut.conj_apply] at h
  rw [← hα, h, map_mul, map_mul, map_inv, relativeGlobalWeilInclusion_inl]

variable (K L) in
/-- The inclusion for the intermediate field `E = K` is the conjugation by an element of `C_L`. -/
theorem exists_relativeGlobalWeilInclusion_self_eq_conj :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, relativeGlobalWeilInclusion K K L w =
      (relativeGlobalWeilExtension K L).inl c * w *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_eq_conj_relativeGlobalWeilInclusion (K := K) (E := K) (L := L)
    (φ := MonoidHom.id _) rfl
  refine ⟨c⁻¹, fun w ↦ ?_⟩
  have hw := hc w
  rw [MonoidHom.id_apply] at hw
  rw [map_inv, inv_inv]
  conv_rhs => rw [hw]
  group

variable (K E L) in
/-- **The inclusions are compatible in a tower** `K ⊆ E ⊆ F ⊆ L`, up to conjugation by an element of
`C_L`. -/
theorem exists_relativeGlobalWeilInclusion_comp_eq_conj (F : Type) [Field F] [NumberField F]
    [Algebra K F] [Algebra E F] [Algebra F L] [IsScalarTower K F L] [IsScalarTower E F L]
    [IsGalois F L] :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w,
      relativeGlobalWeilInclusion K E L (relativeGlobalWeilInclusion E F L w) =
        (relativeGlobalWeilExtension K L).inl c * relativeGlobalWeilInclusion K F L w *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ :=
  exists_eq_conj_relativeGlobalWeilInclusion
    (φ := (relativeGlobalWeilInclusion K E L :
        RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).comp
      (relativeGlobalWeilInclusion E F L :
        RelativeGlobalWeilGroup F L →* RelativeGlobalWeilGroup E L))
    (MonoidHom.ext fun c ↦ (congrArg _ (relativeGlobalWeilInclusion_inl E F L c)).trans
      (relativeGlobalWeilInclusion_inl K E L c))

variable (K E L) in
/-- **The inclusions commute with the transition maps.** For `K ⊆ E ⊆ L ⊆ M`, the homomorphisms
`W_{M/E} → W_{M/K} → W_{L/K}` and `W_{M/E} → W_{L/E} → W_{L/K}` agree up to conjugation by an
element of `C_L`. -/
theorem exists_relativeGlobalWeilTransition_relativeGlobalWeilInclusion_eq_conj (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra E M] [Algebra L M] [IsScalarTower K E M]
    [IsScalarTower K L M] [IsScalarTower E L M] [IsGalois K M] [IsGalois E M] :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w,
      relativeGlobalWeilTransition K L M (relativeGlobalWeilInclusion K E M w) =
        (relativeGlobalWeilExtension K L).inl c *
          relativeGlobalWeilInclusion K E L (relativeGlobalWeilTransition E L M w) *
            ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  have hcomp := (AlgEquiv.restrictNormalHom_comp_restrictScalarsHom K L M E).symm
  obtain ⟨φ, hφ, -⟩ := existsUnique_relativeGlobalWeilInclusion_comp_eq K E L
    ((relativeGlobalWeilTransition K L M :
        RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L).comp
      (relativeGlobalWeilInclusion K E M :
        RelativeGlobalWeilGroup E M →* RelativeGlobalWeilGroup K M)) fun w ↦
      ⟨_, (DFunLike.congr_fun hcomp _).trans <|
        ((rightHom_relativeGlobalWeilTransition K L M _).trans
          (congrArg _ (rightHom_relativeGlobalWeilInclusion K E M w))).symm⟩
  have hker : (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker ≤
      (AlgEquiv.restrictScalarsHom K : Gal(M/E) →* Gal(M/K)).range := by
    rw [← AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ.restrictScalars E, AlgEquiv.ext fun _ ↦ by simp⟩
  have h := (isTransferHom_relativeGlobalWeilTransition K L M).of_injective
    (AlgEquiv.restrictScalarsHom_injective K) (AlgEquiv.restrictScalarsHom_injective K) hker hcomp
    (S₁ := relativeGlobalWeilExtension E M) (T₁ := relativeGlobalWeilExtension E L)
    (ρ := (relativeGlobalWeilInclusion K E M :
      RelativeGlobalWeilGroup E M →* RelativeGlobalWeilGroup K M))
    (ρ' := (relativeGlobalWeilInclusion K E L :
      RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L))
    (φ₁ := φ)
    (relativeGlobalWeilInclusion_comp_inl K E M)
    (rightHom_comp_relativeGlobalWeilInclusion K E M)
    (relativeGlobalWeilInclusion_comp_inl K E L)
    (rightHom_comp_relativeGlobalWeilInclusion K E L) hφ
  obtain ⟨c, hc⟩ := exists_eq_conj_relativeGlobalWeilTransition h
  refine ⟨c, fun w ↦ ?_⟩
  have hw : relativeGlobalWeilInclusion K E L (φ w) =
      relativeGlobalWeilTransition K L M (relativeGlobalWeilInclusion K E M w) :=
    DFunLike.congr_fun hφ w
  rw [← hw, hc, map_mul, map_mul, map_inv, relativeGlobalWeilInclusion_inl]

/-- **The transition map `W_{M/K} → W_{L/K}` on `W_{M/L}` is the reciprocity map.** For
`K ⊆ L ⊆ M`, the composite `W_{M/L} → W_{M/K} → W_{L/K}` is the map `W_{M/L} → C_L` followed by the
inclusion of `C_L`. -/
@[simp]
theorem relativeGlobalWeilTransition_relativeGlobalWeilInclusion (M : Type) [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    [IsGalois L M] (e : RelativeGlobalWeilGroup L M) :
    relativeGlobalWeilTransition K L M (relativeGlobalWeilInclusion K L M e) =
      (relativeGlobalWeilExtension K L).inl (relativeGlobalWeilToIdeleClass L M e) := by
  have hq : (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range =
      (AlgEquiv.restrictNormalHom L).ker :=
    AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom ..
  exact ((isTransferHom_relativeGlobalWeilTransition K L M).apply_eq_inl_iff_of_comp_inl_eq
    (ideleClassExtension_injective L M) (AlgEquiv.restrictScalarsHom_injective K) hq
    (relativeGlobalWeilInclusion_comp_inl K L M) (rightHom_comp_relativeGlobalWeilInclusion K L M)
    e _).2 (ideleClassExtension_relativeGlobalWeilToIdeleClass e)

/-- **The transfers of `W_{L/E}` and `W_{L/K}` are related by the norm `N_{E/K}`.** If the transfer
of `w ∈ W_{L/E}` to `C_L` is the idele class `c` of `E`, then the transfer of its image in `W_{L/K}`
is the norm `N_{E/K} c`, an idele class of `K`. -/
theorem transfer_relativeGlobalWeilInclusion (w : RelativeGlobalWeilGroup E L)
    {c : IdeleClassGroup (𝓞 E) E}
    (hc : (relativeGlobalWeilExtension E L).transfer (M := IdeleClassGroup (𝓞 L) L) w =
      ideleClassExtension E L c) :
    (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L)
        (relativeGlobalWeilInclusion K E L w) =
      ideleClassExtension K L (ideleClassNormMap K E c) := by
  have := Fintype.ofFinite (Gal(L/K) ⧸ embeddingSubgroup K E L)
  have hbij := (MonoidHom.bijective_mul_iff_bijective_mk (AlgEquiv.restrictScalarsHom_injective K)
    (range_restrictScalarsHom_eq_embeddingSubgroup K E L)
    (f := fun i : Gal(L/K) ⧸ embeddingSubgroup K E L ↦ i.out)).2 (by
      simp only [QuotientGroup.out_eq']
      exact Function.bijective_id)
  refine (InducesAction.transfer_apply_eq_prod_smul (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L) (l := .id _)
    (relativeGlobalWeilInclusion_comp_inl K E L)
    (rightHom_comp_relativeGlobalWeilInclusion K E L) hbij w).trans ?_
  rw [hc]
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ideleClassNormMap_mk, ideleClassExtension_mk, ideleClassExtension_mk,
    ideleExtension_ideleNormMap_of_algebraMap_norm_eq_prod K E L
      (fun i : Gal(L/K) ⧸ embeddingSubgroup K E L ↦ i.out.toRingEquiv)
      (AlgEquiv.algebraMap_norm_eq_prod_of_bijective hbij),
    QuotientGroup.mk_prod]
  exact Fintype.prod_congr _ _ fun i ↦ by
    rw [MonoidHom.id_apply, ideleClass_smul_mk, idele_smul_eq_unitsMap_adeleEquiv]

section Image

/-! ### The image of `W_{L/E}` -/

variable (K E L)

/-- The image of `W_{L/E}` in `W_{L/K}`, for `K ⊆ E ⊆ L`. -/
abbrev relativeGlobalWeilSubgroup : Subgroup (RelativeGlobalWeilGroup K L) :=
  (relativeGlobalWeilInclusion K E L :
    RelativeGlobalWeilGroup E L →* RelativeGlobalWeilGroup K L).range

/-- The image of `W_{L/E}` is open in `W_{L/K}`. -/
theorem isOpen_relativeGlobalWeilSubgroup :
    IsOpen (relativeGlobalWeilSubgroup K E L : Set (RelativeGlobalWeilGroup K L)) :=
  (isOpenEmbedding_relativeGlobalWeilInclusion K E L).isOpen_range

/-- The image of `W_{L/E}` has finite index in `W_{L/K}`, namely `[E : K]`
(`TauCeti.ClassFieldTheory.index_range_relativeGlobalWeilInclusion`). -/
instance finiteIndex_relativeGlobalWeilSubgroup :
    (relativeGlobalWeilSubgroup K E L).FiniteIndex := by
  have := Module.Finite.of_restrictScalars_finite ℚ K E
  exact ⟨index_range_relativeGlobalWeilInclusion K E L ▸ Module.finrank_pos.ne'⟩

variable {E}

/-- The inclusion of `W_{L/E}` in `W_{L/K}` as a topological isomorphism onto its image. -/
def relativeGlobalWeilSubgroupEquiv :
    RelativeGlobalWeilGroup E L ≃ₜ* relativeGlobalWeilSubgroup K E L :=
  (relativeGlobalWeilInclusion K E L).equivRangeOfIsEmbedding
    (isOpenEmbedding_relativeGlobalWeilInclusion K E L).isEmbedding

/-- The isomorphism of `W_{L/E}` with its image is the inclusion in `W_{L/K}`. -/
@[simp]
theorem coe_relativeGlobalWeilSubgroupEquiv (w : RelativeGlobalWeilGroup E L) :
    (relativeGlobalWeilSubgroupEquiv K L w : RelativeGlobalWeilGroup K L) =
      relativeGlobalWeilInclusion K E L w :=
  congrArg Subtype.val ((relativeGlobalWeilInclusion K E L).equivRangeOfIsEmbedding_apply _ w)

variable {K L}

/-- The inverse of `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroupEquiv` is a section of the
inclusion on its image. -/
@[simp]
theorem relativeGlobalWeilInclusion_relativeGlobalWeilSubgroupEquiv_symm
    (x : relativeGlobalWeilSubgroup K E L) :
    relativeGlobalWeilInclusion K E L ((relativeGlobalWeilSubgroupEquiv K L).symm x) = x := by
  rw [← coe_relativeGlobalWeilSubgroupEquiv, ContinuousMulEquiv.apply_symm_apply]

/-- The inverse of `TauCeti.ClassFieldTheory.relativeGlobalWeilSubgroupEquiv` takes the image of `w`
to `w`. -/
@[simp]
theorem relativeGlobalWeilSubgroupEquiv_symm_mk (w : RelativeGlobalWeilGroup E L)
    (hw : relativeGlobalWeilInclusion K E L w ∈ relativeGlobalWeilSubgroup K E L) :
    (relativeGlobalWeilSubgroupEquiv K L).symm ⟨relativeGlobalWeilInclusion K E L w, hw⟩ = w :=
  relativeGlobalWeilInclusion_injective K E L (by simp)

end Image

end TauCeti.ClassFieldTheory
