/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Transfer.Hom
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Relative
import TauCeti.Algebra.Algebra.Tower
import TauCeti.GroupTheory.GroupExtension.Cohomology.Hom
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Abelianization
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
import TauCeti.Topology.Algebra.Group.Strict

/-!
# The transition maps between relative Weil groups

Let `K ⊆ L ⊆ M` be number fields with `L/K` and `M/K` Galois. This file constructs a continuous
homomorphism `W_{M/K} → W_{L/K}` of relative Weil groups. It lies over the restriction
`Gal(M/K) → Gal(L/K)`, and on `C_M` it is the norm `C_M → C_L`. On the inverse image of `Gal(M/L)`
in `W_{M/K}` it is the transfer to `C_M`, whose values lie in `C_L`. This last property determines
the homomorphism up to conjugation by an element of `C_L`. In a tower `K ⊆ L ⊆ M ⊆ N` the transition
maps are compatible up to such a conjugation.

The transition map is surjective, by the reciprocity law of `M/L`, and proper. So it is an open
quotient map with compact kernel. For an embedding `L → M` of Galois extensions of `K` there is the
same map, with `M` regarded as an extension of `L` through the embedding.

The homomorphism exists because the fundamental class of `L/K` inflates to `[M:L]` times the
fundamental class of `M/K`. It is unique up to conjugation because `H¹(Gal(L/K), C_L) = 0`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilTransition K L M`: the transition map
  `W_{M/K} → W_{L/K}`.
* `AlgHom.relativeGlobalWeilTransition`: the transition map along an embedding `L → M`.

## Main results

In the namespace `TauCeti.ClassFieldTheory`:

* `rightHom_relativeGlobalWeilTransition`: it lies over the restriction `Gal(M/K) → Gal(L/K)`.
* `relativeGlobalWeilTransition_inl`: on `C_M` it is the norm.
* `isTransferHom_relativeGlobalWeilTransition`: over `Gal(M/L)` it is the transfer.
* `isKerConj_relativeGlobalWeilTransition_of_isTransferHom`: it is unique up to conjugation
  by `C_L`.
* `isKerConj_relativeGlobalWeilTransition_self`,
  `isKerConj_relativeGlobalWeilTransition_comp`: for `L = M` it is a conjugation by `C_L`, and
  in a tower the transition maps are compatible up to such a conjugation.
* `ker_relativeGlobalWeilTransition`: its kernel is the commutator subgroup of the inverse image of
  `Gal(M/L)`.
* `relativeGlobalWeilTransition_surjective`, `isProperMap_relativeGlobalWeilTransition`,
  `isOpenQuotientMap_relativeGlobalWeilTransition`: it is surjective, proper, and an open quotient
  map.

For the transition map along an embedding `j : L → M`:

* `AlgHom.rightHom_relativeGlobalWeilTransition`, `AlgHom.relativeGlobalWeilTransition_inl`: it lies
  over the restriction along `j`, and on `C_M` it is the norm.
* `AlgHom.isKerConj_relativeGlobalWeilTransition_comp`: compatibility for composite embeddings,
  up to conjugation by `C_L`.
* `AlgEquiv.relativeGlobalWeilTransition_inl_ideleClassEquiv`: for an isomorphism `e : L ≃ M` it is
  the inverse of `C_L ≃ C_M` on idele classes.
* `TauCeti.ClassFieldTheory.isKerConj_relativeGlobalWeilTransition_conj`: the transition map along
  an automorphism of `L` is inverse to the conjugation by a lift of the automorphism, up to
  conjugation by `C_L`.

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

variable (K L M : Type) [Field K] [Field L] [Field M] [NumberField K] [NumberField L]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L]
  [IsGalois K M]

private theorem exists_isTransferHom_relativeGlobalWeilExtension :
    ∃ φ : RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L,
      IsTransferHom (M := IdeleClassGroup (𝓞 M) M) (A := IdeleClassGroup (𝓞 L) L)
      (relativeGlobalWeilExtension K M) (relativeGlobalWeilExtension K L)
        (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M) φ := by
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  let σ := normalizeSection (relativeGlobalWeilExtension K M).surjInvRightHom
  let τ := normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom
  refine exists_isTransferHom (inducesAction_relativeGlobalWeilExtension K M)
    (inducesAction_relativeGlobalWeilExtension K L) (AlgEquiv.restrictNormalHom_surjective M)
    (ideleClassExtension_injective L M)
    (fun g a ↦ (smul_ideleClassExtension_eq_ideleClassExtension_smul g a).symm) (fun c hc ↦ ?_)
    (ideleClassInflHom_def K L M ▸ funext (ideleClassInfl_apply K L M 2) ▸
      ideleClassInfl_two_injective K L M)
    σ (normalizeSection_one _) τ (normalizeSection_one _) ?_
  · refine (mem_range_ideleClassExtension_iff L M).2 fun g ↦ ?_
    rw [← ideleClass_restrictScalars_smul K]
    refine hc _ ?_
    rw [← AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    exact ⟨g, rfl⟩
  · rw [cohomologyClass_factorSet_relativeGlobalWeilExtension,
      cohomologyClass_factorSet_relativeGlobalWeilExtension,
      ← ideleClassInflHom_def,
      ← (AlgEquiv.restrictNormalHom L).finrank_eq_natCard_ker_of_restrictNormalHom (L := L) (M := M)
        (MulEquiv.refl Gal(M/K)) (MonoidHom.id _) Function.injective_id fun _ ↦ rfl]
    exact (ideleClassInfl_apply K L M 2 _).symm.trans
      (ideleClassInfl_ideleClassFundamentalClass K L M)

private theorem map_inl_of_isTransferHom
    {φ : RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L}
    (hφ : IsTransferHom (M := IdeleClassGroup (𝓞 M) M) (A := IdeleClassGroup (𝓞 L) L)
      (relativeGlobalWeilExtension K M) (relativeGlobalWeilExtension K L)
      (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M) φ) (c : IdeleClassGroup (𝓞 M) M) :
    φ ((relativeGlobalWeilExtension K M).inl c) =
      (relativeGlobalWeilExtension K L).inl (ideleClassNormMap L M c) := by
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have := Fintype.ofFinite (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker
  obtain ⟨a, ha, -⟩ := hφ.exists_eq_inl (((relativeGlobalWeilExtension K M).restrict _).inl c)
  rw [restrict_inl] at ha
  rw [ha]
  refine congrArg _ (ideleClassExtension_injective L M ?_)
  -- Both sides are the product of the conjugates of `c` under `Gal(M/L)`, which is the kernel of
  -- the restriction `Gal(M/K) → Gal(L/K)`.
  let e := (AlgEquiv.restrictNormalHom L).kerEquivOfRestrictNormalHom (L := L) (M := M)
    (MulEquiv.refl Gal(M/K)) (MonoidHom.id _) Function.injective_id fun _ ↦ rfl
  have he (σ) : (e σ).restrictScalars K = σ :=
    MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom _ _ _ _ _ σ
  rw [hφ.map_eq_prod_smul (inducesAction_relativeGlobalWeilExtension K M) ha,
    Fintype.prod_equiv e.toEquiv _ (fun σ ↦ σ • c) fun σ ↦ by
      rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← ideleClass_restrictScalars_smul K (e σ),
        he],
    ideleClassExtension_ideleClassNormMap]

/-- **The transition map `W_{M/K} → W_{L/K}`** between the relative Weil groups of a tower
`K ⊆ L ⊆ M` of number fields with `L/K` and `M/K` Galois. It is a choice of a continuous
homomorphism that satisfies `isTransferHom_relativeGlobalWeilTransition`; such a homomorphism is
unique up to conjugation by an element of `C_L`. -/
def relativeGlobalWeilTransition :
    RelativeGlobalWeilGroup K M →ₜ* RelativeGlobalWeilGroup K L where
  toMonoidHom := (exists_isTransferHom_relativeGlobalWeilExtension K L M).choose
  continuous_toFun := by
    refine (continuous_relativeGlobalWeilGroup_iff _).2 ?_
    refine ((isOpenEmbedding_inl_relativeGlobalWeilExtension K L).continuous.comp
      (continuous_ideleClassNormMap L M)).congr fun c ↦ ?_
    exact (map_inl_of_isTransferHom K L M
      (exists_isTransferHom_relativeGlobalWeilExtension K L M).choose_spec c).symm

/-- **The transition map is the transfer over `Gal(M/L)`**: it lies over the restriction
`Gal(M/K) → Gal(L/K)`, and on the inverse image of `Gal(M/L)` in `W_{M/K}` it is the transfer to
`C_M`, whose values are idele classes extended from `L`. -/
theorem isTransferHom_relativeGlobalWeilTransition :
    IsTransferHom (M := IdeleClassGroup (𝓞 M) M) (A := IdeleClassGroup (𝓞 L) L)
      (relativeGlobalWeilExtension K M) (relativeGlobalWeilExtension K L)
      (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M)
      (relativeGlobalWeilTransition K L M : RelativeGlobalWeilGroup K M →* _) :=
  (exists_isTransferHom_relativeGlobalWeilExtension K L M).choose_spec

/-- The transition map lies over the restriction `Gal(M/K) → Gal(L/K)`. -/
@[simp]
theorem rightHom_relativeGlobalWeilTransition (w : RelativeGlobalWeilGroup K M) :
    (relativeGlobalWeilExtension K L).rightHom (relativeGlobalWeilTransition K L M w) =
      AlgEquiv.restrictNormalHom L ((relativeGlobalWeilExtension K M).rightHom w) :=
  (isTransferHom_relativeGlobalWeilTransition K L M).rightHom_apply w

/-- **On idele classes the transition map is the norm** `C_M → C_L`. -/
@[simp]
theorem relativeGlobalWeilTransition_inl (c : IdeleClassGroup (𝓞 M) M) :
    relativeGlobalWeilTransition K L M ((relativeGlobalWeilExtension K M).inl c) =
      (relativeGlobalWeilExtension K L).inl (ideleClassNormMap L M c) :=
  map_inl_of_isTransferHom K L M (isTransferHom_relativeGlobalWeilTransition K L M) c

variable {K L M} in
/-- **Uniqueness of the transition map**: a homomorphism `W_{M/K} → W_{L/K}` over the restriction
`Gal(M/K) → Gal(L/K)` that is the transfer over `Gal(M/L)` is the transition map followed by the
conjugation by an element of `C_L`. -/
theorem isKerConj_relativeGlobalWeilTransition_of_isTransferHom
    {φ : RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L}
    (hφ : IsTransferHom (M := IdeleClassGroup (𝓞 M) M) (A := IdeleClassGroup (𝓞 L) L)
      (relativeGlobalWeilExtension K M) (relativeGlobalWeilExtension K L)
      (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M) φ) :
    (relativeGlobalWeilExtension K L).IsKerConj φ (relativeGlobalWeilTransition K L M) := by
  refine (isTransferHom_relativeGlobalWeilTransition K L M).isKerConj hφ
    (ideleClassExtension_injective L M) (AlgEquiv.restrictNormalHom_surjective M)
    (inducesAction_relativeGlobalWeilExtension K L) fun u hu ↦ ?_
  have : Subsingleton (groupCohomology.H1 (ideleClassRep K L)) :=
    subsingleton_groupCohomology_one_ideleClassRep K L
  exact groupCohomology.isMulCoboundary₁_of_subsingleton_H1 hu

/-- The transition map of `K ⊆ L ⊆ L` is the conjugation by an element of `C_L`. -/
theorem isKerConj_relativeGlobalWeilTransition_self :
    (relativeGlobalWeilExtension K L).IsKerConj (relativeGlobalWeilTransition K L L) id := by
  have h := IsTransferHom.id (M := IdeleClassGroup (𝓞 L) L) (relativeGlobalWeilExtension K L)
  simp only [← AlgEquiv.restrictNormalHom_id K L, ← ideleClassExtension_self] at h
  exact (isKerConj_relativeGlobalWeilTransition_of_isTransferHom h).symm

/-- **The transition maps are compatible in a tower** `K ⊆ L ⊆ M ⊆ N`, up to conjugation by an
element of `C_L`. -/
theorem isKerConj_relativeGlobalWeilTransition_comp (N : Type) [Field N] [NumberField N]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsScalarTower L M N] [IsGalois K N] :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ relativeGlobalWeilTransition K L M (relativeGlobalWeilTransition K M N w))
      (relativeGlobalWeilTransition K L N) := by
  have h := (isTransferHom_relativeGlobalWeilTransition K L M).comp
    (isTransferHom_relativeGlobalWeilTransition K M N) (AlgEquiv.restrictNormalHom_surjective N)
  simp only [← IsScalarTower.AlgEquiv.restrictNormalHom_comp, ideleClassExtension_comp] at h
  exact isKerConj_relativeGlobalWeilTransition_of_isTransferHom h

/-! ### Surjectivity and properness -/

/-- **The transition map `W_{M/K} → W_{L/K}` is surjective**, although the norm `C_M → C_L` need
not be: every idele class of `L` is a value of the transfer on the inverse image of `Gal(M/L)`. -/
theorem relativeGlobalWeilTransition_surjective :
    Function.Surjective (relativeGlobalWeilTransition K L M) := by
  refine (isTransferHom_relativeGlobalWeilTransition K L M).surjective
    (ideleClassExtension_injective L M) (AlgEquiv.restrictNormalHom_surjective M) ?_
  rintro _ ⟨c, rfl⟩
  rw [range_transfer_restrict_relativeGlobalWeilExtension]
  intro g
  have hg : (g : Gal(M/K)).restrictNormal L = 1 := MonoidHom.mem_ker.1 g.property
  rw [Subgroup.smul_def, smul_ideleClassExtension_eq_ideleClassExtension_smul, hg, one_smul]

/-- **The transition map `W_{M/K} → W_{L/K}` is a proper map.** In particular its kernel is
compact. -/
theorem isProperMap_relativeGlobalWeilTransition :
    IsProperMap (relativeGlobalWeilTransition K L M) := by
  have hM := isOpenEmbedding_inl_relativeGlobalWeilExtension K M
  have hL := isOpenEmbedding_inl_relativeGlobalWeilExtension K L
  have : (relativeGlobalWeilExtension K M).inl.range.FiniteIndex := by
    rw [(relativeGlobalWeilExtension K M).range_inl_eq_ker_rightHom]
    infer_instance
  -- `C_L` is a closed subgroup, because it is open.
  have hc : IsClosed (Set.range (relativeGlobalWeilExtension K L).inl) := by
    rw [← MonoidHom.coe_range]
    exact Subgroup.isClosed_of_isOpen _ hL.isOpen_range
  refine MonoidHom.isProperMap_of_comp_of_finiteIndex
    (f := (relativeGlobalWeilTransition K L M).toMonoidHom) hM.continuous
    (relativeGlobalWeilTransition K L M).continuous_toFun ?_
  convert (Topology.IsClosedEmbedding.mk hL.isEmbedding hc).isProperMap.comp
    (isProperMap_ideleClassNormMap L M) using 1
  exact funext fun c ↦ relativeGlobalWeilTransition_inl K L M c

/-- The transition map `W_{M/K} → W_{L/K}` is an open quotient map. -/
theorem isOpenQuotientMap_relativeGlobalWeilTransition :
    IsOpenQuotientMap (relativeGlobalWeilTransition K L M) :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    (isProperMap_relativeGlobalWeilTransition K L M).isClosedMap.isQuotientMap
      (relativeGlobalWeilTransition K L M).continuous
      (relativeGlobalWeilTransition_surjective K L M)

/-- **The kernel of the transition map** `W_{M/K} → W_{L/K}` is the commutator subgroup of the
inverse image of `Gal(M/L)` in `W_{M/K}`. -/
theorem ker_relativeGlobalWeilTransition :
    (relativeGlobalWeilTransition K L M :
        RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L).ker =
      ⁅(AlgEquiv.restrictNormalHom L).ker.comap (relativeGlobalWeilExtension K M).rightHom,
        (AlgEquiv.restrictNormalHom L).ker.comap (relativeGlobalWeilExtension K M).rightHom⁆ := by
  rw [(isTransferHom_relativeGlobalWeilTransition K L M).ker_eq (ideleClassExtension_injective L M),
    ker_transfer_restrict_relativeGlobalWeilExtension, Subgroup.map_subtype_commutator]

/-! ### Transition maps along embeddings -/

variable {K L M}

/-- **The transition map along an embedding** `j : L → M` of Galois extensions of `K`: the map
`W_{M/K} → W_{L/K}` for `M` with the `L`-algebra structure defined by `j`. -/
def _root_.AlgHom.relativeGlobalWeilTransition {L M : Type} [Field L] [Field M] [NumberField L]
    [NumberField M] [Algebra K L] [Algebra K M] [IsGalois K L] [IsGalois K M] (j : L →ₐ[K] M) :
    RelativeGlobalWeilGroup K M →ₜ* RelativeGlobalWeilGroup K L :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  ClassFieldTheory.relativeGlobalWeilTransition K L M

/-- For the algebra map of a scalar tower, the transition map along it is
`TauCeti.ClassFieldTheory.relativeGlobalWeilTransition`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilTransition_toAlgHom :
    (IsScalarTower.toAlgHom K L M).relativeGlobalWeilTransition =
      relativeGlobalWeilTransition K L M := by
  have h : (IsScalarTower.toAlgHom K L M).toRingHom.toAlgebra = ‹Algebra L M› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  unfold AlgHom.relativeGlobalWeilTransition
  congr!

section AlgHom

variable {L M : Type} [Field L] [Field M] [NumberField L] [NumberField M] [Algebra K L]
  [Algebra K M] [IsGalois K L] [IsGalois K M] (j : L →ₐ[K] M)

/-- The transition map along `j` lies over the restriction `Gal(M/K) → Gal(L/K)` along `j`. -/
@[simp]
theorem _root_.AlgHom.rightHom_relativeGlobalWeilTransition (w : RelativeGlobalWeilGroup K M) :
    (relativeGlobalWeilExtension K L).rightHom (j.relativeGlobalWeilTransition w) =
      j.restrictNormalHom ((relativeGlobalWeilExtension K M).rightHom w) :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  have hj : IsScalarTower.toAlgHom K L M = j := AlgHom.ext fun _ ↦ rfl
  by rw [← hj, AlgHom.relativeGlobalWeilTransition_toAlgHom,
    ClassFieldTheory.rightHom_relativeGlobalWeilTransition,
    AlgHom.restrictNormalHom_toAlgHom]

/-- **On idele classes the transition map along `j` is the norm** `C_M → C_L`, for `M` with the
`L`-algebra structure defined by `j`. -/
@[simp]
theorem _root_.AlgHom.relativeGlobalWeilTransition_inl (c : IdeleClassGroup (𝓞 M) M) :
    letI := j.toRingHom.toAlgebra
    j.relativeGlobalWeilTransition ((relativeGlobalWeilExtension K M).inl c) =
      (relativeGlobalWeilExtension K L).inl (ideleClassNormMap L M c) :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  have hj : (IsScalarTower.toAlgHom K L M).relativeGlobalWeilTransition =
      j.relativeGlobalWeilTransition :=
    congrArg _ (AlgHom.ext fun _ ↦ rfl)
  by rw [← hj, AlgHom.relativeGlobalWeilTransition_toAlgHom,
    ClassFieldTheory.relativeGlobalWeilTransition_inl]

/-- On idele classes the transition map along an isomorphism `e : L ≃ M` is the inverse of the
isomorphism `C_L ≃ C_M` induced by `e`. -/
theorem _root_.AlgEquiv.relativeGlobalWeilTransition_inl_ideleClassEquiv (e : L ≃ₐ[K] M)
    (c : IdeleClassGroup (𝓞 L) L) :
    (e : L →ₐ[K] M).relativeGlobalWeilTransition
        ((relativeGlobalWeilExtension K M).inl (ideleClassEquiv e.toRingEquiv c)) =
      (relativeGlobalWeilExtension K L).inl c := by
  let := (e : L →ₐ[K] M).toRingHom.toAlgebra
  have h : Module.finrank L M = 1 :=
    ((AlgEquiv.ofBijective (Algebra.ofId L M) e.bijective).toLinearEquiv.finrank_eq).symm.trans
      (Module.finrank_self L)
  rw [ideleClassEquiv_eq_ideleClassExtension fun _ ↦ rfl]
  exact ((e : L →ₐ[K] M).relativeGlobalWeilTransition_inl _).trans
    (by rw [ideleClassNormMap_ideleClassExtension, h, pow_one])

/-- The transition map along `j` sends `C_M` to `C_L`, and preserves the norm of idele classes. -/
theorem _root_.AlgHom.exists_relativeGlobalWeilTransition_inl_eq (c : IdeleClassGroup (𝓞 M) M) :
    ∃ d : IdeleClassGroup (𝓞 L) L, ideleClassNorm d = ideleClassNorm c ∧
      j.relativeGlobalWeilTransition ((relativeGlobalWeilExtension K M).inl c) =
        (relativeGlobalWeilExtension K L).inl d :=
  letI := j.toRingHom.toAlgebra
  ⟨ideleClassNormMap L M c, ideleClassNorm_ideleClassNormMap c,
    j.relativeGlobalWeilTransition_inl c⟩

/-- The transition map along `j` preserves conjugacy by idele classes. -/
theorem _root_.GroupExtension.IsKerConj.relativeGlobalWeilTransition {X : Type*}
    {f g : X → RelativeGlobalWeilGroup K M} (h : (relativeGlobalWeilExtension K M).IsKerConj f g)
    (j : L →ₐ[K] M) :
    (relativeGlobalWeilExtension K L).IsKerConj (fun x ↦ j.relativeGlobalWeilTransition (f x))
      fun x ↦ j.relativeGlobalWeilTransition (g x) :=
  h.map (j.relativeGlobalWeilTransition : _ →* RelativeGlobalWeilGroup K L) fun c ↦
    let ⟨d, _, hd⟩ := j.exists_relativeGlobalWeilTransition_inl_eq c
    ⟨d, hd.symm⟩

/-- The kernel of the transition map along `j` is the commutator subgroup of the inverse image in
`W_{M/K}` of the automorphisms of `M` that fix `j(L)`. -/
theorem _root_.AlgHom.ker_relativeGlobalWeilTransition :
    (j.relativeGlobalWeilTransition :
        RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L).ker =
      ⁅j.restrictNormalHom.ker.comap (relativeGlobalWeilExtension K M).rightHom,
        j.restrictNormalHom.ker.comap (relativeGlobalWeilExtension K M).rightHom⁆ :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  have hj : IsScalarTower.toAlgHom K L M = j := AlgHom.ext fun _ ↦ rfl
  by rw [← hj, AlgHom.relativeGlobalWeilTransition_toAlgHom,
    ClassFieldTheory.ker_relativeGlobalWeilTransition, AlgHom.restrictNormalHom_toAlgHom]

/-- The transition map along an embedding is an open quotient map; in particular it is
surjective. -/
theorem _root_.AlgHom.isOpenQuotientMap_relativeGlobalWeilTransition :
    IsOpenQuotientMap j.relativeGlobalWeilTransition :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  ClassFieldTheory.isOpenQuotientMap_relativeGlobalWeilTransition K L M

/-- The transition map along an embedding is a proper map; in particular its kernel is compact. -/
theorem _root_.AlgHom.isProperMap_relativeGlobalWeilTransition :
    IsProperMap j.relativeGlobalWeilTransition :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  ClassFieldTheory.isProperMap_relativeGlobalWeilTransition K L M

variable (K L) in
/-- The transition map along the identity is the conjugation by an element of `C_L`. -/
theorem _root_.AlgHom.isKerConj_relativeGlobalWeilTransition_id :
    (relativeGlobalWeilExtension K L).IsKerConj
      (AlgHom.id K L).relativeGlobalWeilTransition id := by
  rw [← IsScalarTower.toAlgHom_self, AlgHom.relativeGlobalWeilTransition_toAlgHom]
  exact isKerConj_relativeGlobalWeilTransition_self K L

/-- **The transition maps along embeddings `L → M → N` are compatible**, up to conjugation by an
element of `C_L`. -/
theorem _root_.AlgHom.isKerConj_relativeGlobalWeilTransition_comp {N : Type} [Field N]
    [NumberField N] [Algebra K N] [IsGalois K N] (k : M →ₐ[K] N) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ j.relativeGlobalWeilTransition (k.relativeGlobalWeilTransition w))
      (k.comp j).relativeGlobalWeilTransition :=
  letI := j.toRingHom.toAlgebra
  letI := k.toRingHom.toAlgebra
  letI := (k.comp j).toRingHom.toAlgebra
  haveI : IsScalarTower K L M := .of_algHom j
  haveI : IsScalarTower K M N := .of_algHom k
  haveI : IsScalarTower K L N := .of_algHom (k.comp j)
  haveI : IsScalarTower L M N := .of_algebraMap_eq fun _ ↦ rfl
  ClassFieldTheory.isKerConj_relativeGlobalWeilTransition_comp K L M N

/-- **The transition map along an automorphism is an inner automorphism.** Let `e` be an element of
`W_{L/K}` with image `s` in `Gal(L/K)`. The transition map `W_{L/K} → W_{L/K}` along `s : L → L`
sends `e * w * e⁻¹` to `w`, up to conjugation by an element of `C_L` that does not depend on
`w`. -/
theorem isKerConj_relativeGlobalWeilTransition_conj {e : RelativeGlobalWeilGroup K L} {s : Gal(L/K)}
    (he : (relativeGlobalWeilExtension K L).rightHom e = s) :
    (relativeGlobalWeilExtension K L).IsKerConj
      (fun w ↦ (s : L →ₐ[K] L).relativeGlobalWeilTransition (e * w * e⁻¹)) id := by
  let φ : RelativeGlobalWeilGroup K L →* RelativeGlobalWeilGroup K L :=
    ((s : L →ₐ[K] L).relativeGlobalWeilTransition : _ →* RelativeGlobalWeilGroup K L).comp
      (MulAut.conj e).toMonoidHom
  -- `φ` is the conjugation by `e` followed by the transition map.
  have hφ (w) : φ w = (s : L →ₐ[K] L).relativeGlobalWeilTransition (e * w * e⁻¹) := rfl
  have hinl (c) : φ ((relativeGlobalWeilExtension K L).inl c) =
      (relativeGlobalWeilExtension K L).inl c := by
    rw [hφ, ← (inducesAction_relativeGlobalWeilExtension K L).inl_smul, he,
      ideleClass_smul_eq_ideleClassEquiv]
    exact s.relativeGlobalWeilTransition_inl_ideleClassEquiv c
  have hright : (relativeGlobalWeilExtension K L).rightHom.comp φ =
      (MonoidHom.id _).comp (relativeGlobalWeilExtension K L).rightHom := by
    ext1 w
    rw [MonoidHom.comp_apply, hφ, AlgHom.rightHom_relativeGlobalWeilTransition,
      AlgHom.restrictNormalHom_eq_iff]
    simp [he]
  have : Subsingleton (groupCohomology.H1 (ideleClassRep K L)) :=
    subsingleton_groupCohomology_one_ideleClassRep K L
  exact GroupExtension.InducesAction.isKerConj_of_comp_inl_eq (N := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L) (.id _) (fun _ _ ↦ rfl)
    (fun _ hu ↦ groupCohomology.isMulCoboundary₁_of_subsingleton_H1 hu) (.id _) φ
    (MonoidHom.ext fun c ↦ (hinl c).symm) rfl hright

end AlgHom

end TauCeti.ClassFieldTheory
