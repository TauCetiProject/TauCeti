/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Transfer.Hom
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Relative
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Inflation

/-!
# The transition maps between relative Weil groups

Let `K ⊆ L ⊆ M` be number fields with `L/K` and `M/K` Galois. This file constructs a continuous
homomorphism `W_{M/K} → W_{L/K}` of relative Weil groups. It lies over the restriction
`Gal(M/K) → Gal(L/K)`, and on `C_M` it is the norm `C_M → C_L`. On the inverse image of `Gal(M/L)`
in `W_{M/K}` it is the transfer to `C_M`, whose values lie in `C_L`. This last property determines
the homomorphism up to conjugation by an element of `C_L`. In a tower `K ⊆ L ⊆ M ⊆ N` the transition
maps are compatible up to such a conjugation.

The homomorphism exists because the fundamental class of `L/K` inflates to `[M:L]` times the
fundamental class of `M/K`. It is unique up to conjugation because `H¹(Gal(L/K), C_L) = 0`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilTransition K L M`: the transition map
  `W_{M/K} → W_{L/K}`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `rightHom_relativeGlobalWeilTransition`: it lies over the restriction `Gal(M/K) → Gal(L/K)`.
* `relativeGlobalWeilTransition_inl`: on `C_M` it is the norm.
* `isTransferHom_relativeGlobalWeilTransition`: over `Gal(M/L)` it is the transfer.
* `exists_eq_conj_relativeGlobalWeilTransition`: it is unique up to conjugation by `C_L`.
* `exists_relativeGlobalWeilTransition_comp_eq_conj`: compatibility in a tower.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIV, Sections 2-6, and Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open GroupExtension NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L M : Type) [Field K] [Field L] [Field M] [NumberField M] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] [IsGalois K L]

/-- The group `Gal(M/L)`, as the kernel of the restriction `Gal(M/K) → Gal(L/K)`. -/
private def galEquivKerRestrictNormalHom :
    Gal(M/L) ≃* (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)).ker :=
  (algEquivEquivEmbeddingSubgroup K L M).trans <| MulEquiv.subgroupCongr <|
    (range_restrictScalarsHom_eq_embeddingSubgroup K L M).symm.trans
      (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M)

private theorem galEquivKerRestrictNormalHom_smul (σ : Gal(M/L)) (c : IdeleClassGroup (𝓞 M) M) :
    (galEquivKerRestrictNormalHom K L M σ : Gal(M/K)) • c = σ • c := by
  rw [galEquivKerRestrictNormalHom, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_algEquivEquivEmbeddingSubgroup_apply, ideleClass_smul_eq_ideleClassEquiv,
    ideleClass_smul_eq_ideleClassEquiv]
  -- Restriction of scalars from `L` to `K` does not change the underlying ring automorphism.
  rfl

variable [NumberField K] [NumberField L] [IsGalois K M]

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
    (funext (ideleClassInfl_apply K L M 2) ▸ ideleClassInfl_two_injective K L M)
    σ (normalizeSection_one _) τ (normalizeSection_one _) ?_
  · refine (mem_range_ideleClassExtension_iff L M).2 fun g ↦ ?_
    rw [← galEquivKerRestrictNormalHom_smul K]
    exact hc _ (Subtype.property _)
  · rw [cohomologyClass_factorSet_relativeGlobalWeilExtension,
      cohomologyClass_factorSet_relativeGlobalWeilExtension,
      ← Nat.card_congr (galEquivKerRestrictNormalHom K L M).toEquiv, IsGalois.card_aut_eq_finrank]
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
  have h := (hφ.apply_eq_inl_iff (ideleClassExtension_injective L M)
    (((relativeGlobalWeilExtension K M).restrict _).inl c) (ideleClassNormMap L M c)).2 ?_
  · rwa [restrict_inl] at h
  -- Both sides are the product of the conjugates of `c` under `Gal(M/L)`.
  rw [((inducesAction_relativeGlobalWeilExtension K M).restrict _).transfer_inl,
    ← Fintype.prod_equiv (galEquivKerRestrictNormalHom K L M).toEquiv (fun σ ↦ σ • c) _
      fun σ ↦ (galEquivKerRestrictNormalHom_smul K L M σ c).symm]
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ideleClassExtension_ideleClassNormMap]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [ideleClass_smul_mk]
  exact congrArg _ (Units.ext (coe_idele_smul σ a).symm)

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
theorem exists_eq_conj_relativeGlobalWeilTransition
    {φ : RelativeGlobalWeilGroup K M →* RelativeGlobalWeilGroup K L}
    (hφ : IsTransferHom (M := IdeleClassGroup (𝓞 M) M) (A := IdeleClassGroup (𝓞 L) L)
      (relativeGlobalWeilExtension K M) (relativeGlobalWeilExtension K L)
      (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M) φ) :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, φ w =
      (relativeGlobalWeilExtension K L).inl c * relativeGlobalWeilTransition K L M w *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  refine (isTransferHom_relativeGlobalWeilTransition K L M).exists_eq_conj hφ
    (ideleClassExtension_injective L M) (AlgEquiv.restrictNormalHom_surjective M)
    (inducesAction_relativeGlobalWeilExtension K L) fun u hu ↦ ?_
  have : Subsingleton (groupCohomology.H1 (ideleClassRep K L)) :=
    subsingleton_groupCohomology_one_ideleClassRep K L
  exact groupCohomology.isMulCoboundary₁_of_mem_coboundaries₁ _ <|
    (groupCohomology.H1π_eq_zero_iff (groupCohomology.cocyclesOfIsMulCocycle₁ hu)).1
      (Subsingleton.elim _ _)

/-- **The transition maps are compatible in a tower** `K ⊆ L ⊆ M ⊆ N`, up to conjugation by an
element of `C_L`. -/
theorem exists_relativeGlobalWeilTransition_comp_eq_conj (N : Type) [Field N] [NumberField N]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsScalarTower L M N] [IsGalois K N] :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w,
      relativeGlobalWeilTransition K L M (relativeGlobalWeilTransition K M N w) =
        (relativeGlobalWeilExtension K L).inl c * relativeGlobalWeilTransition K L N w *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  have h := (isTransferHom_relativeGlobalWeilTransition K M N).comp
    (isTransferHom_relativeGlobalWeilTransition K L M) (AlgEquiv.restrictNormalHom_surjective N)
  simp only [← IsScalarTower.AlgEquiv.restrictNormalHom_comp, ideleClassExtension_comp] at h
  exact exists_eq_conj_relativeGlobalWeilTransition h

end TauCeti.ClassFieldTheory
