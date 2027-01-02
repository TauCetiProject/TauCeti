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
* `exists_relativeGlobalWeilTransition_self_eq_conj`,
  `exists_relativeGlobalWeilTransition_comp_eq_conj`: for `L = M` it is a conjugation by `C_L`, and
  in a tower the transition maps are compatible up to such a conjugation.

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
        he]]
  induction c using QuotientGroup.induction_on with | H a => ?_
  rw [ideleClassExtension_ideleClassNormMap]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [ideleClass_smul_mk, idele_smul_def]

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

/-- The transition map of `K ⊆ L ⊆ L` is the conjugation by an element of `C_L`. -/
theorem exists_relativeGlobalWeilTransition_self_eq_conj :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w, relativeGlobalWeilTransition K L L w =
      (relativeGlobalWeilExtension K L).inl c * w *
        ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  have h := IsTransferHom.id (M := IdeleClassGroup (𝓞 L) L) (relativeGlobalWeilExtension K L)
  simp only [← AlgEquiv.restrictNormalHom_id K L, ← ideleClassExtension_self] at h
  obtain ⟨c, hc⟩ := exists_eq_conj_relativeGlobalWeilTransition h
  refine ⟨c⁻¹, fun w ↦ ?_⟩
  have hw := hc w
  rw [MonoidHom.id_apply] at hw
  rw [map_inv, inv_inv]
  conv_rhs => rw [hw]
  group

/-- **The transition maps are compatible in a tower** `K ⊆ L ⊆ M ⊆ N`, up to conjugation by an
element of `C_L`. -/
theorem exists_relativeGlobalWeilTransition_comp_eq_conj (N : Type) [Field N] [NumberField N]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsScalarTower L M N] [IsGalois K N] :
    ∃ c : IdeleClassGroup (𝓞 L) L, ∀ w,
      relativeGlobalWeilTransition K L M (relativeGlobalWeilTransition K M N w) =
        (relativeGlobalWeilExtension K L).inl c * relativeGlobalWeilTransition K L N w *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  have h := (isTransferHom_relativeGlobalWeilTransition K L M).comp
    (isTransferHom_relativeGlobalWeilTransition K M N) (AlgEquiv.restrictNormalHom_surjective N)
  simp only [← IsScalarTower.AlgEquiv.restrictNormalHom_comp, ideleClassExtension_comp] at h
  exact exists_eq_conj_relativeGlobalWeilTransition h

end TauCeti.ClassFieldTheory
