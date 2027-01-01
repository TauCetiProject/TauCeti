/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Transfer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Relative
import TauCeti.GroupTheory.GroupExtension.Abelianization
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SubgroupCohomology

/-!
# The abelianization of the relative Weil group

Let `L/K` be a finite Galois extension of number fields, and let

`1 → C_L → W_{L/K} → Gal(L/K) → 1`

be the relative Weil extension. This file proves that the transfer `W_{L/K} → C_L` induces an
isomorphism from the abelianization of `W_{L/K}` to the group of Galois-invariant idele classes of
`L`. On `C_L` the isomorphism is the norm `c ↦ ∏ σ, σ • c`. The commutator subgroup of `W_{L/K}` is
the kernel of the transfer, and the transfer of `w` is a norm from `C_L` exactly when the image of
`w` in `Gal(L/K)` is a product of commutators. Together with the values of the transfer, this is
the reciprocity law of `L/K`, read in the Weil group.

The input from class field theory is Tate's: on each subgroup `S` of `Gal(L/K)`, `H¹(S, C_L)`
vanishes and `H²(S, C_L)` has `#S` elements, and the fundamental class has order `[L : K]`.

These are statements about abstract groups. The topology of `W_{L/K}` is not used, and the
identification of the invariant idele classes of `L` with the idele class group of `K` is not made
here. Both are in `TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity`.

## Main definitions

* `TauCeti.ClassFieldTheory.relativeGlobalWeilAbelianizationEquiv K L`: the isomorphism from the
  abelianization of `W_{L/K}` to the Galois-invariant idele classes of `L`.

## Main results

* `TauCeti.ClassFieldTheory.coe_relativeGlobalWeilAbelianizationEquiv_of`,
  `TauCeti.ClassFieldTheory.coe_relativeGlobalWeilAbelianizationEquiv_of_inl`: the isomorphism is
  the transfer, and on `C_L` it is the norm.
* `TauCeti.ClassFieldTheory.ker_transfer_relativeGlobalWeilExtension`: the kernel of the transfer
  is the commutator subgroup.
* `TauCeti.ClassFieldTheory.range_transfer_relativeGlobalWeilExtension`: the values of the transfer
  are the Galois-invariant idele classes.
* `TauCeti.ClassFieldTheory.ker_transfer_restrict_relativeGlobalWeilExtension`,
  `TauCeti.ClassFieldTheory.range_transfer_restrict_relativeGlobalWeilExtension`: the same for the
  inverse image in `W_{L/K}` of a subgroup of `Gal(L/K)`.
* `TauCeti.ClassFieldTheory.exists_transfer_relativeGlobalWeilExtension_eq_prod_smul_iff`: the
  transfer of `w` is a norm exactly when the image of `w` in `Gal(L/K)` is a product of commutators.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open CategoryTheory Limits NumberField TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [IsGalois K L] in
/-- `H¹(S, C_L) = 0` on every subgroup `S` of `Gal(L/K)`, in the form in which Tate's hypotheses are
stated for group extensions. -/
private theorem isZero_groupCohomology_one_res (S : Subgroup Gal(L/K)) :
    IsZero (groupCohomology (Rep.res S.subtype
      (Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup (𝓞 L) L))) 1) := by
  have := subsingleton_groupCohomology_one_res_ideleClassRep S
  exact ModuleCat.isZero_of_subsingleton _

/-- The order of `Gal(L/K)` divides that of the class of the relative Weil extension. -/
private theorem natCard_dvd_addOrderOf_cohomologyClass
    (σ : (relativeGlobalWeilExtension K L).Section) (hσ : σ 1 = 1) :
    Nat.card Gal(L/K) ∣ addOrderOf
      (factorSet (M := IdeleClassGroup (𝓞 L) L) σ hσ
        (inducesAction_relativeGlobalWeilExtension K L)).cohomologyClass := by
  rw [cohomologyClass_factorSet_relativeGlobalWeilExtension, addOrderOf_ideleClassFundamentalClass,
    IsGalois.card_aut_eq_finrank]

private theorem bijective_abelianizationTransfer :
    Function.Bijective (GroupExtension.InducesAction.abelianizationTransfer
      (M := IdeleClassGroup (𝓞 L) L) (inducesAction_relativeGlobalWeilExtension K L)) :=
  GroupExtension.InducesAction.bijective_abelianizationTransfer
    (M := IdeleClassGroup (𝓞 L) L) (inducesAction_relativeGlobalWeilExtension K L)
    (normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom) (normalizeSection_one _)
    (fun _ _ S _ ↦ isZero_groupCohomology_one_res K L S)
    (fun _ _ S _ ↦ natCard_groupCohomology_two_res_ideleClassRep S)
    (natCard_dvd_addOrderOf_cohomologyClass K L _ _)

private theorem inducesAction_restrict_relativeGlobalWeilExtension (S : Subgroup Gal(L/K)) :
    GroupExtension.InducesAction (M := IdeleClassGroup (𝓞 L) L)
      ((relativeGlobalWeilExtension K L).restrict S) :=
  GroupExtension.InducesAction.restrict (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L) S

private theorem bijective_abelianizationTransfer_restrict (S : Subgroup Gal(L/K)) :
    Function.Bijective (GroupExtension.InducesAction.abelianizationTransfer
      (M := IdeleClassGroup (𝓞 L) L)
      (inducesAction_restrict_relativeGlobalWeilExtension K L S)) :=
  GroupExtension.InducesAction.bijective_abelianizationTransfer_restrict
    (M := IdeleClassGroup (𝓞 L) L) (inducesAction_relativeGlobalWeilExtension K L)
    (normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom) (normalizeSection_one _)
    (fun _ _ T _ ↦ isZero_groupCohomology_one_res K L T)
    (fun _ _ T _ ↦ natCard_groupCohomology_two_res_ideleClassRep T)
    (natCard_dvd_addOrderOf_cohomologyClass K L _ _) S

/-- **The abelianization of the relative Weil group** `W_{L/K}` is the group of Galois-invariant
idele classes of `L`. The isomorphism is induced by the transfer `W_{L/K} → C_L`. -/
def relativeGlobalWeilAbelianizationEquiv :
    Group.Abelianization (RelativeGlobalWeilGroup K L) ≃*
      FixedPoints.subgroup Gal(L/K) (IdeleClassGroup (𝓞 L) L) :=
  MulEquiv.ofBijective _ (bijective_abelianizationTransfer K L)

variable {K L}

/-- The isomorphism from the abelianization of the relative Weil group is the transfer. -/
@[simp]
theorem coe_relativeGlobalWeilAbelianizationEquiv_of (w : RelativeGlobalWeilGroup K L) :
    (relativeGlobalWeilAbelianizationEquiv K L (Group.Abelianization.of w) :
      IdeleClassGroup (𝓞 L) L) =
        (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w :=
  (congrArg Subtype.val (MulEquiv.ofBijective_apply _ _ _)).trans <|
    GroupExtension.InducesAction.coe_abelianizationTransfer_of (M := IdeleClassGroup (𝓞 L) L)
      (inducesAction_relativeGlobalWeilExtension K L) w

/-- On the idele class group of `L`, the isomorphism from the abelianization of the relative Weil
group is the norm. -/
theorem coe_relativeGlobalWeilAbelianizationEquiv_of_inl (c : IdeleClassGroup (𝓞 L) L) :
    (relativeGlobalWeilAbelianizationEquiv K L
      (Group.Abelianization.of ((relativeGlobalWeilExtension K L).inl c)) :
        IdeleClassGroup (𝓞 L) L) = ∏ σ : Gal(L/K), σ • c := by
  rw [coe_relativeGlobalWeilAbelianizationEquiv_of]
  exact GroupExtension.InducesAction.transfer_inl (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L) c

variable (K L)

/-- The kernel of the transfer `W_{L/K} → C_L` is the commutator subgroup of `W_{L/K}`. -/
theorem ker_transfer_relativeGlobalWeilExtension :
    ((relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L)).ker =
      commutator (RelativeGlobalWeilGroup K L) :=
  GroupExtension.InducesAction.ker_transfer_eq_commutator (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L)
    (bijective_abelianizationTransfer K L).injective

/-- The values of the transfer `W_{L/K} → C_L` are the Galois-invariant idele classes of `L`. -/
theorem range_transfer_relativeGlobalWeilExtension :
    ((relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L)).range =
      FixedPoints.subgroup Gal(L/K) (IdeleClassGroup (𝓞 L) L) :=
  GroupExtension.InducesAction.range_transfer_eq_fixedPoints (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L)
    (bijective_abelianizationTransfer K L).surjective

variable {K L}

/-- Let `S` be a subgroup of `Gal(L/K)`. The kernel of the transfer to `C_L` on the inverse image of
`S` in `W_{L/K}` is the commutator subgroup of this inverse image. -/
theorem ker_transfer_restrict_relativeGlobalWeilExtension (S : Subgroup Gal(L/K)) :
    (((relativeGlobalWeilExtension K L).restrict S).transfer (M := IdeleClassGroup (𝓞 L) L)).ker =
      commutator (S.comap (relativeGlobalWeilExtension K L).rightHom) :=
  GroupExtension.InducesAction.ker_transfer_eq_commutator (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_restrict_relativeGlobalWeilExtension K L S)
    (bijective_abelianizationTransfer_restrict K L S).injective

/-- Let `S` be a subgroup of `Gal(L/K)`. The values of the transfer to `C_L` on the inverse image of
`S` in `W_{L/K}` are the idele classes of `L` that `S` fixes. -/
theorem range_transfer_restrict_relativeGlobalWeilExtension (S : Subgroup Gal(L/K)) :
    (((relativeGlobalWeilExtension K L).restrict S).transfer
      (M := IdeleClassGroup (𝓞 L) L)).range =
        FixedPoints.subgroup S (IdeleClassGroup (𝓞 L) L) :=
  GroupExtension.InducesAction.range_transfer_eq_fixedPoints (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_restrict_relativeGlobalWeilExtension K L S)
    (bijective_abelianizationTransfer_restrict K L S).surjective

/-- The transfer of `w ∈ W_{L/K}` is a norm from the idele class group of `L` exactly when the image
of `w` in `Gal(L/K)` lies in the commutator subgroup. -/
theorem exists_transfer_relativeGlobalWeilExtension_eq_prod_smul_iff
    (w : RelativeGlobalWeilGroup K L) :
    (∃ c : IdeleClassGroup (𝓞 L) L,
      (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w =
        ∏ σ : Gal(L/K), σ • c) ↔
      (relativeGlobalWeilExtension K L).rightHom w ∈ commutator Gal(L/K) :=
  GroupExtension.InducesAction.exists_transfer_eq_prod_smul_iff (M := IdeleClassGroup (𝓞 L) L)
    (inducesAction_relativeGlobalWeilExtension K L)
    (bijective_abelianizationTransfer K L).injective w

end TauCeti.ClassFieldTheory
