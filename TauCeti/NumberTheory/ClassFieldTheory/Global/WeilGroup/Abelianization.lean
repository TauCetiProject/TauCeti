/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Transfer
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
`w` in `Gal(L/K)` is a product of commutators. This is the reciprocity law of `L/K`, read in the
Weil group.

The input from class field theory is Tate's: on each subgroup `S` of `Gal(L/K)`, `H¹(S, C_L)`
vanishes and `H²(S, C_L)` has `#S` elements, and the fundamental class has order `[L : K]`.

These are statements about abstract groups. The topology of `W_{L/K}` is not used, and the
identification of the invariant idele classes of `L` with the idele class group of `K` is not made
here.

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
* `TauCeti.ClassFieldTheory.exists_transfer_relativeGlobalWeilExtension_eq_prod_smul_iff`: the
  reciprocity law in terms of the transfer.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapters XIV and XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem bijective_abelianizationTransfer :
    Function.Bijective (GroupExtension.InducesAction.abelianizationTransfer
      (M := IdeleClassGroup (𝓞 L) L) (inducesAction_relativeGlobalWeilExtension K L)) := by
  refine GroupExtension.InducesAction.bijective_abelianizationTransfer
    (M := IdeleClassGroup (𝓞 L) L) (inducesAction_relativeGlobalWeilExtension K L)
    (normalizeSection (relativeGlobalWeilExtension K L).surjInvRightHom) (normalizeSection_one _)
    (fun _ _ S _ ↦ ?_) (fun _ _ S _ ↦ natCard_groupCohomology_two_res_ideleClassRep S) ?_
  · have := subsingleton_groupCohomology_one_res_ideleClassRep S
    exact ModuleCat.isZero_of_subsingleton _
  · rw [cohomologyClass_factorSet_relativeGlobalWeilExtension,
      addOrderOf_ideleClassFundamentalClass, IsGalois.card_aut_eq_finrank]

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
      FixedPoints.subgroup Gal(L/K) (IdeleClassGroup (𝓞 L) L) := by
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨w, rfl⟩ σ
    exact GroupExtension.InducesAction.smul_transfer (M := IdeleClassGroup (𝓞 L) L)
      (inducesAction_relativeGlobalWeilExtension K L) σ w
  · obtain ⟨x, hx⟩ := (relativeGlobalWeilAbelianizationEquiv K L).surjective ⟨c, hc⟩
    obtain ⟨w, rfl⟩ : ∃ w, Group.Abelianization.of w = x := QuotientGroup.mk_surjective x
    exact ⟨w, by rw [← coe_relativeGlobalWeilAbelianizationEquiv_of, hx]⟩

variable {K L}

/-- **The reciprocity law in the relative Weil group.** The transfer of `w ∈ W_{L/K}` is a norm
from the idele class group of `L` exactly when the image of `w` in `Gal(L/K)` lies in the commutator
subgroup. -/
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
