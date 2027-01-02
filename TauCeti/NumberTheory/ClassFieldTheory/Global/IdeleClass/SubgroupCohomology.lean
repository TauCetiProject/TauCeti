/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction

/-!
# The cohomology of the idele classes on subgroups of a Galois group

Let `L/K` be an extension of number fields, with automorphism group `G`, and let `S` be a subgroup
of `G`. By Artin's theorem `S` is the Galois group of `L` over the fixed field `Lˢ`, so the
cohomology of `S` with values in the idele class group `C_L` is the cohomology of the idele classes
of `L/Lˢ`. This file reads off the two fundamental results on every subgroup of `G`:
`H¹(S, C_L) = 0`, and `H²(S, C_L)` has `#S` elements. These are the hypotheses on the coefficient
module in Tate's theorem on cup products with a fundamental class.

## Main results

* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_res_ideleClassRep`: `H¹(S, C_L) = 0`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_ideleClassGroup_of_injective`:
  `H¹(Γ, C_L) = 0` for every group `Γ` that acts through an injective homomorphism to `Aut(L/K)`.
* `TauCeti.ClassFieldTheory.natCard_groupCohomology_two_res_ideleClassRep`: `H²(S, C_L)` has `#S`
  elements.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIV.
* J. S. Milne, *Class Field Theory*, Chapter VII, Section 5.
-/

public section

noncomputable section

open IntermediateField NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- An element of a subgroup `S` of the automorphism group acts on the idele classes of `L` in the
same way over `K` and over the fixed field of `S`. -/
private theorem res_ideleClassRep_ρ_apply [FiniteDimensional K L] (S : Subgroup Gal(L/K)) (σ : S)
    (c : IdeleClassGroup (𝓞 L) L) :
    ((Rep.res S.subtype (ideleClassRep K L)).ρ σ (Additive.ofMul c) :
        Additive (IdeleClassGroup (𝓞 L) L)) =
      (ideleClassRep (fixedField S) L).ρ (subgroupEquivAlgEquiv S σ) (Additive.ofMul c) := by
  -- Both actions are induced by the same automorphism of the ring `L`.
  have he : (σ : Gal(L/K)).toRingEquiv = (subgroupEquivAlgEquiv S σ).toRingEquiv :=
    RingEquiv.ext <| congrFun (coe_subgroupEquivAlgEquiv_apply S σ).symm
  have h : (σ : Gal(L/K)) • c = subgroupEquivAlgEquiv S σ • c := by
    rw [ideleClass_smul_eq_ideleClassEquiv, ideleClass_smul_eq_ideleClassEquiv, he]
  rw [Rep.coe_res_obj_ρ', Subgroup.subtype_apply]
  exact (Rep.ofMulDistribMulAction_ρ_apply_apply (σ : Gal(L/K)) (Additive.ofMul c)).trans <|
    (congrArg Additive.ofMul h).trans
      (Rep.ofMulDistribMulAction_ρ_apply_apply (subgroupEquivAlgEquiv S σ) (Additive.ofMul c)).symm

/-- For a subgroup `S` of the automorphism group of an extension `L/K` of number fields, the
cohomology of `S` with values in the idele class group of `L` is the cohomology of the idele
classes of `L` over the fixed field of `S`. -/
private def ideleClassSubgroupCohomologyIso (S : Subgroup Gal(L/K)) (n : ℕ) :
    groupCohomology (Rep.res S.subtype (ideleClassRep K L)) n ≅
      groupCohomology (ideleClassRep (fixedField S) L) n :=
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  groupCohomology.mapIso (subgroupEquivAlgEquiv S) (LinearEquiv.refl ℤ _)
    -- The two representations have the same carrier `Additive C_L`, on which the linear equivalence
    -- is the identity.
    (fun σ ↦ LinearMap.ext fun c ↦ res_ideleClassRep_ρ_apply S σ (Additive.toMul c)) n

/-- **`H¹` of the idele classes vanishes on every subgroup of the Galois group.** -/
theorem subsingleton_groupCohomology_one_res_ideleClassRep (S : Subgroup Gal(L/K)) :
    Subsingleton (groupCohomology (Rep.res S.subtype (ideleClassRep K L)) 1) := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have := subsingleton_groupCohomology_one_ideleClassRep (fixedField S) L
  exact (ideleClassSubgroupCohomologyIso S 1).toLinearEquiv.injective.subsingleton

/-- **`H¹` of the idele classes for a group embedded in the automorphism group.** `H¹(Γ, C_L) = 0`
for every group `Γ` that acts on the idele classes of a number field `L` through an injective
homomorphism `q : Γ → Aut(L/K)`. -/
theorem subsingleton_groupCohomology_one_ideleClassGroup_of_injective {Γ : Type} [Group Γ]
    [MulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)] {q : Γ →* Gal(L/K)}
    (hq : Function.Injective q) (hact : ∀ (γ : Γ) (c : IdeleClassGroup (𝓞 L) L), γ • c = q γ • c) :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L)) 1) := by
  have := subsingleton_groupCohomology_one_res_ideleClassRep q.range
  -- `q` is `q.rangeRestrict` followed by the inclusion of its range, by definition.
  let φ : Rep.res q.rangeRestrict (Rep.res q.range.subtype (ideleClassRep K L)) ⟶
      Rep.ofMulDistribMulAction Γ (IdeleClassGroup (𝓞 L) L) :=
    Rep.resOfMulDistribMulActionHom (M := IdeleClassGroup (𝓞 L) L) q hact
  have hφ : Function.Bijective φ.hom := by
    rw [show ⇑φ.hom = id from funext
      (Rep.resOfMulDistribMulActionHom_hom_apply (M := IdeleClassGroup (𝓞 L) L) q hact)]
    exact Function.bijective_id
  exact (groupCohomology.map_bijective
    ⟨MonoidHom.rangeRestrict_injective_iff.2 hq, q.rangeRestrict_surjective⟩ hφ
      1).surjective.subsingleton

/-- **`H²` of the idele classes on a subgroup `S` of the Galois group has `#S` elements.** -/
theorem natCard_groupCohomology_two_res_ideleClassRep (S : Subgroup Gal(L/K)) :
    Nat.card (groupCohomology (Rep.res S.subtype (ideleClassRep K L)) 2) = Nat.card S := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [Nat.card_congr (ideleClassSubgroupCohomologyIso S 2).toLinearEquiv.toEquiv,
    natCard_groupCohomology_two_ideleClassRep, finrank_fixedField_eq_card]

end TauCeti.ClassFieldTheory
