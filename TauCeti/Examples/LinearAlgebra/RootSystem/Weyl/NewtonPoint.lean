/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint

/-!
# Newton points in Iwahori–Weyl groups: `GL₂` and a norm-one torus

For split `GL₂`, with the identity endomorphism, the reflection exchanging the two coordinates of
`ℤ²` has Newton point `0`, the translation by the dominant cocharacter `(1, 0)` has dominant Newton
point `(1, 0)`, and the element `x ↦ (x₂ + 1, x₁)`, whose square is the translation by `(1, 1)`, has
dominant Newton point `(1/2, 1/2)`.

For the norm-one torus of an unramified quadratic extension the Iwahori–Weyl group is the
cocharacter lattice `ℤ`, on which Frobenius acts by `-1`. The translation by `1` has Newton point
`0`, but its Kottwitz class is the nonzero element of `ℤ/2`. So the Kottwitz class is not determined
by the Newton point.
-/

public section

open Function RootPairing Representation TauCeti TauCeti.GeneralLinear TensorProduct

namespace TauCeti.Examples.NewtonPoint

section GL2

open HodgeInvariants

/-- The reflection of the cocharacter lattice of `GL₂` in its root `e₁ - e₂`. -/
noncomputable abbrev glTwoReflection : (diagonalRootDatum.{0} 2).extendedAffineWeylGroup :=
  ⟨((diagonalRootDatum.{0} 2).coreflection ⟨(.up 0, .up 1), by simp⟩).toAffineEquiv,
    toAffineEquiv_mem_extendedAffineWeylGroup _ (Subgroup.subset_closure (Set.mem_range_self _))⟩

/-- The translation of the cocharacter lattice of `GL₂` by `(1, 0)`. -/
noncomputable abbrev glTwoTranslation : (diagonalRootDatum.{0} 2).extendedAffineWeylGroup :=
  ⟨AffineEquiv.constVAdd ℤ _ glTwoCocharacter, by simp⟩

/-- The reflection exchanges the two coordinates. -/
example (x : ULift.{0} (Fin 2) → ℤ) :
    glTwoReflection.val x = fun i ↦ ![x (.up 1), x (.up 0)] i.down := by
  ext ⟨i⟩
  fin_cases i <;> simp

/-- The dominant Newton point of the reflection of `GL₂` is `0`. -/
example : (diagonalRootBase.{0} 1).dominantNewtonPoint (.id _) glTwoReflection = 0 := by
  have h : (diagonalRootDatum.{0} 2).extendedAffineWeylGroup.subtype.IsNormTranslation (.id _)
      glTwoReflection 2 0 := by
    refine ⟨two_ne_zero, IsFixedPt.isPeriodicPt (MonoidHom.id_apply _ _) 2,
      AffineEquiv.ext fun x ↦ ?_⟩
    simp only [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, MonoidHom.id_apply, mul_one,
      map_mul, Subgroup.subtype_apply, AffineEquiv.coe_mul, comp_apply,
      LinearEquiv.coe_toAffineEquiv, coreflection_same, AffineEquiv.constVAdd_zero,
      AffineEquiv.refl_apply]
  rw [Base.dominantNewtonPoint_eq_tmul _ h, dominantRepresentative_zero, tmul_zero]

/-- The dominant Newton point of the translation by `(1, 0)` is `(1, 0)`. -/
example : (diagonalRootBase.{0} 1).dominantNewtonPoint (.id _) glTwoTranslation =
    1 ⊗ₜ glTwoCocharacter := by
  rw [Base.dominantNewtonPoint_of_eq_constVAdd _ (MonoidHom.id_apply _ _) rfl,
    dominantRepresentative_eq_self_iff.mpr glTwoCocharacter_mem_dominantChamber]

/-- The dominant Newton point of `x ↦ (x₂ + 1, x₁)` is `(1/2, 1/2)`. -/
example : (diagonalRootBase.{0} 1).dominantNewtonPoint (.id _)
    (glTwoTranslation * glTwoReflection) = (1 / 2 : ℚ) ⊗ₜ 1 := by
  have h : (diagonalRootDatum.{0} 2).extendedAffineWeylGroup.subtype.IsNormTranslation (.id _)
      (glTwoTranslation * glTwoReflection) 2 1 := by
    refine ⟨two_ne_zero, IsFixedPt.isPeriodicPt (MonoidHom.id_apply _ _) 2,
      AffineEquiv.ext fun x ↦ ?_⟩
    simp only [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero, MonoidHom.id_apply, mul_one,
      map_mul, Subgroup.subtype_apply, AffineEquiv.coe_mul, comp_apply]
    ext ⟨i⟩
    fin_cases i <;> simp [glTwoCocharacter]
  have hdom : (1 : ULift.{0} (Fin 2) → ℤ) ∈
      dominantChamber (diagonalRootDatum.{0} 2).flip (diagonalRootBase.{0} 1).flip := by
    refine (mem_dominantChamber _ _ _).mpr fun p _ ↦ ?_
    simp only [coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot]
    rw [← root', diagonalRootDatum_root'_apply]
    simp
  rw [Base.dominantNewtonPoint_eq_tmul _ h, dominantRepresentative_eq_self_iff.mpr hdom,
    Nat.cast_ofNat, one_div]

end GL2

section NormOneTorus

open HodgeInvariants

variable {ι : Type*} [IsEmpty ι] (P : RootPairing ι ℤ ℤ ℤ) [P.flip.IsReduced]

/-- For the norm-one torus of an unramified quadratic extension, the translation by `1` has dominant
Newton point `0`, but its Kottwitz class is not zero. -/
example (b : P.Base) (w : P.extendedAffineWeylGroup)
    (hw : w.val = AffineEquiv.constVAdd ℤ ℤ 1) :
    b.dominantNewtonPoint
        (P.conjExtendedAffineWeylGroup (normOneTorusAction P (-1)) : _ →* _) w = 0 ∧
      P.extendedAffineWeylGroupToCoinvariants (normOneTorusAction P) w ≠ 1 := by
  obtain ⟨_, _, hne⟩ := exists_coinvariants_normOneTorusAction_equiv P
  refine ⟨?_, by simpa [hw, ← ofAdd_zero] using hne⟩
  have hneg : (normOneTorusAction P (-1)).coweightEquiv.symm (1 : ℤ) = -1 := by
    rw [← Equiv.autFlip_smul_coweight, ← dualGaloisAction_apply, ← dualGaloisRepresentation_apply,
      dualGaloisRepresentation_normOneTorusAction_neg_one, LinearMap.neg_apply, one_apply_eq_self]
  have hσ : P.conjExtendedAffineWeylGroup (normOneTorusAction P (-1)) w = w⁻¹ := by
    refine Subtype.ext ?_
    rw [coe_conjExtendedAffineWeylGroup_of_eq_constVAdd _ hw, hneg, Subgroup.coe_inv, hw]
    ext
    simp [AffineEquiv.inv_def]
  have h : P.extendedAffineWeylGroup.subtype.IsNormTranslation
      (P.conjExtendedAffineWeylGroup (normOneTorusAction P (-1)) : _ →* _) w 2 0 :=
    ⟨two_ne_zero, by simp [IsPeriodicPt, IsFixedPt, hσ], by ext; simp [hσ]⟩
  rw [b.dominantNewtonPoint_eq_tmul h, dominantRepresentative_zero, tmul_zero]

end NormOneTorus

end TauCeti.Examples.NewtonPoint
