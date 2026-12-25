/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# The icosahedral presentation of `PSL₂(𝔽₅)`

The isomorphism `TauCeti.TriangleGroup.equivPSLTwoFive` realises `PSL₂(𝔽₅)` as the triangle
group of signature `(2, 3, 5)`. In this presentation the order-five generator acts by the
translation `z ↦ z + 1`. Specifying this generator lets one compute restriction of cocycles
to the upper unipotent subgroup by evaluating at a single letter.

The map is shown to be bijective by simplicity of the triangle group, which is identified with the
simple group `A₅` by `TauCeti.TriangleGroup.equivIcosahedral`, and a cardinality count.

## Main results

* `TauCeti.TriangleGroup.equivPSLTwoFive`: the isomorphism `Δ(2, 3, 5) ≃* PSL₂(𝔽₅)`.
* `TauCeti.TriangleGroup.equivPSLTwoFive_x`, `equivPSLTwoFive_y` and `equivPSLTwoFive_z`: its
  values on the three generators.
-/

public section

open Matrix Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.TriangleGroup

private def icosahedralPSLHom : TriangleGroup 2 3 5 →* PSL(2, ZMod 5) :=
  let X : SL(2, ZMod 5) := .mk !![0, -1; 1, 0] (by simp)
  let Y : SL(2, ZMod 5) := .mk !![1, 1; -1, 0] (by simp)
  lift (X : PSL(2, ZMod 5)) (Y : PSL(2, ZMod 5)) (upperRightHom 1)
    (by
      have hx : X ^ 2 = -1 := SpecialLinearGroup.sq_eq_neg_one_of_trace_eq_zero (by simp [X])
      rw [← QuotientGroup.mk_pow, hx, mk_neg, QuotientGroup.mk_one])
    (by
      have hy : Y ^ 3 = -1 :=
        SpecialLinearGroup.pow_three_eq_neg_one_of_trace_eq_one (by simp [Y])
      rw [← QuotientGroup.mk_pow, hy, mk_neg, QuotientGroup.mk_one])
    (AddChar.pow_char_eq_one (R := ZMod 5) 5 upperRightHom 1)
    (by
      rw [upperRightHom_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      rw [← QuotientGroup.mk_one]
      congr 1
      apply Subtype.ext
      simp [X, Y, one_fin_two])

private theorem icosahedralPSLHom_bijective : Function.Bijective icosahedralPSLHom := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup (TriangleGroup 2 3 5) := equivIcosahedral.isSimpleGroup
  rw [Nat.bijective_iff_injective_and_card, ← MonoidHom.ker_eq_bot_iff]
  constructor
  · refine (Subgroup.Normal.eq_bot_or_eq_top icosahedralPSLHom.ker).resolve_right fun h ↦ ?_
    have hz : icosahedralPSLHom (z 2 3 5) = 1 := MonoidHom.mem_ker.1 (by rw [h]; trivial)
    rw [icosahedralPSLHom, lift_z] at hz
    have h1 : (1 : ZMod 5) = 0 :=
      upperRightHom_injective (hz.trans upperRightHom.map_zero_eq_one.symm)
    exact (by decide : (1 : ZMod 5) ≠ 0) h1
  · rw [natCard_two_three_five]
    have := two_mul_card_fin_two_zmod_prime (p := 5) (by decide) (by decide)
    omega

/-- The icosahedral triangle group is `PSL₂(𝔽₅)`, with third generator the unit translation. -/
noncomputable def equivPSLTwoFive : TriangleGroup 2 3 5 ≃* PSL(2, ZMod 5) :=
  MulEquiv.ofBijective icosahedralPSLHom icosahedralPSLHom_bijective

/-- The order-two generator acts by negative inversion. -/
@[simp]
theorem equivPSLTwoFive_x : equivPSLTwoFive (x 2 3 5) =
    ((SpecialLinearGroup.mk !![0, -1; 1, 0] (by simp) : SL(2, ZMod 5)) : PSL(2, ZMod 5)) := by
  simp [equivPSLTwoFive, icosahedralPSLHom]

/-- The order-three generator acts by `z ↦ -1 - 1/z`. -/
@[simp]
theorem equivPSLTwoFive_y : equivPSLTwoFive (y 2 3 5) =
    ((SpecialLinearGroup.mk !![1, 1; -1, 0] (by simp) : SL(2, ZMod 5)) : PSL(2, ZMod 5)) := by
  simp [equivPSLTwoFive, icosahedralPSLHom]

/-- The order-five generator acts by `z ↦ z + 1`. -/
@[simp]
theorem equivPSLTwoFive_z : equivPSLTwoFive (z 2 3 5) = upperRightHom 1 := by
  simp [equivPSLTwoFive, icosahedralPSLHom]

end TauCeti.TriangleGroup
