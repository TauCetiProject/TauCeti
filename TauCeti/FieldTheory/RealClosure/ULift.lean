/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.Algebra.Ring.Semireal

/-!
# The universe lift of a real closed field

Real closedness is a property of the field structure alone, so it transports along a ring
isomorphism between fields in possibly different universes (`IsRealClosed.of_ringEquiv`). The
three defining conditions are transported separately: semireality pulls back along the inverse
isomorphism, and squares and roots of polynomials of odd degree are carried across. In
particular the universe lift `ULift R` of a real closed field `R` is real closed
(`IsRealClosed.ulift`).

Together with the order on `ULift R` through `ULift.down`, this lets two ordered real closed
fields of different universes be compared inside a common universe.
-/

public section

universe u v

open Polynomial

/-- Real closedness transports along a ring isomorphism between fields in possibly different
universes. -/
theorem IsRealClosed.of_ringEquiv {R : Type u} {S : Type v} [Field R] [Field S]
    [IsRealClosed R] (e : R ≃+* S) : IsRealClosed S where
  __ := IsSemireal.of_ringHom e.symm
  isSquare_or_isSquare_neg x := by
    refine (IsRealClosed.isSquare_or_isSquare_neg (e.symm x)).imp ?_ ?_ <;>
      · rintro ⟨r, hr⟩
        exact ⟨e r, by simpa using congrArg e hr⟩
  exists_isRoot_of_odd_natDegree {f} hf := by
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f.map e.symm.toRingHom)
      (by rwa [natDegree_map_eq_of_injective e.symm.injective])
    refine ⟨e r, IsRoot.def.mpr (e.symm.injective ?_)⟩
    rw [IsRoot.def, eval_map] at hr
    have h := (eval₂_at_apply (p := f) e.symm.toRingHom (e r)).symm
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at hr h
    rw [h, hr, map_zero]

/-- **The universe lift of a real closed field is real closed.** -/
instance IsRealClosed.ulift {R : Type u} [Field R] [IsRealClosed R] :
    IsRealClosed (ULift.{v} R) :=
  .of_ringEquiv ULift.ringEquiv.symm
