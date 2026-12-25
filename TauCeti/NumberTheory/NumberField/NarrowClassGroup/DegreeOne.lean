/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne

/-!
# Narrow ideal classes in degree one

Over a number field of degree one, the absolute norm of each nonzero integral ideal is
a totally positive generator. Thus the narrow class group is trivial. For `ℚ` this gives
the subsingleton instance used in `TauCeti.NumberTheory.NumberField.NarrowClassGroup.RelNorm`.
-/

public section

namespace NumberField.NarrowClassGroup

/-- A number field of degree one has trivial narrow class group. -/
theorem subsingleton_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 1) : Subsingleton (NarrowClassGroup K) := by
  refine subsingleton_of_forall_eq 1 fun c ↦ ?_
  obtain ⟨I, rfl⟩ := mk0_surjective c
  have h := Ideal.absNorm_pos_of_nonZeroDivisors I
  refine mk0_eq_one_of_isTotallyPositive (Nat.cast_ne_zero.mpr h.ne') ?_
    (RingOfIntegers.ideal_span_absNorm_eq_self_of_finrank_eq_one hK _).symm
  simpa only [map_natCast, Int.cast_natCast] using
    isTotallyPositive_intCast (K := K) (Int.natCast_pos.mpr h)

/-- The narrow class group of the rationals is trivial. -/
instance instSubsingletonRat : Subsingleton (NarrowClassGroup ℚ) :=
  subsingleton_of_finrank_eq_one (Module.finrank_self ℚ)

end NumberField.NarrowClassGroup
