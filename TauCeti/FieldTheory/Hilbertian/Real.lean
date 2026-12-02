/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.FieldTheory.Hilbertian.Basic
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Real closed fields are not Hilbertian

`TauCeti.not_isHilbertian_of_isRealClosed` uses the irreducible separable polynomial
`Y ^ 3 - T` over `K(T)`. Its singleton Hilbert set is empty: every specialization
`Y ^ 3 - t` has a root by `IsRealClosed.exists_eq_pow_of_odd`. This is the cube case of
`TauCeti.IsHilbertian.infinite_setOf_forall_pow_ne`. In particular,
`TauCeti.not_isHilbertian_real` applies to `ℝ`.
-/

public section

namespace TauCeti

/-- A real closed field is not Hilbertian: every element is a cube, so no specialization of
`Y ^ 3 - T` is irreducible. -/
theorem not_isHilbertian_of_isRealClosed (K : Type*) [Field K] [IsRealClosed K] :
    ¬ IsHilbertian K := by
  intro hK
  obtain ⟨t, ht⟩ := (hK.infinite_setOf_forall_pow_ne (n := 3) (by decide) (by norm_num)).nonempty
  obtain ⟨b, hb⟩ := IsRealClosed.exists_eq_pow_of_odd t (n := 3) (by decide)
  exact ht b hb.symm

/-- The real numbers are not Hilbertian. This specialization is a `simp` rule for
`IsHilbertian ℝ`. For a quadratic witness `Y ^ 2 - (T ^ 2 + 1)` over `ℝ(T)`, see
Dèbes and Haran, *Almost hilbertian fields*, Examples 5.2, p. 285. -/
@[simp]
theorem not_isHilbertian_real : ¬ IsHilbertian ℝ :=
  not_isHilbertian_of_isRealClosed ℝ

end TauCeti
