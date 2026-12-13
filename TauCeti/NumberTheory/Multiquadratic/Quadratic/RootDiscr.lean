/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Root discriminant bounds from quadratic subfields

A square root of a squarefree integer in a number field gives a lower bound on the root
discriminant of the ambient field. The bound retains the factor of two when the
fundamental discriminant is four times the radicand.
-/

public section

namespace TauCeti.Multiquadratic

open _root_.IntermediateField
open _root_.NumberField (rootDiscr)

/-- A field containing a square root of a squarefree integer `d` has root discriminant at least
the square root of the absolute value of `fundamentalDiscriminant d`. -/
theorem sqrt_abs_fundamentalDiscriminant_le_rootDiscr_of_sq_eq
    {E : Type*} [Field E] [NumberField E] {d : ℤ} (hsf : Squarefree d)
    {z : E} (hz : z ^ 2 = algebraMap ℤ E d) :
    √|(fundamentalDiscriminant d : ℝ)| ≤ rootDiscr E := by
  by_cases h : d = 1
  · subst d
    simpa [fundamentalDiscriminant_of_mod_four_eq_one (by decide : (1 : ℤ) % 4 = 1)] using
      TauCeti.NumberField.one_le_rootDiscr E
  have hnsq := not_isSquare_intCast_of_squarefree_of_ne_one hsf h
  have hdeg : Module.finrank ℚ (adjoin ℚ ({z} : Set E)) = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (by
      rw [hz, IsScalarTower.algebraMap_apply ℤ ℚ E, algebraMap_int_eq, Int.coe_castRingHom]) hnsq
  have hd := discr_adjoin_singleton_eq_fundamentalDiscriminant hsf hz hnsq
  have heq : rootDiscr (adjoin ℚ ({z} : Set E)) = √|(fundamentalDiscriminant d : ℝ)| := by
    rw [TauCeti.NumberField.rootDiscr_eq_sqrt_natAbs_discr _ hdeg, Nat.cast_natAbs, Int.cast_abs,
      hd]
  rw [← heq]
  exact TauCeti.NumberField.rootDiscr_le_of_extension (adjoin ℚ ({z} : Set E)) E

end TauCeti.Multiquadratic
