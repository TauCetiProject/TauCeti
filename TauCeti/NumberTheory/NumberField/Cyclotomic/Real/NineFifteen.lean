/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Fifth
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Real cyclotomic generators at levels nine and fifteen

At level nine the sum of a primitive root and its inverse generates a cubic field.
At levels divisible by five a power of the primitive root gives an explicit
square root of five in the real subfield.
-/

public section

open IntermediateField Polynomial

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K}

/-- The real generator at level nine has minimal polynomial `X³ - 3X + 1`. -/
theorem minpoly_add_inv_of_nine [CharZero K] (hζ : IsPrimitiveRoot ζ 9) :
    minpoly ℚ (ζ + ζ⁻¹) = X ^ 3 - 3 * X + 1 := by
  refine TauCeti.IntermediateField.minpoly_eq_of_natDegree_le_finrank_adjoin_simple
    (by monicity!) ?_ ?_
  · have h₃ : IsPrimitiveRoot (ζ ^ 3) 3 := hζ.pow (by decide) (by decide)
    have hz := hζ.ne_zero (by decide : 9 ≠ 0)
    norm_num [map_ofNat]
    field_simp
    linear_combination h₃.one_add_add_sq
  · rw [hζ.finrank_adjoin_add_inv_rat (by decide), show Nat.totient 9 / 2 = 3 by decide]
    compute_degree!

/-- Every real cyclotomic field of level divisible by five contains a square root of five. -/
theorem exists_sq_eq_five_adjoin_add_inv_of_five_dvd (k : Type*) [Field k] [Algebra k K]
    {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn₀ : 0 < n) (hn : 5 ∣ n) :
    ∃ x : k⟮ζ + ζ⁻¹⟯, x ^ 2 = 5 := by
  obtain ⟨m, rfl⟩ := hn
  have h₅ : IsPrimitiveRoot (ζ ^ m) 5 := hζ.pow hn₀ (by rw [Nat.mul_comm])
  let y : k⟮ζ + ζ⁻¹⟯ := ⟨_, TauCeti.IntermediateField.pow_add_inv_pow_mem_adjoin_add_inv k ζ m⟩
  refine ⟨1 + 2 * y, ?_⟩
  apply Subtype.ext
  push_cast
  exact h₅.one_add_two_mul_add_inv_sq_of_five

end IsPrimitiveRoot
