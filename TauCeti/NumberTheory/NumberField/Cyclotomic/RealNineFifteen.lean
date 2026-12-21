/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv
import TauCeti.RingTheory.RootsOfUnity.Fifth
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Real cyclotomic generators at levels nine and fifteen

The sums of primitive roots and their inverses have degrees three and four
respectively. At levels divisible by five a power of the primitive root gives
an explicit square root of five in the real subfield.
-/

public section

open IntermediateField Polynomial

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

private theorem minpoly_add_inv_of_natDegree {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 2 < n) {p : ℚ[X]} (hm : p.Monic) (he : aeval (ζ + ζ⁻¹) p = 0)
    (hd : p.natDegree = n.totient / 2) : minpoly ℚ (ζ + ζ⁻¹) = p := by
  exact TauCeti.IntermediateField.minpoly_eq_of_natDegree_le_finrank_adjoin_simple hm he
    (hd.trans (hζ.finrank_adjoin_add_inv_rat hn).symm).le

/-- The real generator at level nine has minimal polynomial `X³ - 3X + 1`. -/
theorem minpoly_add_inv_of_nine (hζ : IsPrimitiveRoot ζ 9) :
    minpoly ℚ (ζ + ζ⁻¹) = X ^ 3 - 3 * X + 1 := by
  refine minpoly_add_inv_of_natDegree hζ (by decide) (by monicity!) ?_ ?_
  · have h₃ : IsPrimitiveRoot (ζ ^ 3) 3 := hζ.pow (by decide) (by decide)
    have hs := h₃.geom_sum_eq_zero (by decide : 1 < 3)
    norm_num [Finset.sum_range_succ] at hs
    have hz := hζ.ne_zero (by decide : 9 ≠ 0)
    norm_num [map_ofNat]
    field_simp
    linear_combination hs
  · rw [show Nat.totient 9 / 2 = 3 by decide]
    compute_degree!

/-- The real generator at level fifteen has minimal polynomial
`X⁴ - X³ - 4X² + 4X + 1`. -/
theorem minpoly_add_inv_of_fifteen (hζ : IsPrimitiveRoot ζ 15) :
    minpoly ℚ (ζ + ζ⁻¹) = X ^ 4 - X ^ 3 - 4 * X ^ 2 + 4 * X + 1 := by
  refine minpoly_add_inv_of_natDegree hζ (by decide) (by monicity!) ?_ ?_
  · have h₃ : IsPrimitiveRoot (ζ ^ 5) 3 := hζ.pow (by decide) (by decide)
    have hs := h₃.geom_sum_eq_zero (by decide : 1 < 3)
    norm_num [Finset.sum_range_succ] at hs
    have hz := hζ.ne_zero (by decide : 15 ≠ 0)
    have hc : ζ ^ 2 + ζ + 1 ≠ 0 := by
      intro he
      apply (by decide : ¬ 15 ∣ 3)
      apply hζ.dvd_of_pow_eq_one
      linear_combination (ζ - 1) * he
    norm_num [map_ofNat]
    field_simp
    apply mul_left_cancel₀ hc
    linear_combination hs
  · rw [show Nat.totient 15 / 2 = 4 by decide]
    compute_degree!

/-- Every real cyclotomic field of level divisible by five contains a square root of five. -/
theorem exists_sq_eq_five_adjoin_add_inv_of_five_dvd {n : ℕ} (hζ : IsPrimitiveRoot ζ n)
    (hn₀ : 0 < n) (hn : 5 ∣ n) : ∃ x : ℚ⟮ζ + ζ⁻¹⟯, x ^ 2 = 5 := by
  obtain ⟨m, rfl⟩ := hn
  have h₅ : IsPrimitiveRoot (ζ ^ m) 5 := hζ.pow hn₀ (by rw [Nat.mul_comm])
  let y : ℚ⟮ζ + ζ⁻¹⟯ := ⟨_, TauCeti.IntermediateField.pow_add_inv_pow_mem_adjoin_add_inv ℚ ζ m⟩
  refine ⟨1 + 2 * y, ?_⟩
  apply Subtype.ext
  push_cast
  exact h₅.one_add_two_mul_add_inv_sq_of_five

end IsPrimitiveRoot
