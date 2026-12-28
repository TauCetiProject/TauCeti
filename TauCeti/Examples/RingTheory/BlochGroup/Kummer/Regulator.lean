/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Kummer.Regulator

/-!
# First values of the finite regulator

The finite regulator is trivial at order one, and replacing the root of unity by its inverse negates
it, which fixes the sign of the exponent in the root law. Over `ℚ` at order five the symbol `[2]`
has boundary `2 ∧ (-1)`, which is `2`-torsion and so divisible by `5`. The class of `[2]` in the
extended pre-Bloch group is killed by `6`, so its finite regulator is trivial.
-/

public section

open OnePoint

namespace TauCeti.Examples

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsAbelianGalois F L]

/-- At order one there is only one power class, so the finite regulator is zero. -/
example {ζ : L} (hζ : IsPrimitiveRoot ζ 1) :
    finiteRegulator (F := F) odd_one hζ (fun a ha ↦ by simpa using ha) = 0 := by
  ext z
  rw [zero_apply, ← one_nsmul (finiteRegulator _ _ _ z), ZModModule.char_nsmul_eq_zero]

/-- The finite regulator at `ζ⁻¹`, written as `ζ ^ (n - 1)`, is the negative of that at `ζ`. -/
example {n : ℕ} [NeZero n] (hn : Odd n) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (hF : ∀ a : F, a ^ n = 1 → a = 1) (z : projExteriorBoundaryDvd F n) :
    finiteRegulator hn hζ.inv hF z = -finiteRegulator hn hζ hF z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hab : m * m ≡ 1 [MOD m + 1] := (ZMod.natCast_eq_natCast_iff _ _ _).1 <| by
    have h : (m : ZMod (m + 1)) = -1 := eq_neg_of_add_eq_zero_left (by simp)
    rw [Nat.cast_mul, h, neg_one_mul, neg_neg, Nat.cast_one]
  have hinv : ζ⁻¹ = ζ ^ m := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])
  have h := finiteRegulator_pow_eq_nsmul_of_mul_modEq_one hn hζ hF hab z
  simp only [← hinv] at h
  rw [h, eq_neg_iff_add_eq_zero, ← succ_nsmul, ZModModule.char_nsmul_eq_zero]

/-- Over `ℚ` at order five, `[2]` is a symbol with boundary divisible by `5`, and its finite
regulator is zero. -/
example {L : Type*} [Field L] [Algebra ℚ L] [IsAbelianGalois ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 5) :
    ∃ h : extendedPreBloch.mk ℚ (.of ((2 : ℚ) : OnePoint ℚ)) ∈ projExteriorBoundaryDvd ℚ 5,
      finiteRegulator (by decide) hζ
        (fun _ ha ↦ (by decide : Odd 5).pow_injective (ha.trans (one_pow 5).symm)) ⟨_, h⟩ = 0 := by
  -- `[2] = -[1/2]` and `2 • [1/2] = [0]`, which is killed by `3`.
  have h6 : 6 • extendedPreBloch.mk ℚ (.of ((2 : ℚ) : OnePoint ℚ)) = 0 := by
    have h := extendedPreBloch.mk_of_coe_one_sub (F := ℚ) 2⁻¹
    rw [show (1 - 2⁻¹ : ℚ) = 2⁻¹ by norm_num, extendedPreBloch.mk_of_coe_inv two_ne_zero,
      sub_neg_eq_add, ← sub_eq_iff_eq_add] at h
    have h3 := extendedPreBloch.three_nsmul_mk_of_zero (F := ℚ)
    rw [← h] at h3
    rw [← neg_eq_zero, ← h3]
    module
  have hmem : extendedPreBloch.mk ℚ (.of ((2 : ℚ) : OnePoint ℚ)) ∈
      projExteriorBoundaryDvd ℚ 5 := by
    have h := neg_mem (nsmul_mem_projExteriorBoundaryDvd (n := 5)
      (extendedPreBloch.mk ℚ (.of ((2 : ℚ) : OnePoint ℚ))))
    rwa [neg_eq_of_add_eq_zero_right (by rw [← succ_nsmul]; exact h6)] at h
  have h (f : projExteriorBoundaryDvd ℚ 5 →+ Additive (powerClassQuotient Lˣ 5)) :
      f ⟨_, hmem⟩ = 0 := by
    have hf : 6 • f ⟨_, hmem⟩ = 0 := by
      rw [← map_nsmul, show 6 • (⟨_, hmem⟩ : projExteriorBoundaryDvd ℚ 5) = 0 from Subtype.ext h6,
        map_zero]
    rwa [succ_nsmul, ZModModule.char_nsmul_eq_zero, zero_add] at hf
  exact ⟨hmem, h _⟩

end TauCeti.Examples
