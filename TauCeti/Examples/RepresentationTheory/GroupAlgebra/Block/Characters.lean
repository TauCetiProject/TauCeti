/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Regression examples: the ordinary characters of the blocks of `S₃` at `p = 2`

Let `O` be a commutative ring in which `3` is invertible, for instance `ℤ₂` or `ℤ₂[ζ₃]`, and `K` a
field of characteristic zero that is an `O`-algebra. Let `r` be a `3`-cycle in `S₃`. The central
idempotents `b₀ = (1 + r + r²)/3` and `b₁ = (2 - r - r²)/3 = 1 - b₀` of `O[S₃]` are the block
idempotents for `O = ℤ₂`. With `TauCeti.blockCharacters`:

* the trivial and the sign character belong to `b₀`, on which their value is `1`, and not to `b₁`;
* the standard character does not belong to `b₀`, on which its value is `(2 - 1 - 1)/3 = 0`, so it
  belongs to `b₁ = 1 - b₀`;
* every irreducible character belongs to `1`, and none belongs to `0`.
-/

public section

open MonoidAlgebra

namespace TauCeti.BlockCharactersExamples

/-- The symmetric group `S₃`. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The `3`-cycle `r`. -/
abbrev r : S₃ := finRotate 3

section

variable (O : Type*) [CommRing O] [Invertible (3 : O)]

/-- `(1 + r + r²)/3` is central in `O[S₃]`. -/
theorem smul_one_add_r_add_r_sq_mem_center :
    ⅟(3 : O) • (1 + of O S₃ r + of O S₃ (r ^ 2)) ∈
      Subalgebra.center O (MonoidAlgebra O S₃) := by
  refine Subalgebra.smul_mem _ (Subalgebra.mem_center_iff.mpr fun x ↦ ?_) _
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have h : g * r = r * g ∧ g * r ^ 2 = r ^ 2 * g ∨ g * r = r ^ 2 * g ∧ g * r ^ 2 = r * g := by
      revert g; decide
    rw [mul_add, mul_add, add_mul, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_one,
      one_mul]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    abel
  | add x y hx hy => rw [add_mul, hx, hy, mul_add]
  | smul c x hx => rw [smul_mul_assoc, hx, mul_smul_comm]

/-- The central idempotent `b₀ = (1 + r + r²)/3` of `O[S₃]`. -/
noncomputable def b₀ : Subalgebra.center O (MonoidAlgebra O S₃) :=
  ⟨_, smul_one_add_r_add_r_sq_mem_center O⟩

theorem coe_b₀ : (b₀ O : MonoidAlgebra O S₃) = ⅟(3 : O) • (1 + of O S₃ r + of O S₃ (r ^ 2)) := by
  rw [b₀]

/-- `b₀` is idempotent. -/
theorem isIdempotentElem_b₀ : IsIdempotentElem (b₀ O) := by
  refine Subtype.ext ?_
  have h : of O S₃ r * of O S₃ r * of O S₃ r = 1 := by
    rw [← map_mul, ← map_mul, ← map_one (of O S₃)]
    exact congrArg _ (by decide)
  have h3 : (1 + of O S₃ r + of O S₃ r * of O S₃ r) * (1 + of O S₃ r + of O S₃ r * of O S₃ r) =
      (3 : O) • (1 + of O S₃ r + of O S₃ r * of O S₃ r) := by
    rw [ofNat_smul_eq_nsmul O 3]
    linear_combination (norm := noncomm_ring) (1 + 1 + of O S₃ r) * h
  rw [Subalgebra.coe_mul, coe_b₀, map_pow, pow_two, smul_mul_smul_comm, h3]
  simp [smul_smul, mul_assoc]

/-- The central idempotent `b₁ = 1 - b₀ = (2 - r - r²)/3` of `O[S₃]`. -/
noncomputable def b₁ : Subalgebra.center O (MonoidAlgebra O S₃) := 1 - b₀ O

/-- `b₁` is idempotent. -/
theorem isIdempotentElem_b₁ : IsIdempotentElem (b₁ O) :=
  (isIdempotentElem_b₀ O).one_sub

end

variable {O K : Type*} [CommRing O] [Invertible (3 : O)] [Field K] [CharZero K] [Algebra O K]

/-- The value on `b₀` of a function `χ` on `S₃`. -/
theorem sum_b₀ (χ : S₃ → K) :
    ∑ g, algebraMap O K ((b₀ O : MonoidAlgebra O S₃).coeff g) * χ g =
      (χ 1 + χ r + χ (r ^ 2)) / 3 := by
  have h3 : algebraMap O K ⅟3 = 3⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_ofNat (algebraMap O K) 3, ← map_mul, invOf_mul_self, map_one]
  have h (g : S₃) : algebraMap O K ((b₀ O : MonoidAlgebra O S₃).coeff g) = 3⁻¹ *
      ((if g = 1 then 1 else 0) + (if g = r then 1 else 0) + if g = r ^ 2 then 1 else 0) := by
    simp only [coe_b₀, coeff_smul, coeff_add, one_def, of_apply, coeff_single, _root_.smul_apply,
      _root_.add_apply, Finsupp.single_apply, smul_eq_mul, map_mul, map_add, h3,
      apply_ite (algebraMap O K), map_one, map_zero]
  simp only [h, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable (O K) in
/-- The characters of `b₁ = 1 - b₀` are the irreducible characters that do not belong to `b₀`. -/
theorem blockCharacters_b₁ : blockCharacters K (b₁ O : MonoidAlgebra O S₃) =
    irreducibleCharacters K S₃ \ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [b₁, AddSubgroupClass.coe_sub, OneMemClass.coe_one,
    blockCharacters_one_sub (isIdempotentElem_b₀ O)]

variable (K) in
/-- The sign character of `S₃` with values in `K`. -/
noncomputable abbrev signCharacter : S₃ →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp Equiv.Perm.sign

/-- The trivial character belongs to `b₀`. -/
theorem one_mem_blockCharacters_b₀ :
    (fun _ ↦ 1 : S₃ → K) ∈ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O) one_mem_irreducibleCharacters,
    sum_b₀]
  norm_num

/-- The sign character belongs to `b₀`. -/
theorem sign_mem_blockCharacters_b₀ :
    (fun g ↦ (signCharacter K g : K)) ∈ blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O)
    (MonoidHom.coe_mem_irreducibleCharacters _), sum_b₀]
  norm_num [sign_finRotate]

/-- The standard character of `S₃` is an irreducible character. -/
theorem character_standard_mem_irreducibleCharacters :
    (standardRepresentation K (Fin 3)).character ∈ irreducibleCharacters K S₃ :=
  have := isIrreducible_standardRepresentation_fin_three (k := K) three_ne_zero
  character_mem_irreducibleCharacters _

/-- The standard character does not belong to `b₀`. -/
theorem character_standard_notMem_blockCharacters_b₀ :
    (standardRepresentation K (Fin 3)).character ∉
      blockCharacters K (b₀ O : MonoidAlgebra O S₃) := by
  rw [mem_blockCharacters_iff_sum_ne_zero (isIdempotentElem_b₀ O)
    character_standard_mem_irreducibleCharacters, sum_b₀]
  simp +decide only [char_standardRepresentation_fin_three]
  norm_num

-- So `b₁` has the standard character, and neither the trivial nor the sign character.
example : (standardRepresentation K (Fin 3)).character ∈
    blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ ⟨character_standard_mem_irreducibleCharacters,
    character_standard_notMem_blockCharacters_b₀⟩

example : (fun _ ↦ 1 : S₃ → K) ∉ blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ fun h ↦ h.2 one_mem_blockCharacters_b₀

example : (fun g ↦ (signCharacter K g : K)) ∉ blockCharacters K (b₁ O : MonoidAlgebra O S₃) :=
  blockCharacters_b₁ O K ▸ fun h ↦ h.2 sign_mem_blockCharacters_b₀

-- No character belongs to both `b₀` and `b₁`, because `b₀ b₁ = 0`.
example : blockCharacters K (b₀ O : MonoidAlgebra O S₃) ∩
    blockCharacters K (b₁ O : MonoidAlgebra O S₃) = ∅ := by
  have h : b₀ O * b₁ O = 0 := (isIdempotentElem_b₀ O).mul_one_sub_self
  rw [← blockCharacters_mul (isIdempotentElem_b₀ O) (isIdempotentElem_b₁ O),
    ← Subalgebra.coe_mul, h, Subalgebra.coe_zero, blockCharacters_zero]

-- All three characters belong to `1` and none to `0`.
example : blockCharacters K (1 : MonoidAlgebra O S₃) = irreducibleCharacters K S₃ := by simp

example : blockCharacters K (0 : MonoidAlgebra O S₃) = ∅ := by simp

end TauCeti.BlockCharactersExamples
