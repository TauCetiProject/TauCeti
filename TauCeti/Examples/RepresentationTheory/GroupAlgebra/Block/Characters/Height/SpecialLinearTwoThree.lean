/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.SpecialLinearTwoThree
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Three
import TauCeti.RepresentationTheory.GroupAlgebra.Block.NormalPSubgroup

/-!
# Heights of the characters of `SL(2, 3)` at `p = 2`

The quaternion subgroup `Q₈` of `SL(2, 3)` is normal and contains its centralizer, so `1` is the
only block idempotent of `R[SL(2, 3)]` for a local ring `R` in which `2` is not a unit, such as a
field of characteristic `2` or the valuation ring of a `2`-modular system. Its defect is `3`, the
exponent of `2` in `|SL(2, 3)| = 24`. The rows of the certified character table
(`TauCeti.irreducibleCharacters_specialLinearTwoThree`), of degrees `1, 1, 1, 3, 2, 2, 2`, have
heights `0, 0, 0, 0, 1, 1, 1`, so four characters have height zero.
-/

public section

open _root_.MonoidAlgebra Matrix

namespace TauCeti.Examples.HeightSpecialLinearTwoThree

/-- The group `SL(2, 3)`. -/
local notation "H" => SpecialLinearGroup (Fin 2) (ZMod 3)

/-- **`1` is the only block idempotent of `R[SL(2, 3)]`**, for a local ring `R` in which `2` is not
a unit. -/
theorem isBlockIdempotent_iff_eq_one {R : Type*} [CommRing R] [IsLocalRing R]
    (h2 : ¬IsUnit (2 : R)) {b : Subalgebra.center R (MonoidAlgebra R H)} :
    IsBlockIdempotent b ↔ b = 1 :=
  isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer (p := 2) (by simpa using h2)
    isPGroup_sl2ZModThreeQuaternionSubgroup
    (isPGroup_sl2ZModThreeQuaternionSubgroup.to_le centralizer_sl2ZModThreeQuaternionSubgroup_le)

variable {k : Type*} [CommSemiring k] [Nontrivial k]

variable (k) in
/-- The defect of the block `1` of `k[SL(2, 3)]` at `p = 2` is `3`. -/
theorem blockDefect_one_specialLinearTwoThree :
    blockDefect 2 (1 : MonoidAlgebra k H) = 3 := by
  rw [blockDefect_one, natCard_sl2_zmod_three, show 24 = 2 ^ 3 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd]

/-- **The heights** of the rows of the character table of `SL(2, 3)`, of degrees
`1, 1, 1, 3, 2, 2, 2`, are `0, 0, 0, 0, 1, 1, 1`: only the last three rows have height one. -/
theorem characterHeight_specialLinearTwoThreeCharacter (i : SpecialLinearTwoThreeClassIndex) :
    characterHeight 2 (1 : MonoidAlgebra k H) (specialLinearTwoThreeCharacter i) =
      if (i : ℕ) < 4 then 0 else 1 := by
  rw [characterHeight_one, degreeValuation_eq (specialLinearTwoThreeCharacter_one i),
    specialLinearTwoThreeCharacterDegrees_apply]
  -- `simp` evaluates the degree vector at the numerals of `Fin 7`, the type of the class indices.
  have h (j : Fin 7) : (![1, 1, 1, 3, 2, 2, 2] j : ℕ).factorization 2 =
      if (j : ℕ) < 4 then 0 else 1 := by
    fin_cases j <;> simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
  exact h i

/-- **`|Irr₀(B)| = 4` for the block of `SL(2, 3)` at `p = 2`**: the characters of height zero are
the three linear characters and the character of degree `3`. Here `O` is any ring of coefficients in
`ℂ` with a homomorphism `π` to a nontrivial ring `k`, for instance the residue field of a splitting
`2`-modular system. -/
theorem ncard_heightZeroCharacters_one {O : Type*} [CommRing O] [Algebra O ℂ] (π : O →+* k) :
    (heightZeroCharacters ℂ 2 π (1 : MonoidAlgebra O H)).ncard = 4 := by
  have h : heightZeroCharacters ℂ 2 π (1 : MonoidAlgebra O H) = specialLinearTwoThreeCharacter ''
      {i : SpecialLinearTwoThreeClassIndex | (i : ℕ) < 4} := by
    have hiff (i : SpecialLinearTwoThreeClassIndex) : characterHeight 2
        (1 : MonoidAlgebra k H) (specialLinearTwoThreeCharacter i) = 0 ↔ (i : ℕ) < 4 := by
      rw [characterHeight_specialLinearTwoThreeCharacter]
      split_ifs with hi <;> simp [hi]
    ext χ
    simp only [mem_heightZeroCharacters_iff, blockCharacters_one, map_one,
      irreducibleCharacters_specialLinearTwoThree, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, (hiff i).1 hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (hiff i).2 hi⟩
  rw [h, Set.ncard_image_of_injective _ specialLinearTwoThreeCharacter_injective,
    Set.ncard_eq_toFinset_card']
  decide

end TauCeti.Examples.HeightSpecialLinearTwoThree
