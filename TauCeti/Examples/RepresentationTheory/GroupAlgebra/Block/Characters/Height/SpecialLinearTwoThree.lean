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
only block idempotent of `𝔽₂[SL(2, 3)]`. Its defect is `3`, the exponent of `2` in
`|SL(2, 3)| = 24`. The rows of the certified character table
(`TauCeti.irreducibleCharacters_specialLinearTwoThree`), of degrees `1, 1, 1, 3, 2, 2, 2`, have
heights `0, 0, 0, 0, 1, 1, 1`, so four characters have height zero.
-/

public section

open _root_.MonoidAlgebra Matrix

namespace TauCeti.Examples.HeightSpecialLinearTwoThree

/-- The group `SL(2, 3)`. -/
local notation "H" => SpecialLinearGroup (Fin 2) (ZMod 3)

/-- The quaternion subgroup of `SL(2, 3)` contains its centralizer. -/
theorem centralizer_sl2ZModThreeQuaternionSubgroup_le :
    Subgroup.centralizer (sl2ZModThreeQuaternionSubgroup : Set H) ≤
      sl2ZModThreeQuaternionSubgroup := by
  intro g hg
  by_contra hgQ
  refine (conj_ne_and_ne_neg_of_notMem_sl2ZModThreeQuaternionSubgroup hgQ
    sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup (by decide) (by decide)).1 ?_
  rw [← Subgroup.mem_centralizer_iff.1 hg _ sl2ZModThreeI_mem_sl2ZModThreeQuaternionSubgroup,
    mul_inv_cancel_right]

/-- **`1` is the only block idempotent of `𝔽₂[SL(2, 3)]`.** -/
theorem isBlockIdempotent_iff_eq_one {b : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) H)} :
    IsBlockIdempotent b ↔ b = 1 :=
  isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer (p := 2)
    isPGroup_sl2ZModThreeQuaternionSubgroup
    (isPGroup_sl2ZModThreeQuaternionSubgroup.to_le centralizer_sl2ZModThreeQuaternionSubgroup_le)

/-- The defect of the block of `𝔽₂[SL(2, 3)]` is `3`. -/
theorem blockDefect_one_specialLinearTwoThree :
    blockDefect 2 (1 : MonoidAlgebra (ZMod 2) H) = 3 := by
  rw [blockDefect_one, natCard_sl2_zmod_three, show 24 = 2 ^ 3 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd]

/-- **The heights** of the rows of the character table of `SL(2, 3)`, of degrees
`1, 1, 1, 3, 2, 2, 2`, are `0, 0, 0, 0, 1, 1, 1`: only the last three rows have height one. -/
theorem characterHeight_specialLinearTwoThreeCharacter (i : SpecialLinearTwoThreeClassIndex) :
    characterHeight 2 (1 : MonoidAlgebra (ZMod 2) H) (specialLinearTwoThreeCharacter i) =
      if (i : ℕ) < 4 then 0 else 1 := by
  rw [characterHeight_one, degreeValuation_eq (specialLinearTwoThreeCharacter_one i),
    specialLinearTwoThreeCharacterDegrees_apply]
  have h1 : (1 : ℕ).factorization 2 = 0 := by simp
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h3 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  fin_cases i
  exacts [h1, h1, h1, h3, h2, h2, h2]

/-- The rows of the character table of `SL(2, 3)` are distinct: their values at the element `t` of
order three are `1, ω, ω², 0, -1, -ω, -ω²`. -/
theorem specialLinearTwoThreeCharacter_injective :
    Function.Injective specialLinearTwoThreeCharacter := by
  have htable : ∀ i j : SpecialLinearTwoThreeClassIndex,
      specialLinearTwoThreeExactCharacterTable i ⟨3, by decide⟩ =
        specialLinearTwoThreeExactCharacterTable j ⟨3, by decide⟩ → i = j := by
    simp only [specialLinearTwoThreeExactCharacterTable_apply]
    decide +kernel
  refine fun i j hij ↦ htable i j (Cyclotomic.complexEmbedding_injective ?_)
  simpa only [specialLinearTwoThreeCharacter_apply, ClassData.index_rep] using
    congrFun hij (specialLinearTwoThreeClassData.rep ⟨3, by decide⟩)

/-- **`|Irr₀(B)| = 4` for the block of `SL(2, 3)` at `p = 2`**: the characters of height zero are
the three linear characters and the character of degree `3`. Here `O` is any ring of coefficients in
`ℂ` with a homomorphism `π` to `𝔽₂`. -/
theorem ncard_heightZeroCharacters_one {O : Type*} [CommRing O] [Algebra O ℂ] (π : O →+* ZMod 2) :
    (heightZeroCharacters ℂ 2 π (1 : MonoidAlgebra O H)).ncard = 4 := by
  have h : heightZeroCharacters ℂ 2 π (1 : MonoidAlgebra O H) = specialLinearTwoThreeCharacter ''
      {i : SpecialLinearTwoThreeClassIndex | (i : ℕ) < 4} := by
    have hiff (i : SpecialLinearTwoThreeClassIndex) : characterHeight 2
        (1 : MonoidAlgebra (ZMod 2) H) (specialLinearTwoThreeCharacter i) = 0 ↔ (i : ℕ) < 4 := by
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
