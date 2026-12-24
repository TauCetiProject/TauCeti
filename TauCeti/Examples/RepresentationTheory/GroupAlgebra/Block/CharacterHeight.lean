/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Defect.Symmetric
public import TauCeti.RepresentationTheory.Dihedral
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CharacterHeight
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup

/-!
# Heights of the characters of `S₃` and of the dihedral group of order `8`

The Checks of `TauCeti.characterHeight` and `TauCeti.characterDefect`, over a field `K` of
characteristic zero.

* `S₃`, `p = 2`, `|S₃|₂ = 2`: in the block `1 + ρ + ρ²` of `𝔽₂[S₃]`, of defect `1`, the linear
  characters have height `0` and defect `1`. In the block `ρ + ρ²`, of defect `0`, the standard
  character, of degree `2`, has height `1 - (1 - 0) = 0` and defect `1 - 1 = 0`.
* `S₃`, `p = 3`: in the single block `1` of `𝔽₃[S₃]`, of defect `1`, all three characters, of
  degrees `1, 1, 2`, have height `0`.
* `D₈`, `p = 2`: in the single block `1` of `𝔽₂[D₈]`, of defect `3`, the linear characters have
  height `0`, and the irreducible characters of degree `2` have height `1` and defect `2`.
* The trivial character of the trivial group has height `0`.
-/

public section

namespace TauCeti.Examples.CharacterHeight

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.PrincipalBlockDefectExamples
  TauCeti.Examples.BlockDefectSymmetric TauCeti.BlockCharactersExamples

variable {K : Type*} [Field K] [CharZero K]

/-- A linear character has degree `1`, so `ν(χ(1)) = 0` at every prime. -/
theorem degreeValuation_linear {G : Type*} [Group G] (p : ℕ) (χ : G →* Kˣ) :
    degreeValuation p (fun g ↦ (χ g : K)) = 0 := by
  rw [degreeValuation_eq (n := 1) (by simp), Nat.factorization_one, zero_apply]

/-- A linear character has height `0` in every block. -/
theorem characterHeight_linear {k G : Type*} [CommSemiring k] [Group G] (p : ℕ)
    (e : MonoidAlgebra k G) (χ : G →* Kˣ) : characterHeight p e (fun g ↦ (χ g : K)) = 0 := by
  rw [characterHeight_def, degreeValuation_linear, Nat.zero_sub]

/-! ### `S₃` -/

omit [CharZero K] in
/-- The standard character of `S₃` has degree `2`. -/
theorem character_standard_one : (standardRepresentation K (Fin 3)).character 1 = (2 : ℕ) := by
  simp

/-- `S₃`, `p = 2`: the linear characters have defect `1`, the defect of the principal block. -/
theorem characterDefect_two_linear (χ : S₃ →* Kˣ) :
    characterDefect 2 (fun g ↦ (χ g : K)) = 1 := by
  rw [characterDefect_def, degreeValuation_linear, factorization_card_two]

theorem degreeValuation_two_standard :
    degreeValuation 2 (standardRepresentation K (Fin 3)).character = 1 := by
  rw [degreeValuation_eq character_standard_one, Nat.prime_two.factorization_self]

/-- `S₃`, `p = 2`: the standard character has height `0` in its block `ρ + ρ²`, of defect `0`. The
exponent `a - d = 1` is the exponent of `2` in its degree. -/
theorem characterHeight_blockTwoS₃_standard :
    characterHeight 2 (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃)
      (standardRepresentation K (Fin 3)).character = 0 :=
  characterHeight_eq_zero_of_blockDefect_eq_zero blockDefect_blockTwoS₃
    (by rw [degreeValuation_two_standard, factorization_card_two])

/-- `S₃`, `p = 2`: the standard character has defect `0`, the defect of its block. -/
theorem characterDefect_two_standard :
    characterDefect 2 (standardRepresentation K (Fin 3)).character = 0 := by
  rw [characterDefect_def, degreeValuation_two_standard, factorization_card_two]

section Reduction

variable {O : Type*} [CommRing O] [Invertible (3 : O)] (π : O →+* ZMod 2)

/-- `b₀ = (1 + ρ + ρ²)/3` reduces modulo `2` to the block `1 + ρ + ρ²` of `𝔽₂[S₃]`. -/
theorem centerMapRingHom_b₀ : centerMapRingHom S₃ π (b₀ O) = blockOneS₃ := by
  have h3 : π ⅟3 = 1 := by
    have h : π ⅟3 * 3 = 1 := by rw [← map_ofNat π 3, ← map_mul, invOf_mul_self, map_one]
    rwa [show (3 : ZMod 2) = 1 by decide, mul_one] at h
  refine Subtype.ext ?_
  rw [coe_centerMapRingHom, coe_b₀, coe_blockOneS₃]
  ext g
  simp [h3, one_def, Finsupp.single_apply]

/-- `b₁ = 1 - b₀ = (2 - ρ - ρ²)/3` reduces modulo `2` to the block `ρ + ρ²` of `𝔽₂[S₃]`. -/
theorem centerMapRingHom_b₁ : centerMapRingHom S₃ π (b₁ O) = blockTwoS₃ := by
  rw [b₁, map_sub, map_one, centerMapRingHom_b₀, sub_eq_iff_eq_add', blockOneS₃_add_blockTwoS₃]

variable [Algebra O K]

/-- `S₃`, `p = 2`: the trivial character is a character of height zero of the block `b₀`. -/
theorem one_mem_heightZeroCharacters_b₀ :
    (fun _ ↦ 1 : S₃ → K) ∈ heightZeroCharacters K 2 π (b₀ O : MonoidAlgebra O S₃) :=
  mem_heightZeroCharacters_iff.2 ⟨one_mem_blockCharacters_b₀, characterHeight_linear 2 _ 1⟩

/-- `S₃`, `p = 2`: the sign character is a character of height zero of the block `b₀`. -/
theorem sign_mem_heightZeroCharacters_b₀ :
    (fun g ↦ (signCharacter K g : K)) ∈
      heightZeroCharacters K 2 π (b₀ O : MonoidAlgebra O S₃) :=
  mem_heightZeroCharacters_iff.2 ⟨sign_mem_blockCharacters_b₀, characterHeight_linear 2 _ _⟩

/-- `S₃`, `p = 2`: the standard character is a character of height zero of the block `b₁`. -/
theorem character_standard_mem_heightZeroCharacters_b₁ :
    (standardRepresentation K (Fin 3)).character ∈
      heightZeroCharacters K 2 π (b₁ O : MonoidAlgebra O S₃) := by
  refine mem_heightZeroCharacters_iff.2 ⟨character_standard_mem_blockCharacters_b₁, ?_⟩
  rw [← coe_centerMapRingHom, centerMapRingHom_b₁, characterHeight_blockTwoS₃_standard]

end Reduction

/-- `S₃`, `p = 3`: the standard character, of degree `2`, has height `0` in the single block. -/
theorem characterHeight_three_standard :
    characterHeight 3 (1 : MonoidAlgebra (ZMod 3) S₃)
      (standardRepresentation K (Fin 3)).character = 0 := by
  rw [characterHeight_def, degreeValuation_eq character_standard_one,
    Nat.factorization_eq_zero_of_not_dvd (by decide), Nat.zero_sub]

/-! ### The dihedral group of order `8` -/

/-- The dihedral group of order `8` is a `2`-group. -/
theorem isPGroup_dihedralGroup_four : IsPGroup 2 (DihedralGroup 4) :=
  IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)

/-- The identity is a block idempotent of `𝔽₂[D₈]`, the only one. -/
theorem isBlockIdempotent_one_dihedralGroup_four :
    IsBlockIdempotent (1 : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) (DihedralGroup 4))) :=
  isBlockIdempotent_one_of_isPGroup (p := 2) (by simp +decide) isPGroup_dihedralGroup_four

omit [CharZero K] in
/-- For `ζ` a primitive fourth root of unity, the representation of `D₈` of degree `2` attached to
the character `i ↦ ζ ^ i` of the rotations is irreducible. -/
theorem isIrreducible_dihedralRep_four {ζ : K} (hζ : IsPrimitiveRoot ζ 4) :
    (Representation.ofGL
      (AddChar.zmodChar 4 hζ.pow_eq_one).dihedralRep).IsIrreducible := by
  refine AddChar.isIrreducible_ofGL_dihedralRep _ (i := 1) fun h ↦ ?_
  rw [show (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide,
    show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) by decide, AddChar.zmodChar_apply',
    AddChar.zmodChar_apply'] at h
  exact absurd (hζ.pow_inj (by decide) (by decide) h) (by decide)

/-- `D₈`, `p = 2`: a character of degree `2` has height `1` in the single block. -/
theorem characterHeight_dihedralRep_four (ψ : AddChar (ZMod 4) K) :
    characterHeight 2 (1 : MonoidAlgebra (ZMod 2) (DihedralGroup 4))
      (Representation.ofGL ψ.dihedralRep).character = 1 := by
  rw [← OneMemClass.coe_one (Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) (DihedralGroup 4))),
    isBlockIdempotent_one_dihedralGroup_four.characterHeight_of_isPGroup
    isPGroup_dihedralGroup_four, degreeValuation_character, Module.finrank_fin_fun,
    Nat.prime_two.factorization_self]

/-- `D₈`, `p = 2`: a character of degree `2` has defect `2`, one less than the defect `3` of the
block. -/
theorem characterDefect_dihedralRep_four (ψ : AddChar (ZMod 4) K) :
    characterDefect 2 (Representation.ofGL ψ.dihedralRep).character = 2 := by
  rw [characterDefect_def, degreeValuation_character, Module.finrank_fin_fun,
    Nat.prime_two.factorization_self, DihedralGroup.nat_card, show 2 * 4 = 2 ^ 3 by norm_num,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

/-- The defect of the block of `𝔽₂[D₈]` is `3`. -/
theorem blockDefect_dihedralGroup_four :
    blockDefect 2 (1 : MonoidAlgebra (ZMod 2) (DihedralGroup 4)) = 3 := by
  rw [blockDefect_one, DihedralGroup.nat_card, show 2 * 4 = 2 ^ 3 by norm_num,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

-- Height plus defect is the defect of the block: `1 + 2 = 3`.
example (ψ : AddChar (ZMod 4) K) :
    characterHeight 2 (1 : MonoidAlgebra (ZMod 2) (DihedralGroup 4))
        (Representation.ofGL ψ.dihedralRep).character +
      characterDefect 2 (Representation.ofGL ψ.dihedralRep).character =
        blockDefect 2 (1 : MonoidAlgebra (ZMod 2) (DihedralGroup 4)) := by
  rw [characterHeight_dihedralRep_four, characterDefect_dihedralRep_four,
    blockDefect_dihedralGroup_four]

/-! ### The trivial group -/

-- The trivial character of the trivial group has height `0` and defect `0` at every prime.
example (p : ℕ) [Fact p.Prime] :
    characterHeight p (1 : MonoidAlgebra (ZMod p) (Multiplicative Unit)) (fun _ ↦ (1 : K)) = 0 :=
  characterHeight_linear p _ 1

end TauCeti.Examples.CharacterHeight
