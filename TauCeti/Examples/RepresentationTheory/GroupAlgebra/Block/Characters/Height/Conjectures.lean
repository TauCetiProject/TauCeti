/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height.Conjectures
import TauCeti.GroupTheory.Perm.FinThree.Subgroup
import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup
import TauCeti.RepresentationTheory.GroupAlgebra.Split.RootsOfUnity
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Checks of the height zero property and the Alperin-McKay property

* `S₃` at `p = 2`, over `ℤ₂` and `ℚ₂`. The block `b₀ = (1 + ρ + ρ²)/3`, with `ρ` a `3`-cycle, has
  defect groups `D` of order `2`, abelian, and its characters are the trivial and the sign
  character, both of height `0`. The normalizer of `D` is `D`, whose single block has the two
  characters of the cyclic group of order `2`: `|Irr₀(b₀)| = 2 = |Irr₀(b')|`. The block
  `b₁ = (2 - ρ - ρ²)/3` has defect group `1`. So both blocks have both properties.
* The trivial group: its block has defect zero, so has both properties.
-/

public section

open CategoryTheory Module _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples
  TauCeti.BlockCharactersExamples TauCeti.Examples.DefectZeroOrdinary
  TauCeti.Examples.BlockHeight
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.HeightConjectures

/-! ### `S₃` at `p = 2` -/

/-- **Check.** The block `b₀` of `ℤ₂[S₃]`, with abelian defect groups of order `2`, has the height
zero property: both its characters have height zero. -/
theorem blockHeightZeroProperty_b₀ : BlockHeightZeroProperty ℚ_[2] 2 (b₀ ℤ_[2]) :=
  blockHeightZeroProperty_of_forall_isMulCommutative
    (CharacterHeight.heightZeroCharacters_b₀ 2 _) fun D hD ↦ by
    have hcard : Nat.card D = 2 := card_eq_two_of_isDefectGroup_b₀ hD
    have := isCyclic_of_prime_card hcard
    infer_instance

/-- **Check.** The block `b₁` of `ℤ₂[S₃]`, with defect group `1`, has the height zero property: its
character, the standard one, has height zero. -/
theorem blockHeightZeroProperty_b₁ : BlockHeightZeroProperty ℚ_[2] 2 (b₁ ℤ_[2]) := by
  rw [isBlockIdempotent_b₁.blockHeightZeroProperty_iff isDefectGroup_b₁_bot]
  refine iff_of_true ?_ inferInstance
  refine (heightZeroCharacters_subset_blockCharacters ℚ_[2] 2 _ _).antisymm fun χ hχ ↦
    mem_heightZeroCharacters_iff.2 ⟨hχ, ?_⟩
  rw [blockCharacters_b₁_eq_singleton, Set.mem_singleton_iff] at hχ
  subst hχ
  refine characterHeight_eq_zero_of_blockDefect_eq_zero ?_ ?_
  · rw [← coe_centerMapRingHom]
    exact isBlockIdempotent_b₁.centerMapRingHom_residue.blockDefect_eq_zero_iff.2
      isDefectGroup_b₁_bot
  · rw [CharacterHeight.degreeValuation_two_standard,
      PrincipalBlockDefectExamples.factorization_card_two]

/-- **Check.** The block `b₁` of `ℤ₂[S₃]`, with defect group `1`, has the Alperin-McKay property. -/
theorem blockAlperinMcKayProperty_b₁ : BlockAlperinMcKayProperty ℚ_[2] 2 (b₁ ℤ_[2]) :=
  isBlockIdempotent_b₁.blockAlperinMcKayProperty_of_normal isDefectGroup_b₁_bot

/-- A group of order `2` has two irreducible characters over `ℚ₂`, both of height zero in its single
block. -/
theorem ncard_heightZeroCharacters_of_card_eq_two {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 2) {k : Type*} [CommSemiring k] (π : ℤ_[2] →+* k) :
    (heightZeroCharacters ℚ_[2] 2 π (1 : MonoidAlgebra ℤ_[2] N)).ncard = 2 := by
  have := isCyclic_of_prime_card hN
  have hK (V : FDRep ℚ_[2] N) (_ : Simple V) : finrank ℚ_[2] (V ⟶ V) = 1 :=
    finrank_end_eq_one_of_hasEnoughRootsOfUnity (m := 2) (fun g ↦ hN ▸ pow_card_eq_one') V
  rw [heightZeroCharacters_eq_blockCharacters_of_isMulCommutative hK, blockCharacters_one,
    ← Set.ncard_image_of_injective _
      (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective.comp_left,
    (bijOn_algebraMap_comp_irreducibleCharacters (AlgebraicClosure ℚ_[2]) hK).image_eq,
    ← Nat.card_coe_set_eq, card_irreducibleCharacters]
  let : CommGroup N := IsCyclic.commGroup
  rw [← hN]
  exact (Nat.card_congr ConjClasses.mkEquiv).symm

/-- **Check.** The block `b₀` of `ℤ₂[S₃]` has the Alperin-McKay property: a defect group `D` has
order `2` and is its own normalizer, and `|Irr₀(b₀)| = 2 = |Irr₀(b')|` for the single block `b'` of
`ℤ₂[D]`. -/
theorem blockAlperinMcKayProperty_b₀ : BlockAlperinMcKayProperty ℚ_[2] 2 (b₀ ℤ_[2]) := by
  rw [blockAlperinMcKayProperty_def]
  intro D hD b' hb' _
  have hcard := card_eq_two_of_isDefectGroup_b₀ hD
  have hN : Nat.card (Subgroup.normalizer (D : Set S₃)) = 2 := by
    rw [normalizer_eq_self_perm_fin_three_of_card_eq_two hcard, hcard]
  have hp : ¬IsUnit ((2 : ℕ) : ℤ_[2]) := PadicInt.prime_p.not_isUnit
  rw [CharacterHeight.heightZeroCharacters_b₀, ncard_blockCharacters_b₀,
    (isBlockIdempotent_iff_eq_one_of_isPGroup hp (IsPGroup.of_card (n := 1) (by simpa using hN))).1
      hb', OneMemClass.coe_one, ncard_heightZeroCharacters_of_card_eq_two hN]

/-! ### The trivial group -/

-- The block of the trivial group has the Alperin-McKay property and the height zero property.
example {b : Subalgebra.center ℤ_[2] (MonoidAlgebra ℤ_[2] (Multiplicative Unit))}
    (hb : IsBlockIdempotent b) :
    BlockHeightZeroProperty ℚ_[2] 2 b ∧ BlockAlperinMcKayProperty ℚ_[2] 2 b :=
  hb.blockHeightZeroProperty_and_blockAlperinMcKayProperty_of_not_dvd
    (fun V _ ↦ finrank_end_eq_one_of_hasEnoughRootsOfUnity (m := 1) (fun _ ↦ Subsingleton.elim _ _)
      V) (by simp)

end TauCeti.Examples.HeightConjectures
