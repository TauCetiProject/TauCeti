/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height.Brauer

/-!
# Checks of the relations between heights and defects

* The block `b₁ = (2 - ρ - ρ²)/3` of `ℤ₂[S₃]`, with `ρ` a `3`-cycle, has defect `0`, and its
  character over `ℚ₂` has degree `2`, so `ν(χ(1)) = 1 = a - d`.
* The splitting hypothesis in `TauCeti.IsBlockIdempotent.heightZeroCharacters_nonempty` is needed:
  the block `(2 - r - r²)/3` of `ℤ₂[C₃]`, with `C₃ = ⟨r⟩`, has no character of height zero over
  `ℚ₂`.
-/

public section

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples TauCeti.BlockCharactersExamples
  TauCeti.Examples.DefectZeroOrdinary TauCeti.Examples.BlockHeight
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.HeightDefect

/-- **Check.** For the block `b₁` of `ℤ₂[S₃]` the height of a character is one less than the
exponent of `2` in its degree: the defect of the block is `0` and `|S₃|₂ = 2`. -/
theorem characterHeight_b₁_add_one {χ : S₃ → ℚ_[2]}
    (hχ : χ ∈ blockCharacters ℚ_[2] (b₁ ℤ_[2] : MonoidAlgebra ℤ_[2] S₃)) :
    characterHeight 2 (mapRingHom S₃ (residue ℤ_[2]) (b₁ ℤ_[2] : MonoidAlgebra ℤ_[2] S₃)) χ + 1 =
      degreeValuation 2 χ := by
  have hb : IsBlockIdempotent (centerMapRingHom S₃ (residue ℤ_[2]) (b₁ ℤ_[2])) :=
    (isBlockIdempotent_centerMapRingHom_iff (IsLocalRing.maximalIdeal ℤ_[2])
      IsLocalRing.residue_surjective IsLocalRing.ker_residue
      isBlockIdempotent_b₁.isIdempotentElem).2 isBlockIdempotent_b₁
  have h := isBlockIdempotent_b₁.characterHeight_add_eq_degreeValuation (p := 2) hχ
  rwa [← coe_centerMapRingHom, hb.blockDefect_eq_zero_iff.2 isDefectGroup_b₁_bot,
    PrincipalBlockDefectExamples.factorization_card_two, Nat.sub_zero, coe_centerMapRingHom] at h

/-- **Check: a block without characters of height zero over a field that does not split the
group.** The block `(2 - r - r²)/3` of `ℤ₂[C₃]` (here `u = 1/3`) has no character of height zero
over `ℚ₂`. -/
theorem heightZeroCharacters_smul_two_sub_r_sub_r_sq_eq_empty {u : ℤ_[2]} (hu : 3 * u = 1)
    (hb : IsBlockIdempotent (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2))))) :
    heightZeroCharacters ℚ_[2] 2 (residue ℤ_[2])
      (toCenter (u • (2 - of ℤ_[2] C₃ r - of ℤ_[2] C₃ (r ^ 2))) : MonoidAlgebra ℤ_[2] C₃) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun χ hχ ↦ ?_
  obtain ⟨hχb, h0⟩ := mem_heightZeroCharacters_iff.1 hχ
  have hbk := (isBlockIdempotent_centerMapRingHom_iff (IsLocalRing.maximalIdeal ℤ_[2])
    IsLocalRing.residue_surjective IsLocalRing.ker_residue hb.isIdempotentElem).2 hb
  obtain ⟨D, hD⟩ := hbk.exists_isDefectGroup 2
  obtain ⟨n, ρ, hρ, rfl, -⟩ := mem_blockCharacters_iff.1 hχb
  have hcard : (Nat.card C₃).factorization 2 = 0 := by
    rw [show Nat.card C₃ = 3 by simp]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hindex : D.index.factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd fun h ↦ ?_
    have := h.trans D.index_dvd_card
    rw [show Nat.card C₃ = 3 by simp] at this
    omega
  rw [hb.characterHeight_eq_zero_iff_degreeValuation_eq hχb, hcard, Nat.zero_sub,
    degreeValuation_character] at h0
  exact not_exists_mem_blockCharacters_factorization_eq hu hD
    ⟨_, hχb, _, ρ.char_one, h0.trans hindex.symm⟩

end TauCeti.Examples.HeightDefect
