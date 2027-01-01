/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectGroup.Principal
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Ordinary
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.RepresentationTheory.Symmetric.Standard.Endomorphism

/-!
# The ordinary character of the defect-zero block of `S₃` at `p = 2`

The Check of the character-degree criterion for defect zero on `S₃ = Equiv.Perm (Fin 3)` over
`ℤ₂`, with `ρ` a `3`-cycle. The block `b₁ = (2 - ρ - ρ²)/3` of `ℤ₂[S₃]`, the lift of the block
`ρ + ρ²` of `𝔽₂[S₃]`, contains the standard representation over `ℚ₂`, of degree `2`, and
`|S₃|₂ = 2 ∣ 2`: the block has defect group `1`, and the standard representation is its only
irreducible representation over `ℚ₂`. The block `b₀ = (1 + ρ + ρ²)/3`, the lift of `1 + ρ + ρ²`,
contains the trivial representation, of degree `1`, and `2 ∤ 1`: its defect groups are nontrivial.
-/

public section

open _root_.MonoidAlgebra Module TauCeti.GroupAlgebraBlockExamples TauCeti.BlockCharactersExamples
open _root_.IsLocalRing (ResidueField residue)

namespace TauCeti.Examples.DefectZeroOrdinary

/-- `|S₃|₂ = 2`. -/
theorem ordProj_card_S₃ : ordProj[2] (Nat.card S₃) = 2 := by
  rw [PrincipalBlockDefectExamples.factorization_card_two, pow_one]

/-- The standard representation of `S₃` over `ℚ₂` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_standardRepresentation_fin_three :
    (standardRepresentation ℚ_[2] (Fin 3)).IsAbsolutelyIrreducible :=
  (isIrreducible_standardRepresentation_fin_three
    (by norm_num)).isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
      (algebraMap_intertwiningMap_standardRepresentation_bijective (α := Fin 3)).2

/-- `3` is invertible in `ℤ₂`, so that the idempotents `b₀` and `b₁` of `ℤ₂[S₃]` are defined. -/
noncomputable instance instInvertibleThreePadicIntTwo : Invertible (3 : ℤ_[2]) :=
  (isUnit_iff_exists_inv.2 exists_three_mul_eq_one_padicInt_two).invertible

/-- `b₁ = (2 - ρ - ρ²)/3` acts nontrivially on the standard representation. -/
theorem asAlgebraHom_b₁_standardRepresentation_ne_zero :
    (standardRepresentation ℚ_[2] (Fin 3)).asAlgebraHom
      (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (b₁ ℤ_[2])) ≠ 0 :=
  have := isAbsolutelyIrreducible_standardRepresentation_fin_three.isIrreducible
  asAlgebraHom_ne_zero_of_character_mem_blockCharacters character_standard_mem_blockCharacters_b₁

/-- `b₁ = (2 - ρ - ρ²)/3` is a block idempotent of `ℤ₂[S₃]`. -/
theorem isBlockIdempotent_b₁ : IsBlockIdempotent (b₁ ℤ_[2]) :=
  isBlockIdempotent_one_sub_smulRotationSumS₃ (mul_invOf_self 3)

/-- **Check.** The block `b₁ = (2 - ρ - ρ²)/3` of `ℤ₂[S₃]` has defect group `1`, since it contains
the standard representation, whose degree `2` is divisible by `|S₃|₂ = 2`. -/
theorem isDefectGroup_b₁_bot :
    IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (b₁ ℤ_[2]) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  rw [isBlockIdempotent_b₁
      |>.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
        isAbsolutelyIrreducible_standardRepresentation_fin_three
        asAlgebraHom_b₁_standardRepresentation_ne_zero,
    ordProj_card_S₃, finrank_augmentationSubrepresentation, Fintype.card_fin]

/-- **Check.** The standard representation is the only irreducible representation over `ℚ₂` in the
block `b₁ = (2 - ρ - ρ²)/3`. -/
theorem nonempty_equiv_standardRepresentation {W : Type*} [AddCommGroup W] [Module ℚ_[2] W]
    {ψ : Representation ℚ_[2] S₃ W} (hψ : ψ.IsIrreducible)
    (h : ψ.asAlgebraHom (centerMapRingHom S₃ (algebraMap ℤ_[2] ℚ_[2]) (b₁ ℤ_[2])) ≠ 0) :
    Nonempty (ψ.Equiv (standardRepresentation ℚ_[2] (Fin 3))) :=
  IsBlockIdempotent.nonempty_equiv_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot
    isBlockIdempotent_b₁ isAbsolutelyIrreducible_standardRepresentation_fin_three
    asAlgebraHom_b₁_standardRepresentation_ne_zero isDefectGroup_b₁_bot hψ h

/-- **Check.** The standard character is the only character over `ℚ₂` of the block
`b₁ = (2 - ρ - ρ²)/3`. -/
theorem blockCharacters_b₁_eq_singleton :
    blockCharacters ℚ_[2] (b₁ ℤ_[2] : MonoidAlgebra ℤ_[2] S₃) =
      {(standardRepresentation ℚ_[2] (Fin 3)).character} :=
  IsBlockIdempotent.blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank
    (p := 2) isBlockIdempotent_b₁ isAbsolutelyIrreducible_standardRepresentation_fin_three
    asAlgebraHom_b₁_standardRepresentation_ne_zero
    (by rw [ordProj_card_S₃, finrank_augmentationSubrepresentation, Fintype.card_fin])

/-- **Check.** The trivial subgroup is not a defect group of the block `b₀ = (1 + ρ + ρ²)/3` of
`ℤ₂[S₃]`, since it contains the trivial representation, whose degree `1` is not divisible by
`|S₃|₂ = 2`. -/
theorem not_isDefectGroup_b₀_bot :
    ¬ IsDefectGroup (ResidueField ℤ_[2]) 2
      (centerMapRingHom S₃ (residue ℤ_[2]) (b₀ ℤ_[2]) :
        MonoidAlgebra (ResidueField ℤ_[2]) S₃) ⊥ := by
  have hb : IsBlockIdempotent (b₀ ℤ_[2]) :=
    isBlockIdempotent_smulRotationSumS₃ (mul_invOf_self 3)
  have htriv := Representation.isAbsolutelyIrreducible_of_finrank_eq_one
    (Representation.trivial ℚ_[2] S₃ ℚ_[2]) (finrank_self _)
  have := htriv.isIrreducible
  have hchar : (Representation.trivial ℚ_[2] S₃ ℚ_[2]).character = fun _ ↦ 1 := by
    ext
    simp [Representation.character, Representation.isTrivial_def]
  rw [hb.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      htriv (asAlgebraHom_ne_zero_of_character_mem_blockCharacters
        (by rw [hchar]; exact one_mem_blockCharacters_b₀)),
    ordProj_card_S₃, finrank_self]
  decide

end TauCeti.Examples.DefectZeroOrdinary
