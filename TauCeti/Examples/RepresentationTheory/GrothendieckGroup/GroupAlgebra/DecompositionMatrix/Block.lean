/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.DefectZero.Ordinary
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Block
import TauCeti.RepresentationTheory.CharacterTable.Automorphism

/-!
# Block diagonal form of the decomposition matrix of `S₃` at `p = 2`

Over `ℤ₂` the group `S₃` has the two blocks `b₀ = (1 + ρ + ρ²)/3` and `b₁ = (2 - ρ - ρ²)/3`, for `ρ`
a `3`-cycle. The trivial character lies in `b₀` and the standard character in `b₁`, so no simple
module over the residue field is a composition factor of the reductions of both: the rows of the
decomposition matrix at the trivial and at the standard lattice have disjoint supports. This is the
shape of `D = [[1,0],[1,0],[0,1]]`. At `p = 3`, where there is one block, the two rows are `(1, 0)`
and `(1, 1)`, and their supports meet.
-/

public section

open CategoryTheory _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples
  TauCeti.BlockCharactersExamples
open _root_.IsLocalRing (ResidueField)

namespace TauCeti.Examples.DecompositionMatrixBlock

open DefectZeroOrdinary

/-- The extension to `ℚ₂` of the standard lattice over `ℤ₂` affords the standard character. -/
theorem character_baseChange_standardRepresentation :
    ((standardRepresentation ℤ_[2] (Fin 3)).baseChange ℚ_[2]).character =
      (standardRepresentation ℚ_[2] (Fin 3)).character := by
  ext g
  have h : ((standardRepresentation ℤ_[2] (Fin 3)).baseChange ℚ_[2]).character g =
      algebraMap ℤ_[2] ℚ_[2] ((standardRepresentation ℤ_[2] (Fin 3)).character g) := by
    rw [Representation.character, Representation.baseChange_apply, LinearMap.trace_baseChange,
      Representation.character]
  rw [h, char_standardRepresentation_fin_three, char_standardRepresentation_fin_three]
  split_ifs
  exacts [map_ofNat _ 2, map_zero _, by rw [map_neg, map_one]]

/-- The extension to `ℚ₂` of the trivial lattice over `ℤ₂` affords the trivial character. -/
theorem character_baseChange_trivial :
    ((Representation.trivial ℤ_[2] S₃ ℤ_[2]).baseChange ℚ_[2]).character = fun _ ↦ 1 := by
  ext g
  rw [Representation.character, Representation.baseChange_apply, LinearMap.trace_baseChange]
  simp [Representation.isTrivial_def]

/-- **Check.** No simple module over the residue field of `ℤ₂` has nonzero decomposition numbers at
both the trivial and the standard lattice of `S₃`, since these lie in different blocks. -/
theorem decompositionMatrix_trivial_eq_zero_or_standard_eq_zero
    (X : FDRep (ResidueField ℤ_[2]) S₃) [Simple X] :
    decompositionMatrix (fun _ : Unit ↦ Representation.trivial ℤ_[2] S₃ ℤ_[2])
        (fun _ : Unit ↦ Representation.asModule X.ρ) () () = 0 ∨
      decompositionMatrix (fun _ : Unit ↦ standardRepresentation ℤ_[2] (Fin 3))
        (fun _ : Unit ↦ Representation.asModule X.ρ) () () = 0 := by
  by_contra! h
  have hb : IsBlockIdempotent (b₀ ℤ_[2]) :=
    isBlockIdempotent_smulRotationSumS₃ (mul_invOf_self 3)
  have : ((Representation.trivial ℤ_[2] S₃ ℤ_[2]).baseChange ℚ_[2]).IsIrreducible :=
    (Representation.isAbsolutelyIrreducible_of_finrank_eq_one _ (by simp)).isIrreducible
  have : ((standardRepresentation ℤ_[2] (Fin 3)).baseChange ℚ_[2]).IsIrreducible :=
    Representation.isIrreducible_of_character_comp_mem_irreducibleCharacters _ (MonoidHom.id _) <|
      by simpa [character_baseChange_standardRepresentation] using
        character_standard_mem_irreducibleCharacters
  refine character_standard_notMem_blockCharacters_b₀ (O := ℤ_[2]) (K := ℚ_[2]) ?_
  rw [← character_baseChange_standardRepresentation]
  exact (character_mem_blockCharacters_iff_of_decompositionMatrix_ne_zero (K := ℚ_[2])
    (X := fun _ : Unit ↦ X) h.2 hb).2 <|
      (character_mem_blockCharacters_iff_of_decompositionMatrix_ne_zero (K := ℚ_[2])
        (X := fun _ : Unit ↦ X) h.1 hb).1 <| by
          rw [character_baseChange_trivial]
          exact one_mem_blockCharacters_b₀

end TauCeti.Examples.DecompositionMatrixBlock
