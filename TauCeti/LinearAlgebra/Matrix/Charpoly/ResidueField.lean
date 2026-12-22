/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
-- Non-public: proof-only imports for finite-field extensions, primitive elements,
-- left-multiplication charpolys, and surjectivity of the residue map.
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Matrices with irreducible residual characteristic polynomial

Over any commutative local ring `R` with finite residue field, for every positive dimension `N`
there exists an `N × N` matrix over `R` whose reduction to `IsLocalRing.ResidueField R` has
irreducible characteristic polynomial (`Matrix.exists_irreducible_charpoly_residue`).

## Provenance

Adapts `New.Variety.exists_irreducible_charpoly_residue` from
`src/Lib/GaloisRep/Main/CuspidalTypes.lean` in `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from rings of integers of local fields to arbitrary
commutative local rings with finite residue field.
-/

public section

namespace Matrix

/-- Over any commutative local ring with finite residue field, for every `N ≥ 1` there exists an
`N × N` matrix whose reduction to the residue field has irreducible characteristic polynomial. -/
theorem exists_irreducible_charpoly_residue {R : Type*} [CommRing R] [IsLocalRing R]
    [Finite (IsLocalRing.ResidueField R)] (N : ℕ) [NeZero N] :
    ∃ b : Matrix (Fin N) (Fin N) R, Irreducible (b.map (IsLocalRing.residue R)).charpoly := by
  have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have : Fact (ringChar (IsLocalRing.ResidueField R)).Prime :=
    ⟨CharP.prime_ringChar (IsLocalRing.ResidueField R)⟩
  let pb : PowerBasis (IsLocalRing.ResidueField R)
      (FiniteField.Extension (IsLocalRing.ResidueField R)
        (ringChar (IsLocalRing.ResidueField R)) N) :=
    Field.powerBasisOfFiniteOfSeparable _ _
  have hdim : pb.dim = N := pb.finrank.symm.trans (FiniteField.finrank_extension ..)
  rw [← hdim]
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin pb.dim) (Fin pb.dim) R,
      b.map (IsLocalRing.residue R) = Algebra.leftMulMatrix pb.basis pb.gen :=
    IsLocalRing.residue_surjective.comp_left.comp_left _
  refine ⟨b, ?_⟩
  rw [hb, charpoly_leftMulMatrix pb]
  exact minpoly.irreducible pb.isIntegral_gen

end Matrix
