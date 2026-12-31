/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Rado.Sufficiency
public import TauCeti.LinearAlgebra.Matrix.Echelon.Span

/-!
# Deciding partition regularity of rational systems

Rado's theorem (`Matrix.isPartitionRegular_iff_columnsCondition`) turns a statement about
all finite colourings of the positive integers into a test on a single rational matrix.
By `Matrix.columnsCondition_iff_exists_le_card` it suffices to enumerate the assignments of
columns to at most as many blocks as there are columns. For each block,
`Submodule.decidableMemSpan` tests its sum against the span of the earlier columns by
Gauss–Jordan elimination. The search is exhaustive and intended for small systems.

For proofs by `decide +kernel`, also use
`import all TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce` so the kernel can unfold the
elimination algorithm. See `TauCeti.Examples.Combinatorics.Ramsey.Rado` for both outcomes.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Decide Rado's columns condition by a finite search over ordered partitions. -/
instance decidableColumnsCondition (A : Matrix ι κ ℚ) : Decidable A.ColumnsCondition :=
  -- Enumerate assignments on `Fin` so the original column type needs no decidable equality.
  (Fintype.truncFinBijection κ).recOnSubsingleton fun e ↦
    decidable_of_iff _ <| (A.submatrix id e.val).columnsCondition_iff_exists_le_card.symm.trans
      (A.columnsCondition_submatrix_equiv_iff (Equiv.ofBijective e.val e.property))

/-- Decide partition regularity of a finite rational system by Rado's theorem. -/
instance decidableIsPartitionRegular (A : Matrix ι κ ℚ) : Decidable A.IsPartitionRegular :=
  decidable_of_iff' _ A.isPartitionRegular_iff_columnsCondition

end Matrix
