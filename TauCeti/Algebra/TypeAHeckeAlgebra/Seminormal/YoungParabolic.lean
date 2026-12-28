/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# Young parabolic generators on the row-reading seminormal vector

The generators of the Young subgroup of a partition act by the index character on the
row-reading vector of its split seminormal block.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition)
open StandardYoungTableau (rowSuperstandard)

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- **The row-reading vector.** In the seminormal module of a partition `p`, every generator of
the Young parabolic subgroup of `p` acts on the vector of the row-reading tableau by `q`: the two
labels it exchanges lie next to each other in a row, at axial distance `1`. -/
theorem seminormalBlockRep_T_single_rowSuperstandard
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition)
    {i : Fin (n - 1)} (hi : i ∈ youngParabolicSet p) :
    seminormalBlockRep hn p (T q i) (Pi.single (rowSuperstandard (ofPartition p)) 1) =
      (q : K) • Pi.single (rowSuperstandard (ofPartition p)) 1 := by
  rw [seminormalBlockRep_apply_eq_seminormalRep, cast_T]
  refine seminormalRep_T_single_of_mem_levelParabolicSet_rowIndex _ ?_
  rw [YoungDiagram.levelParabolicSet_rowIndex_rowSuperstandard,
    mem_youngParabolicSet_iff_forall_ne, shapePartition_ofPartition_parts]
  simpa only [Fin.val_cast] using (mem_youngParabolicSet_iff_forall_ne p i).mp hi

end TauCeti.TypeAHeckeAlgebra
