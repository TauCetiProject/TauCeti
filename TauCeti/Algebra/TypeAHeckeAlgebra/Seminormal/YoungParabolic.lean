/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic
import TauCeti.RepresentationTheory.Symmetric.TableauSubgroupConjugacy

/-!
# Young parabolic generators on the row-reading seminormal vector

The generators of the Young subgroup of a partition act by the index character on the
row-reading vector of its split seminormal block.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungDiagram (ofPartition card_ofPartition)
open StandardYoungTableau (rowSuperstandard)

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}

/-- The block of a label for two partitions with the same parts, read through an equality of
their sizes. -/
private theorem val_youngBlock_cast {m n : ℕ} (h : m = n) {p : m.Partition} {p' : n.Partition}
    (hp : p.parts = p'.parts) (k : Fin m) :
    (youngBlock p' (Fin.cast h k) : ℕ) = youngBlock p k := by
  subst h
  obtain rfl := Nat.Partition.ext hp
  rfl

/-- **The row-reading vector.** In the seminormal module of a partition `p`, every generator of
the Young parabolic subgroup of `p` acts on the vector of the row-reading tableau by `q`: the two
labels it exchanges lie next to each other in a row, at axial distance `1`. -/
theorem seminormalBlockRep_T_single_rowSuperstandard
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0) (p : n.Partition)
    {i : Fin (n - 1)} (hi : i ∈ youngParabolicSet p) :
    seminormalBlockRep hn p (T q i) (Pi.single (rowSuperstandard (ofPartition p)) 1) =
      (q : K) • Pi.single (rowSuperstandard (ofPartition p)) 1 := by
  have hcard : (ofPartition p).card = n := card_ofPartition p
  have hk : (i : ℕ) + 1 < (ofPartition p).card := by
    have := i.isLt
    omega
  -- The labels `i` and `i + 1` lie in one row of the row-reading tableau.
  have hrow : YoungTableau.rowIndex (rowSuperstandard (ofPartition p)).toTableau ⟨i + 1, hk⟩ =
      YoungTableau.rowIndex (rowSuperstandard (ofPartition p)).toTableau ⟨i, by omega⟩ := by
    have h1 : Fin.cast hcard ⟨i + 1, hk⟩ = BraidGroup.strandSucc i := Fin.ext (by simp)
    have h2 : Fin.cast hcard ⟨i, by omega⟩ = BraidGroup.strand i := Fin.ext (by simp)
    rw [YoungTableau.rowIndex_rowSuperstandard, YoungTableau.rowIndex_rowSuperstandard,
      ← val_youngBlock_cast hcard (shapePartition_ofPartition_parts p),
      ← val_youngBlock_cast hcard (shapePartition_ofPartition_parts p), h1, h2]
    exact congrArg Fin.val ((mem_youngParabolicSet_iff p i).mp hi).symm
  have hax := (StandardYoungTableau.axialDistance_eq_one_iff _ (i : ℕ) hk).mpr hrow
  rw [seminormalBlockRep_apply_eq_seminormalRep, cast_T,
    seminormalRep_T_single_of_abs_eq_one _ _ (by simp only [Fin.val_cast, hax, abs_one])]
  simp only [Fin.val_cast, hax, seminormalDiag_one, Units.val_inv_eq_inv_val]
  rw [inv_mul_eq_div, pow_two, mul_div_cancel_left₀ _ q.ne_zero]

end TauCeti.TypeAHeckeAlgebra
