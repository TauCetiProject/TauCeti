/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.RowStandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Young.StandardTableau.Order

/-!
# Separation of standard tableaux by transformed contents and by row counts

A function on integer contents which separates the addable cells of every smaller Young
diagram also separates standard tableaux, including tableaux of different shapes. This gives a
combinatorial criterion for distinguishing simultaneous tableau eigenvalues.

The row counts of a row-standard tableau (`TauCeti.YoungTableau.rowCount`), which define the
dominance order on tabloids, also determine the tableau together with its shape
(`TauCeti.RowStandardTableau.sigma_rowCount_injective`). In particular this holds for standard
tableaux (`TauCeti.StandardYoungTableau.sigma_rowCount_injective`), which are also determined by the
row counts of their transposes (`TauCeti.StandardYoungTableau.sigma_rowCount_transpose_injective`).
Hence dominance is antisymmetric on row-standard tableaux even across shapes.

## References

* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*,
  Selecta Math. (N.S.) 2 (1996), 581–605, §5, DOI: 10.1007/BF02433451, for reconstruction
  from ordinary contents along the Young graph. The criterion here allows transformed contents.
-/

public section

namespace TauCeti

open YoungTableau

namespace StandardYoungTableau

variable {n : ℕ}

/-- Equal transformed contents up to a cutoff determine the cells carrying those labels,
even in tableaux of different sizes. The transformation must separate the addable cells
of every diagram smaller than the cutoff. -/
theorem cell_eq_of_comp_labelContent_eq_prefix {A : Type*} (f : ℤ → A)
    (hf : ∀ κ : YoungDiagram, κ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable κ c})
    {μ ν : YoungDiagram} (T : StandardYoungTableau μ) (U : StandardYoungTableau ν)
    (hμ : n ≤ μ.card) (hν : n ≤ ν.card)
    (hTU : ∀ i : Fin n,
      f (labelContent T.toTableau (i.castLE hμ)) =
        f (labelContent U.toTableau (i.castLE hν))) (i : Fin n) :
    (rowIndex T.toTableau (i.castLE hμ), colIndex T.toTableau (i.castLE hμ)) =
      (rowIndex U.toTableau (i.castLE hν), colIndex U.toTableau (i.castLE hν)) := by
  have hmem {κ : YoungDiagram} (V : StandardYoungTableau κ) (hκ : n ≤ κ.card)
      (i : Fin n) (c : ℕ × ℕ) :
      c ∈ V.initialDiagram (i.castLE hκ) ↔ ∃ j : Fin n, j < i ∧
        (rowIndex V.toTableau (j.castLE hκ), colIndex V.toTableau (j.castLE hκ)) = c := by
    rw [mem_initialDiagram]
    constructor
    · rintro ⟨j, hj, hc⟩
      let k : Fin n := ⟨j.val, (Fin.lt_def.mp hj).trans i.isLt⟩
      have hk : k.castLE hκ = j := Fin.ext rfl
      refine ⟨k, ?_, ?_⟩
      · simpa only [Fin.lt_def, Fin.val_castLE] using hj
      · simpa only [hk] using hc
    · rintro ⟨j, hj, hc⟩
      exact ⟨j.castLE hκ, by simpa only [Fin.lt_def, Fin.val_castLE] using hj, hc⟩
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hprefix : T.initialDiagram (i.castLE hμ) = U.initialDiagram (i.castLE hν) := by
      apply SetLike.ext
      intro c
      rw [hmem T hμ, hmem U hν]
      exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [ih j hj]
    exact hf _ (by simpa only [card_initialDiagram, Fin.val_castLE] using i.isLt)
      (T.isAddable_initialDiagram _) (hprefix ▸ U.isAddable_initialDiagram _)
      (by simpa only [YoungDiagram.cellContent_mk, labelContent_eq_colIndex_sub_rowIndex]
        using hTU i)

/-- Transformed label contents determine a standard tableau and its partition shape whenever
the transformation separates the addable cells of every diagram of smaller cardinality. -/
theorem sigma_comp_labelContent_injective_of_injOn_addables {A : Type*} (f : ℤ → A)
    (hf : ∀ μ : YoungDiagram, μ.card < n →
      Set.InjOn (fun c ↦ f (YoungDiagram.cellContent c)) {c | YoungDiagram.IsAddable μ c}) :
    Function.Injective (fun T : (Σ μ : n.Partition,
        StandardYoungTableau (YoungDiagram.ofPartition μ)) => fun i : Fin n =>
      f (labelContent T.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition T.1).symm i))) := by
  rintro ⟨p, T⟩ ⟨q, U⟩ hTU
  let cell (r : n.Partition) (V : StandardYoungTableau (YoungDiagram.ofPartition r))
      (i : Fin n) :=
    let j := Fin.cast (YoungDiagram.card_ofPartition r).symm i
    (rowIndex V.toTableau j, colIndex V.toTableau j)
  have hcell (i : Fin n) : cell p T i = cell q U i := by
    simpa only [cell, Fin.castLE_of_eq (YoungDiagram.card_ofPartition p).symm,
      Fin.castLE_of_eq (YoungDiagram.card_ofPartition q).symm] using
      cell_eq_of_comp_labelContent_eq_prefix f hf T U
        (YoungDiagram.card_ofPartition p).symm.le (YoungDiagram.card_ofPartition q).symm.le
        (fun j ↦ by
          simpa only [Fin.castLE_of_eq (YoungDiagram.card_ofPartition p).symm,
            Fin.castLE_of_eq (YoungDiagram.card_ofPartition q).symm] using congrFun hTU j) i
  have hmem {r : n.Partition} (V : StandardYoungTableau (YoungDiagram.ofPartition r))
      (c : ℕ × ℕ) : c ∈ YoungDiagram.ofPartition r ↔ ∃ i, cell r V i = c := by
    constructor
    · rcases c with ⟨a, b⟩
      intro hc
      obtain ⟨i, ha, hb⟩ := exists_rowIndex_colIndex V.toTableau hc
      exact ⟨Fin.cast (YoungDiagram.card_ofPartition r) i, by
        simpa only [cell, Fin.cast_cast, Fin.cast_refl, id_eq] using Prod.ext ha hb⟩
    · rintro ⟨i, rfl⟩
      exact rowIndex_colIndex_mem V.toTableau _
  have hpq : p = q := YoungDiagram.ofPartition_injective (SetLike.ext fun c => by
    simp only [hmem T c, hmem U c, hcell])
  subst q
  congr 1
  apply toTableau_injective
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro i
  apply Subtype.ext
  simpa only [cell, Fin.cast_cast, Fin.cast_refl, id_eq, rowIndex_def, colIndex_def, Prod.mk.eta]
    using hcell (Fin.cast (YoungDiagram.card_ofPartition p) i)

end StandardYoungTableau

/-- **The row counts determine a row-standard tableau and its shape.** Counting all the labels in
the first rows gives the row lengths of the shape, and then the counts give the row of each
label. -/
theorem RowStandardTableau.sigma_rowCount_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, RowStandardTableau μ =>
      rowCount T.2.toTableau := by
  rintro ⟨μ, T⟩ ⟨ν, U⟩ h
  replace h (m i : ℕ) : rowCount T.toTableau m i = rowCount U.toTableau m i :=
    congrFun₂ h m i
  -- Once the cutoff exceeds every label, the row counts are the partial sums of the row lengths.
  have hsum {κ : YoungDiagram} (V : YoungTableau κ) {m : ℕ} (hm : κ.card ≤ m) (i : ℕ) :
      rowCount V m i = (κ.rowLens.take (i + 1)).sum := by
    simp only [rowCount_def, ← card_filter_rowIndex_lt V, Nat.lt_succ_iff,
      fun k : Fin κ.card => k.isLt.trans_le hm, true_and]
  have htake (i : ℕ) : (μ.rowLens.take i).sum = (ν.rowLens.take i).sum := by
    cases i with
    | zero => simp
    | succ i => rw [← hsum T.toTableau (le_max_left _ ν.card),
        ← hsum U.toTableau (le_max_right μ.card _), h]
  obtain rfl : μ = ν := YoungDiagram.rowLen_injective <| funext fun i => by
    have := htake (i + 1)
    rwa [YoungDiagram.sum_take_succ_rowLens, YoungDiagram.sum_take_succ_rowLens, htake i,
      Nat.add_left_cancel_iff] at this
  obtain rfl : T = U :=
    rowIndex_injective (rowIndex_eq_of_rowCount_eq fun m _ i _ => h m i)
  rfl

namespace StandardYoungTableau

/-- **The row counts determine a standard tableau and its shape.** -/
theorem sigma_rowCount_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, StandardYoungTableau μ =>
      rowCount T.2.toTableau := by
  simpa only [Function.comp_def, Sigma.map, id_eq, toRowStandard_toTableau] using
    RowStandardTableau.sigma_rowCount_injective.comp
      (Function.injective_id.sigma_map fun _ => toRowStandard_injective)

/-- **The row counts of the transpose determine a standard tableau and its shape.** -/
theorem sigma_rowCount_transpose_injective :
    Function.Injective fun T : Σ μ : YoungDiagram, StandardYoungTableau μ =>
      rowCount T.2.transpose.toTableau := by
  simpa only [Function.comp_def, Sigma.map, transposeEquiv_apply] using
    sigma_rowCount_injective.comp
      ((Function.Involutive.injective YoungDiagram.transpose_transpose).sigma_map
        fun μ => (transposeEquiv μ).injective)

end StandardYoungTableau

end TauCeti
