/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Scale
public import TauCeti.Combinatorics.Young.HookLength.Jack
import TauCeti.Combinatorics.Young.Partitions

/-!
# Hook lengths of a partition with every part multiplied

Multiplying every part of a partition `ν` by `m ≠ 0` (`Nat.Partition.scale`) stretches each row of
its Young diagram by the factor `m`: the cell `(i, j)` of the stretched diagram lies over the cell
`(i, j / m)` of the diagram of `ν`. Each cell `s` of `ν`, with arm length `a(s)` and leg length
`l(s)`, thus becomes a block of `m` consecutive cells in its row, whose hook lengths are
`m a(s) + l(s) + r` for `r = 1, …, m`. Hence the product of the hook lengths of the diagram of
`m ν` is

`∏_{s ∈ ν} ∏_{r = 1}^{m} (m a(s) + l(s) + r)`.

For `m = 2` the two factors of each cell are Stanley's lower and upper hook lengths
`2 a(s) + l(s) + 1` and `2 (a(s) + 1) + l(s)` at the parameter `α = 2`, so the product of the hook
lengths of `2ν` is `c_ν(2) c'_ν(2)`. Combined with the hook-length formula, this computes the
dimension of the Specht module `S^{2ν}`, which governs the norm of the zonal symmetric function
attached to `ν`.

## Main results

* `YoungDiagram.ofPartition_scale_zero`: for `m = 0` the diagram is empty.
* `YoungDiagram.mem_ofPartition_scale`: the cell `(i, j)` lies in the diagram of `m ν` exactly
  when `(i, j / m)` lies in the diagram of `ν`; `YoungDiagram.rowLen_ofPartition_scale` and
  `YoungDiagram.colLen_ofPartition_scale` give the row and column lengths.
* `YoungDiagram.hookLength_ofPartition_scale`: the hook length of the cell `(i, m j + t)` of the
  diagram of `m ν` is `m a + l + (m - t)`, for `a` and `l` the arm and leg lengths of `(i, j)` in
  the diagram of `ν`.
* `YoungDiagram.prod_hookLength_ofPartition_scale`: the product of the hook lengths of `m ν`.
* `YoungDiagram.prod_hookLength_ofPartition_scale_two`: the product of the hook lengths of `2ν` is
  `c_ν(2) c'_ν(2)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.2, pp. 406–408, where the product `h(2λ)` of the hook lengths of `2λ` is the
  norm of the zonal polynomial of `λ`; Chapter VI, §10, for `c_λ(α)` and `c'_λ(α)`.
-/

public section

open Finset

namespace YoungDiagram

variable {m n : ℕ}

/-- Multiplying every part by `0` gives the empty partition, whose diagram is empty. -/
@[simp]
theorem ofPartition_scale_zero (ν : n.Partition) : ofPartition (ν.scale 0) = ⊥ :=
  YoungDiagram.ext ((card_eq_zero.1 ((card_ofPartition _).trans (zero_mul n))).trans cells_bot.symm)

/-- **The columns of the diagram of a partition with every part multiplied by `m ≠ 0`**: column `j`
of the diagram of `m ν` is as long as column `j / m` of the diagram of `ν`. -/
theorem colLen_ofPartition_scale (hm : m ≠ 0) (ν : n.Partition) (j : ℕ) :
    (ofPartition (ν.scale m)).colLen j = (ofPartition ν).colLen (j / m) := by
  rw [colLen_ofPartition, colLen_ofPartition, Nat.Partition.parts_scale hm, Multiset.filter_map,
    Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ by
    simp [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm), mul_comm]

/-- **The cells of the diagram of a partition with every part multiplied by `m ≠ 0`**: `(i, j)` is
a cell of the diagram of `m ν` exactly when `(i, j / m)` is a cell of the diagram of `ν`. -/
theorem mem_ofPartition_scale (hm : m ≠ 0) (ν : n.Partition) {i j : ℕ} :
    (i, j) ∈ ofPartition (ν.scale m) ↔ (i, j / m) ∈ ofPartition ν := by
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen, colLen_ofPartition_scale hm]

/-- **The rows of the diagram of a partition with every part multiplied by `m`**: row `i` of the
diagram of `m ν` is `m` times as long as row `i` of the diagram of `ν`. -/
theorem rowLen_ofPartition_scale (m : ℕ) (ν : n.Partition) (i : ℕ) :
    (ofPartition (ν.scale m)).rowLen i = m * (ofPartition ν).rowLen i := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [ofPartition_scale_zero, rowLen_bot, zero_mul]
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_ofPartition_scale hm, mem_iff_lt_rowLen,
    Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm), mul_comm]

/-- **The hook lengths of a partition with every part multiplied by `m`.** If `(i, j)` is a cell of
the diagram of `ν`, with arm length `a` and leg length `l`, and `t < m`, then the hook length of the
cell `(i, m j + t)` of the diagram of `m ν` is `m a + l + (m - t)`. -/
theorem hookLength_ofPartition_scale (ν : n.Partition) {i j t : ℕ} (hij : (i, j) ∈ ofPartition ν)
    (ht : t < m) :
    hookLength (ofPartition (ν.scale m)) (i, m * j + t) =
      m * armLength (ofPartition ν) (i, j) + legLength (ofPartition ν) (i, j) + (m - t) := by
  have hm : m ≠ 0 := (t.zero_le.trans_lt ht).ne'
  have hdiv : (m * j + t) / m = j := by
    rw [Nat.mul_add_div (Nat.pos_of_ne_zero hm), Nat.div_eq_of_lt ht, add_zero]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt (mem_iff_lt_rowLen.1 hij)
  have harm : armLength (ofPartition ν) (i, j) = a := by
    rw [armLength_def, ha]
    omega
  rw [harm, hookLength_def, armLength_def, legLength_def, legLength_def,
    rowLen_ofPartition_scale, colLen_ofPartition_scale hm, ha]
  dsimp only
  rw [hdiv, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  generalize m * j = x
  generalize m * a = y
  omega

/-- **The product of the hook lengths of a partition with every part multiplied by `m`**: it is
`∏_{s ∈ ν} ∏_{r = 1}^{m} (m a(s) + l(s) + r)`, for `a(s)` and `l(s)` the arm and leg lengths of the
cell `s` of the diagram of `ν`. For `m = 0` both sides are `1`. -/
theorem prod_hookLength_ofPartition_scale (m : ℕ) (ν : n.Partition) :
    ∏ c ∈ (ofPartition (ν.scale m)).cells, hookLength (ofPartition (ν.scale m)) c =
      ∏ c ∈ (ofPartition ν).cells, ∏ r ∈ range m,
        (m * armLength (ofPartition ν) c + legLength (ofPartition ν) c + r + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' := Nat.pos_of_ne_zero hm
  -- Reverse the inner product, so that its factor at `t` is the hook length of `(i, m j + t)`.
  simp_rw [← prod_range_reflect (fun r ↦ m * _ + _ + r + 1) m]
  rw [← prod_product']
  -- The cells of `m ν` are the pairs of a cell `(i, j)` of `ν` and an offset `t < m`, through
  -- `(i, m j + t)`.
  refine (prod_nbij' (fun x ↦ (x.1.1, m * x.1.2 + x.2)) (fun c ↦ ((c.1, c.2 / m), c.2 % m))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨i, j⟩, t⟩ h
    rw [mem_product, mem_cells, mem_range] at h
    rw [mem_cells, mem_ofPartition_scale hm, Nat.mul_add_div hm', Nat.div_eq_of_lt h.2,
      add_zero]
    exact h.1
  · rintro ⟨i, j⟩ h
    rw [mem_cells, mem_ofPartition_scale hm] at h
    rw [mem_product, mem_cells, mem_range]
    exact ⟨h, Nat.mod_lt j hm'⟩
  · rintro ⟨⟨i, j⟩, t⟩ h
    rw [mem_product, mem_range] at h
    simp [Nat.mul_add_div hm', Nat.div_eq_of_lt h.2, Nat.mod_eq_of_lt h.2]
  · rintro ⟨i, j⟩ -
    simp [Nat.div_add_mod]
  · rintro ⟨⟨i, j⟩, t⟩ h
    rw [mem_product, mem_cells, mem_range] at h
    dsimp only
    rw [hookLength_ofPartition_scale ν h.1 h.2]
    omega

/-- **The product of the hook lengths of `2ν` is `c_ν(2) c'_ν(2)`**: doubling every part of a
partition `ν` gives a partition whose hook lengths multiply to
`∏_{s ∈ ν} (2 a(s) + l(s) + 1) (2 a(s) + l(s) + 2)`, the product of Stanley's lower and upper hook
lengths of `ν` at the parameter `α = 2`. -/
theorem prod_hookLength_ofPartition_scale_two (ν : n.Partition) :
    ∏ c ∈ (ofPartition (ν.scale 2)).cells, hookLength (ofPartition (ν.scale 2)) c =
      (ofPartition ν).jackLowerHookProduct 2 * (ofPartition ν).jackUpperHookProduct 2 := by
  rw [prod_hookLength_ofPartition_scale, jackLowerHookProduct_def,
    jackUpperHookProduct_def, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ ↦ ?_
  simp only [prod_range_succ, prod_range_zero, jackLowerHookLength_def, jackUpperHookLength_def,
    Nat.cast_id]
  ring

end YoungDiagram
