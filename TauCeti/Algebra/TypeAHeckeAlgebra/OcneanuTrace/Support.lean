/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Geometric
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
import TauCeti.Combinatorics.Young.HookLength.Basic

/-!
# Row and column support of the discrete Markov traces

Let `Q = q ^ 2` and let `k` be a positive integer. The Ocneanu trace whose native projection
parameter is Wenzl's discrete value `a_k(Q)` (`TauCeti.wenzlParam`) is supported on the partitions
with at most `k` rows, and the one with parameter `a_(-k)(Q)` on the partitions with at most `k`
columns. Precisely, over a field in which the Hecke algebra on `n` strands splits
(`[d]_Q ≠ 0` for `0 < d ≤ n`), the trace vanishes on the whole block of the central Young
idempotent `z_μ` (`TauCeti.TypeAHeckeAlgebra.seminormalCentralIdempotent`) of every partition `μ`
of `n` with more than `k` rows, respectively more than `k` columns.

The proof goes through the geometric atomic models, which realize these two traces as weighted
traces on the word spaces of `k` positive, respectively `k` negative, letters
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq` and
`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`). In the signed checked representation a
generator `T_i` acts on a word with equal letters `b` at the strands `i` and `i + 1` by `q` if `b`
is positive and by `-q⁻¹` if `b` is negative, and otherwise exchanges the two letters up to a
diagonal term. Hence if `x * T_l = a • x` for all the generators between two strands `i < j`,
then `x` kills, up to the factor `a - q` or `a + q⁻¹`, every word with the same letter at `i` and
`j` (`TauCeti.TypeAHeckeAlgebra.smul_signedChecked_single_eq_zero_of_apply_eq`): the repeated
letters are moved next to each other one exchange at a time. By the pigeonhole principle, an
element absorbing the first `m` generators into a scalar distinct from the letter eigenvalues
acts by zero on words in at most `m` letters
(`TauCeti.TypeAHeckeAlgebra.signedChecked_eq_zero_of_card_le`).

On the Hecke side, the path idempotent `e_t` of a standard tableau `t` absorbs `T_i` into `-q⁻¹`
when the labels `i` and `i + 1` lie in one column of `t`, and into `q` when they lie in one row.
The column-superstandard tableau of a shape with more than `k` rows has the labels `0, …, k` in
its first column, so its path idempotent absorbs the first `k` generators into `-q⁻¹` and acts by
zero on the words in `k` positive letters. The other path idempotents of that shape lie in the
two-sided ideal it generates, so the whole block acts by zero, and the weighted trace of the
model vanishes on it. The column statement uses the row-superstandard tableau and negative
letters.

## Main results

All in the namespace `TauCeti.TypeAHeckeAlgebra`:

* `signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_colLen`:
  on positive letters, the central Young idempotent of a shape with more rows than letters acts
  by zero; `signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_rowLen` is the
  statement for negative letters and columns.
* `ocneanuTrace_toInfinite_mul_seminormalCentralIdempotent_eq_zero_of_lt_colLen`:
  the Ocneanu trace with native projection parameter `a_k(Q)` vanishes on the blocks of the
  partitions with more than `k` rows.
* `ocneanuTrace_toInfinite_mul_seminormalCentralIdempotent_eq_zero_of_lt_rowLen`:
  the Ocneanu trace with native projection parameter `a_(-k)(Q)` vanishes on the blocks of the
  partitions with more than `k` columns.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, §3,
  for the support of the discrete Markov traces.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7, for the atomic models.
-/

public section

open Finsupp

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau StandardYoungTableau

/-! ### Young blocks acting by zero on the atomic models -/

section Block

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)
  {ι : Type*} [LinearOrder ι] [Fintype ι] (pos : ι → Prop) [DecidablePred pos]

omit [Fintype ι] in
include hn in
/-- If some path idempotent of the shape `μ` acts by zero in the signed checked representation,
then so does the central Young idempotent of `μ`. -/
private theorem signedChecked_seminormalCentralIdempotent_eq_zero {μ : n.Partition}
    (t : StandardYoungTableau (YoungDiagram.ofPartition μ))
    (ht : signedChecked pos q (seminormalPathIdempotent hn ⟨μ, t⟩) = 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, map_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  obtain ⟨a, b, hab⟩ := exists_mul_seminormalPathIdempotent_mul_eq hn
    (t := ⟨μ, t⟩) (u := ⟨μ, u⟩) rfl
  rw [← hab, map_mul, map_mul, ht, mul_zero, zero_mul]

/-- **Positive letters see at most as many rows as letters.** If every letter is positive and
`q + q⁻¹ ≠ 0`, the central Young idempotent of a partition with more rows than letters acts by
zero in the signed checked representation. -/
theorem signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_colLen
    (hpos : ∀ b, pos b) (hq : (q : K) + ↑q⁻¹ ≠ 0) {μ : n.Partition}
    (hμ : Fintype.card ι < (YoungDiagram.ofPartition μ).colLen 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  have hcard := hμ.trans_le (YoungDiagram.colLen_zero_le_card _)
  rw [YoungDiagram.card_ofPartition] at hcard
  refine signedChecked_seminormalCentralIdempotent_eq_zero hn pos
    (StandardYoungTableau.colSuperstandard _) (signedChecked_eq_zero_of_card_le pos (a := -↑q⁻¹)
      hcard le_rfl (fun l hl ↦ ?_) fun b ↦ mem_nonZeroDivisors_of_ne_zero ?_)
  · refine seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_colIndex hn _ ?_
    rw [mem_levelParabolicSet_iff_mk,
      colIndex_colSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega),
      colIndex_colSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega)]
  · rw [ite_eq_left (hpos b)]
    intro h
    exact hq (by linear_combination -h)

/-- **Negative letters see at most as many columns as letters.** If every letter is negative and
`q + q⁻¹ ≠ 0`, the central Young idempotent of a partition with more columns than letters acts by
zero in the signed checked representation. -/
theorem signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_rowLen
    (hneg : ∀ b, ¬pos b) (hq : (q : K) + ↑q⁻¹ ≠ 0) {μ : n.Partition}
    (hμ : Fintype.card ι < (YoungDiagram.ofPartition μ).rowLen 0) :
    signedChecked pos q (seminormalCentralIdempotent hn μ) = 0 := by
  have hcard := hμ.trans_le (YoungDiagram.rowLen_zero_le_card _)
  rw [YoungDiagram.card_ofPartition] at hcard
  refine signedChecked_seminormalCentralIdempotent_eq_zero hn pos
    (StandardYoungTableau.rowSuperstandard _) (signedChecked_eq_zero_of_card_le pos (a := (q : K))
      hcard le_rfl (fun l hl ↦ ?_) fun b ↦ mem_nonZeroDivisors_of_ne_zero ?_)
  · refine seminormalPathIdempotent_mul_T_of_mem_levelParabolicSet_rowIndex hn _ ?_
    rw [mem_levelParabolicSet_iff_mk,
      rowIndex_rowSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega),
      rowIndex_rowSuperstandard_eq_zero _ (by simp only [Fin.val_cast]; omega)]
  · rw [ite_eq_right (hneg b), sub_neg_eq_add]
    exact hq

end Block

/-! ### Support of the discrete Ocneanu traces -/

section Trace

variable {K : Type*} [Field K] {q : Kˣ} {n : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

include hn in
/-- The split criterion on more than one strand makes `1 + Q` and `q + q⁻¹` nonzero. -/
private theorem val_add_val_inv_ne_zero (h : 2 ≤ n) : (q : K) + ↑q⁻¹ ≠ 0 := by
  have h2 := hn 2 (by norm_num) h
  rw [additiveContent_natCast] at h2
  intro h0
  have hq := q.val_mul_val_add_val_inv
  rw [h0, mul_zero] at hq
  exact h2 (by simp [Finset.sum_range_succ, ← hq])

include hn in
/-- Normalization and nonzero eigenvalue gap for a discrete trace on fewer than `n` letters. -/
private theorem discreteTrace_normalization {r : ℕ} (hr : r + 1 < n) :
    1 + (q : K) ^ 2 ≠ 0 ∧ (q : K) + ↑q⁻¹ ≠ 0 ∧
      ∃ c : K, c * ∑ a ∈ Finset.range (r + 1), ((q : K) ^ 2) ^ a = 1 := by
  have hq := val_add_val_inv_ne_zero hn (by omega)
  have hQ : 1 + (q : K) ^ 2 ≠ 0 := by
    rw [← q.val_mul_val_add_val_inv]
    exact mul_ne_zero q.ne_zero hq
  have hZ : ∑ a ∈ Finset.range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := by
    simpa only [additiveContent_natCast] using hn (r + 1) (by omega) hr.le
  exact ⟨hQ, hq, _, inv_mul_cancel₀ hZ⟩

/-- **The trace `a_k` is supported on at most `k` rows.** Let `k > 0` and let the Ocneanu trace
have native projection parameter `a_k(Q)`, `Q = q ^ 2`, that is Markov parameter
`z = q * a_k(Q) - q⁻¹ * (1 - a_k(Q))`. In a split Hecke algebra on `n` strands it vanishes on the
block of every partition `μ` of `n` with more than `k` rows. -/
theorem ocneanuTrace_toInfinite_mul_seminormalCentralIdempotent_eq_zero_of_lt_colLen
    {k : ℕ} (hk : k ≠ 0) {z : K}
    (hz : z = q * wenzlParam (k : ℤ) ((q : K) ^ 2) -
      ↑q⁻¹ * (1 - wenzlParam (k : ℤ) ((q : K) ^ 2)))
    {μ : n.Partition} (hμ : k < (YoungDiagram.ofPartition μ).colLen 0)
    (x : TypeAHeckeAlgebra K q n) :
    InfiniteTypeAHeckeAlgebra.ocneanuTrace K q z
      (toInfinite K q n (x * seminormalCentralIdempotent hn μ)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hcard := hμ.trans_le (YoungDiagram.colLen_zero_le_card _)
  rw [YoungDiagram.card_ofPartition] at hcard
  obtain ⟨hQ, hq, c, hc⟩ := discreteTrace_normalization hn hcard
  have hz' : z = c * (q : K) ^ (2 * r + 1) := by
    rw [hz, InfiniteTypeAHeckeAlgebra.ocneanuTrace_param_geometric hQ hc]
  rw [hz', ← atomicTrace_geometric_eq q hc, atomicTrace_apply,
    map_mul (signedChecked (fun _ : Fin (r + 1) ↦ True) q),
    signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_colLen hn _ (fun _ ↦ trivial)
      hq (by simpa using hμ), mul_zero, zero_mul, map_zero]

/-- **The trace `a_(-k)` is supported on at most `k` columns.** Let `k > 0` and let the Ocneanu
trace have native projection parameter `a_(-k)(Q)`, `Q = q ^ 2`, that is Markov parameter
`z = q * a_(-k)(Q) - q⁻¹ * (1 - a_(-k)(Q))`. In a split Hecke algebra on `n` strands it vanishes
on the block of every partition `μ` of `n` with more than `k` columns. -/
theorem ocneanuTrace_toInfinite_mul_seminormalCentralIdempotent_eq_zero_of_lt_rowLen
    {k : ℕ} (hk : k ≠ 0) {z : K}
    (hz : z = q * wenzlParam (-(k : ℤ)) ((q : K) ^ 2) -
      ↑q⁻¹ * (1 - wenzlParam (-(k : ℤ)) ((q : K) ^ 2)))
    {μ : n.Partition} (hμ : k < (YoungDiagram.ofPartition μ).rowLen 0)
    (x : TypeAHeckeAlgebra K q n) :
    InfiniteTypeAHeckeAlgebra.ocneanuTrace K q z
      (toInfinite K q n (x * seminormalCentralIdempotent hn μ)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hcard := hμ.trans_le (YoungDiagram.rowLen_zero_le_card _)
  rw [YoungDiagram.card_ofPartition] at hcard
  obtain ⟨hQ, hq, c, hc⟩ := discreteTrace_normalization hn hcard
  have hz' : z = -(c * ↑q⁻¹) := by
    rw [hz, InfiniteTypeAHeckeAlgebra.ocneanuTrace_param_negGeometric hQ hc]
  rw [hz', ← atomicTrace_negGeometric_eq q hc, atomicTrace_apply,
    map_mul (signedChecked (fun _ : Fin (r + 1) ↦ False) q),
    signedChecked_seminormalCentralIdempotent_eq_zero_of_card_lt_rowLen hn _ (fun _ h ↦ h)
      hq (by simpa using hμ), mul_zero, zero_mul, map_zero]

end Trace

end TauCeti.TypeAHeckeAlgebra
