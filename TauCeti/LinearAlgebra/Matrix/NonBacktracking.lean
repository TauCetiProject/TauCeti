/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.TraceWord.Bipartite.Open
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Non-backtracking walk matrices

For a square matrix `H` over a semiring, read as edge weights of a directed graph on the index
type, `Matrix.nonbacktrackingPow H k` sums the weights `∏ₜ H (w t) (w (t + 1))` of the walks
`w` of length `k` that never step straight back, `w (t + 2) ≠ w t`. Without this condition the sum
would be `H ^ k`. For the Hermitian dilation of a rectangular matrix `Y`, the row block of the
non-backtracking walk matrix of length `2 * l` is the matrix `T(l)` of Bai and Yin, whose norm
bounds control the spectrum of `Y * Yᴴ` around `1 + c` when the columns have squared norms
near `c`.

Walk matrices of this kind satisfy a three-term recursion. A walk of length `k + 2` is a walk of
length `k + 1` with one more step in front, except that the new step must not be undone by the
next one. The correction subtracts the walks that step forward and straight back. A second
correction returns the walks that step forward, back and forward again along the same edge, which
the first correction removed twice. To keep the recursion closed, `Matrix.nonbacktrackingMul G H k`
weighs the first step by a second matrix `G` and continues with a non-backtracking walk of `H`
of length `k` that does not undo it.

## Main definitions

* `Matrix.nonbacktrackingPow H k`: the non-backtracking walk matrix of length `k`.
* `Matrix.nonbacktrackingMul G H k`: a step weighted by `G` followed by a non-backtracking walk of
  `H` of length `k` that does not step back.
* `Matrix.nonbacktrackingCorrection H k`: the correction term of the non-backtracking recursion.

## Main results

* `Matrix.nonbacktrackingPow_apply` and `Matrix.nonbacktrackingMul_apply`: the entries of
  `nonbacktrackingPow H k` and `nonbacktrackingMul G H k` are sums over non-backtracking walks.
* `Matrix.nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_apply`: for a block matrix with zero
  diagonal blocks, such as the Hermitian dilation of a rectangular matrix, only the walks
  alternating between the two blocks of indices contribute.
* `Matrix.toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_two_mul_apply`: entry `(a, a')`
  of the row block of the walk matrix of even length `2 * l` of `fromBlocks 0 B C 0` sums over a
  row word `u : Fin (l + 1) → m` starting at `u 0 = a` and ending at `u l = a'` and a column word
  `v : Fin l → n`, consecutive rows and consecutive columns being distinct, the products
  `∏ₜ B (u t) (v t) * C (v t) (u (t + 1))`. The walks summed are the open bipartite words
  `TauCeti.openBipartiteWord u v`. For the Hermitian dilation of a rectangular matrix these are the
  entries of the matrices `T(l)` of Bai and Yin.
* `Matrix.trace_pow_toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂`: the trace of the
  `r`-th power of that row block for `l = k + 1` sums over closed row and column words of length
  `r * (k + 1)` that change at every step, except the columns at the joins of the `r` blocks. These
  are the trace moments of the matrices `T(k + 1)`.
* `Matrix.nonbacktrackingMul_add_two`: writing `B k` for `nonbacktrackingPow H k` and `G ⋆ B k`
  for `nonbacktrackingMul G H k`, the recursion
  `G ⋆ B (k + 2) = G * B (k + 2) - D_G * B (k + 1) + G' ⋆ B k`, where
  `D_G = diagonal (G * H).diag` carries the weights `∑ w, G i w * H w i` of the steps going back
  and forth, and `G'` reweighs the first step by `H w i * H i w`.
* `Matrix.nonbacktrackingPow_add_three`: its case `G = H`, the non-backtracking recursion
  `B (k + 3) = H * B (k + 2) - D * B (k + 1) + H' ⋆ B k` with `D = diagonal (H * H).diag`.
* `Matrix.nonbacktrackingPow_add_two`: the recursion `B (k + 2) = H * B (k + 1) - D * B k + E k`
  for all `k`, with the correction `E k = nonbacktrackingCorrection H k`.
* `Matrix.map_nonbacktrackingPow`: entrywise ring homomorphisms commute with the walk matrices.
* `Matrix.transpose_nonbacktrackingPow` and `Matrix.conjTranspose_nonbacktrackingPow`: reversing
  the walks gives `(nonbacktrackingPow H k)ᵀ = nonbacktrackingPow Hᵀ k` over a commutative semiring,
  and its conjugate form, so the walk matrices of a Hermitian matrix are Hermitian
  (`Matrix.isHermitian_nonbacktrackingPow`). In particular the matrices `T(l)` of Bai and Yin are
  Hermitian, which lets trace moments bound their operator norms.

## References

* Z. D. Bai and Y. Q. Yin, *Limit of the smallest eigenvalue of a large dimensional sample
  covariance matrix*, Ann. Probab. 21 (1993), 1275–1294.
* N. Alon, I. Benjamini, E. Lubetzky and S. Sodin, *Non-backtracking random walks mix faster*,
  Commun. Contemp. Math. 9 (2007), 585–603.
* The restriction of the walk sums of `fromBlocks 0 B C 0` to alternating walks follows the closed
  Tau Ceti pull request [#45943](https://github.com/TauCetiProject/TauCeti/pull/45943). Its parity
  lemma for nonzero-weight walks and its walk sum for the row block are the antecedents of
  `Matrix.isLeft_eq_iff_even_of_fromBlocks_zero₁₁_zero₂₂_ne_zero` and
  `Matrix.nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_apply`.
-/

public section

open Finset

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring R]

/-- The weights of the non-backtracking walks of length `k` whose first step does not go to `f`.
The recursion prepends a step from `i` to `w ≠ f`, and forbids the next step to return to `i`. -/
private def nonbacktrackingAux (H : Matrix ι ι R) : ℕ → Option ι → Matrix ι ι R
  | 0, _ => 1
  | k + 1, f => of fun i j ↦ ∑ w with some w ≠ f, H i w * nonbacktrackingAux H k (some i) w j

/-- **The non-backtracking walk matrix of length `k`.** Its entry `(i, j)` is the sum of the
weights `∏ₜ H (w t) (w (t + 1))` of the walks `w` of length `k` from `i` to `j` that never step
straight back, `w (t + 2) ≠ w t` (`Matrix.nonbacktrackingPow_apply`). -/
def nonbacktrackingPow (H : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  nonbacktrackingAux H k none

/-- A step weighted by `G` followed by a non-backtracking walk of `H` of length `k` that does not
step back. Its entry `(i, j)` sums `G i w` times the weight of each non-backtracking walk of `H` of
length `k` from `w` to `j` whose first step does not return to `i`. For `G = H` this is the
non-backtracking walk matrix of length `k + 1` (`Matrix.nonbacktrackingPow_succ`). -/
def nonbacktrackingMul (G H : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  of fun i j ↦ ∑ w, G i w * nonbacktrackingAux H k (some i) w j

/-- The only walk of length zero from `i` ends at `i`. -/
@[simp]
theorem nonbacktrackingPow_zero (H : Matrix ι ι R) : nonbacktrackingPow H 0 = 1 := (rfl)

/-- A non-backtracking walk of length `k + 1` is a first step followed by a non-backtracking walk of
length `k` that does not step back. -/
theorem nonbacktrackingPow_succ (H : Matrix ι ι R) (k : ℕ) :
    nonbacktrackingPow H (k + 1) = nonbacktrackingMul H H k := by
  ext i j
  simp [nonbacktrackingPow, nonbacktrackingMul, nonbacktrackingAux]

/-- A weighted step followed by a walk of length zero is the weight of the step. -/
@[simp]
theorem nonbacktrackingMul_zero (G H : Matrix ι ι R) : nonbacktrackingMul G H 0 = G := by
  ext i j
  simp [nonbacktrackingMul, nonbacktrackingAux, Matrix.one_apply]

/-- The non-backtracking walks of length one are the steps. -/
@[simp]
theorem nonbacktrackingPow_one (H : Matrix ι ι R) : nonbacktrackingPow H 1 = H := by
  rw [nonbacktrackingPow_succ, nonbacktrackingMul_zero]

/-- **The correction of the non-backtracking recursion** `Matrix.nonbacktrackingPow_add_two`. It
vanishes for `k = 0`. For `k + 1` it is a step from `i` to `w` weighted by
`H i w * (H w i * H i w)`, for the walks that traverse the edge between `i` and `w` three times in a
row, followed by a non-backtracking walk of length `k` that does not step back. -/
def nonbacktrackingCorrection (H : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 0
  | k + 1 => nonbacktrackingMul (of fun i w ↦ H i w * (H w i * H i w)) H k

/-- The correction of the recursion for the walks of length two vanishes. -/
@[simp]
theorem nonbacktrackingCorrection_zero (H : Matrix ι ι R) : nonbacktrackingCorrection H 0 = 0 :=
  (rfl)

/-- The correction of the recursion for the walks of length `k + 3` is the weight of the walks
traversing their first edge three times. -/
theorem nonbacktrackingCorrection_succ (H : Matrix ι ι R) (k : ℕ) :
    nonbacktrackingCorrection H (k + 1) =
      nonbacktrackingMul (of fun i w ↦ H i w * (H w i * H i w)) H k :=
  (rfl)

section Map

variable {S : Type*} [Semiring S]

/-- The weights of the walks whose first step avoids `o` are carried along a ring
homomorphism. -/
private theorem nonbacktrackingAux_map (f : R →+* S) (H : Matrix ι ι R) (k : ℕ) (o : Option ι)
    (i j : ι) : nonbacktrackingAux (H.map f) k o i j = f (nonbacktrackingAux H k o i j) := by
  induction k generalizing o i with
  | zero => rcases eq_or_ne i j with rfl | h <;> simp [nonbacktrackingAux, one_apply_ne, *]
  | succ k ih => simp [nonbacktrackingAux, ih, map_sum, map_mul]

/-- Applying a ring homomorphism to the entries commutes with forming non-backtracking walk
matrices. -/
@[simp]
theorem map_nonbacktrackingPow (f : R →+* S) (H : Matrix ι ι R) (k : ℕ) :
    (nonbacktrackingPow H k).map f = nonbacktrackingPow (H.map f) k := by
  ext i j
  simp [nonbacktrackingPow, nonbacktrackingAux_map]

/-- Applying a ring homomorphism to the entries commutes with weighting the first step of the
non-backtracking walks. -/
@[simp]
theorem map_nonbacktrackingMul (f : R →+* S) (G H : Matrix ι ι R) (k : ℕ) :
    (nonbacktrackingMul G H k).map f = nonbacktrackingMul (G.map f) (H.map f) k := by
  ext i j
  simp [nonbacktrackingMul, nonbacktrackingAux_map, map_sum, map_mul]

/-- Applying a ring homomorphism to the entries commutes with the correction of the
non-backtracking recursion. -/
@[simp]
theorem map_nonbacktrackingCorrection (f : R →+* S) (H : Matrix ι ι R) (k : ℕ) :
    (nonbacktrackingCorrection H k).map f = nonbacktrackingCorrection (H.map f) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [nonbacktrackingCorrection_succ, nonbacktrackingCorrection_succ, map_nonbacktrackingMul]
    congr 1
    ext i w
    simp

end Map

end Semiring

section Ring

variable [Ring R]

/-- Forbidding the first step to go to `f` removes the walks that start with the step to `f`. -/
private theorem nonbacktrackingAux_succ_some (H : Matrix ι ι R) (k : ℕ) (f w j : ι) :
    nonbacktrackingAux H (k + 1) (some f) w j =
      nonbacktrackingPow H (k + 1) w j - H w f * nonbacktrackingAux H k (some w) f j := by
  simp only [nonbacktrackingPow, nonbacktrackingAux, of_apply, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, filter_true]
  rw [filter_ne', sum_erase_eq_sub (mem_univ f)]

/-- **The recursion for a weighted first step.** The non-backtracking walks of length `k + 2`
after a step weighted by `G` are all the walks after that step, minus those stepping straight
back, which carry the weight `D_G i = ∑ w, G i w * H w i`, plus those stepping back and then
forward along the same edge again, which were subtracted twice. -/
theorem nonbacktrackingMul_add_two (G H : Matrix ι ι R) (k : ℕ) :
    nonbacktrackingMul G H (k + 2) =
      G * nonbacktrackingPow H (k + 2) - diagonal (G * H).diag * nonbacktrackingPow H (k + 1) +
        nonbacktrackingMul (of fun i w ↦ G i w * (H w i * H i w)) H k := by
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_apply, diag_apply,
    Matrix.mul_apply]
  simp only [nonbacktrackingMul, of_apply, nonbacktrackingAux_succ_some, mul_sub, sum_sub_distrib,
    sum_mul, mul_assoc, (rfl : k + 1 + 1 = k + 2)]
  abel

/-- The step weighted by `G` followed by a walk of length one that does not step back. -/
theorem nonbacktrackingMul_one (G H : Matrix ι ι R) :
    nonbacktrackingMul G H 1 = G * H - diagonal (G * H).diag := by
  ext i j
  have h (w : ι) : nonbacktrackingAux H 1 (some i) w j = H w j - H w i * (1 : Matrix ι ι R) i j :=
    by simpa [nonbacktrackingAux] using nonbacktrackingAux_succ_some H 0 i w j
  simp only [nonbacktrackingMul, of_apply, h, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, diag_apply, mul_sub, sum_sub_distrib, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]
  split_ifs <;> simp

/-- The non-backtracking walk matrix of length two is `H * H` minus the steps forward and straight
back, that is, `H * H` with its diagonal removed. -/
theorem nonbacktrackingPow_two (H : Matrix ι ι R) :
    nonbacktrackingPow H 2 = H * H - diagonal (H * H).diag := by
  rw [nonbacktrackingPow_succ, nonbacktrackingMul_one]

/-- **The non-backtracking recursion.** The walks of length `k + 3` are the walks of length `k + 2`
with a step in front, minus those whose second step undoes the first, plus those that then traverse
the same edge a third time. -/
theorem nonbacktrackingPow_add_three (H : Matrix ι ι R) (k : ℕ) :
    nonbacktrackingPow H (k + 3) =
      H * nonbacktrackingPow H (k + 2) - diagonal (H * H).diag * nonbacktrackingPow H (k + 1) +
        nonbacktrackingMul (of fun i w ↦ H i w * (H w i * H i w)) H k := by
  rw [nonbacktrackingPow_succ, nonbacktrackingMul_add_two]

/-- **The non-backtracking recursion with its correction.** For every `k`,
`B (k + 2) = H * B (k + 1) - D * B k + E k`, where `D = diagonal (H * H).diag` and
`E k = nonbacktrackingCorrection H k` vanishes for `k = 0`. -/
theorem nonbacktrackingPow_add_two (H : Matrix ι ι R) (k : ℕ) :
    nonbacktrackingPow H (k + 2) =
      H * nonbacktrackingPow H (k + 1) - diagonal (H * H).diag * nonbacktrackingPow H k +
        nonbacktrackingCorrection H k := by
  rcases k with _ | k
  · simp [nonbacktrackingPow_two]
  · exact nonbacktrackingPow_add_three H k

end Ring

section Walks

omit [Fintype ι] [DecidableEq ι] in
/-- A walk starting with a step to `v 0` from `i` never steps straight back exactly when `v` never
does and its second vertex `v 1` differs from `i`. -/
private theorem forall_cons_ne_iff {k : ℕ} (i : ι) (v : Fin (k + 1) → ι) :
    (∀ s t : Fin (k + 2), (s : ℕ) + 2 = t →
        (Fin.cons i v : Fin (k + 2) → ι) s ≠ (Fin.cons i v : Fin (k + 2) → ι) t) ↔
      (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → v s ≠ v t) ∧
        ∀ t : Fin (k + 1), (t : ℕ) = 1 → some (v t) ≠ some i := by
  constructor
  · intro h
    refine ⟨fun s t hst ↦ ?_, fun t ht ↦ ?_⟩
    · simpa using h s.succ t.succ (by simp [hst])
    · simpa [eq_comm] using h 0 t.succ (by simp [ht])
  · rintro ⟨hv, hi⟩ s t hst
    induction s using Fin.cases with
    | zero =>
      induction t using Fin.cases with
      | zero => simp at hst
      | succ t =>
        have ht : (t : ℕ) = 1 := by simp only [Fin.val_zero, Fin.val_succ] at hst; omega
        simpa [eq_comm] using hi t ht
    | succ s =>
      induction t using Fin.cases with
      | zero => simp at hst
      | succ t => simpa using hv s t (by simpa using hst)

variable [CommSemiring R]

/-- The walk sum behind `nonbacktrackingAux`, with the first step avoiding `f`. -/
private theorem nonbacktrackingAux_apply (H : Matrix ι ι R) (k : ℕ) (f : Option ι) (i j : ι) :
    nonbacktrackingAux H k f i j =
      ∑ w : Fin (k + 1) → ι with w 0 = i ∧ w (Fin.last k) = j ∧
          (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → w s ≠ w t) ∧
          (∀ t : Fin (k + 1), (t : ℕ) = 1 → some (w t) ≠ f),
        ∏ t : Fin k, H (w t.castSucc) (w t.succ) := by
  induction k generalizing f i with
  | zero =>
    -- A walk of length zero is its starting point.
    rw [sum_filter, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    rcases eq_or_ne i j with rfl | h
    · simp [nonbacktrackingAux, Fin.last]
    · rw [sum_eq_zero fun a _ ↦ ite_eq_right fun ha ↦ h (ha.1.symm.trans ha.2.1)]
      simp [nonbacktrackingAux, h]
  | succ k ih =>
    -- Both sides sum over the walks `v` of length `k` after the first step `i → v 0`.
    have hL : nonbacktrackingAux H (k + 1) f i j = ∑ v : Fin (k + 1) → ι,
        if some (v 0) ≠ f ∧ v (Fin.last k) = j ∧
            (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → v s ≠ v t) ∧
            (∀ t : Fin (k + 1), (t : ℕ) = 1 → some (v t) ≠ some i) then
          H i (v 0) * ∏ t : Fin k, H (v t.castSucc) (v t.succ) else 0 := by
      simp only [nonbacktrackingAux, of_apply, ih, mul_sum, sum_filter, ite_sum_zero]
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_eq_single (v 0) fun a ha ↦ by simp [Ne.symm ha]]
      by_cases h : some (v 0) ≠ f <;> simp [h]
    rw [hL, sum_filter, ← (Fin.consEquiv (n := k + 1) fun _ ↦ ι).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_eq_single i fun a ha ↦ by simp [ha]]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_last, forall_cons_ne_iff,
      Fin.prod_univ_succ, Fin.cons_succ, Fin.castSucc_zero, true_and]
    refine if_congr ⟨fun h ↦ ⟨h.2.1, h.2.2, fun t ht ↦ ?_⟩, fun h ↦ ⟨?_, h.1, h.2.1⟩⟩ rfl rfl
    · induction t using Fin.cases with
      | zero => simp at ht
      | succ t => simpa [(Fin.ext (by simpa using ht) : t = 0)] using h.1
    · simpa using h.2.2 1 (by simp)

/-- **Non-backtracking walk sums.** Entry `(i, j)` of `nonbacktrackingPow H k` is the sum over the
walks `w : Fin (k + 1) → ι` from `i` to `j` with `w s ≠ w t` whenever `t = s + 2` of the products
`∏ₜ H (w t) (w (t + 1))`. -/
theorem nonbacktrackingPow_apply (H : Matrix ι ι R) (k : ℕ) (i j : ι) :
    nonbacktrackingPow H k i j =
      ∑ w : Fin (k + 1) → ι with w 0 = i ∧ w (Fin.last k) = j ∧
          ∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → w s ≠ w t,
        ∏ t : Fin k, H (w t.castSucc) (w t.succ) := by
  simp [nonbacktrackingPow, nonbacktrackingAux_apply]

/-- **Weighted non-backtracking walk sums.** Entry `(i, j)` of `nonbacktrackingMul G H k` is the sum
over `w` of `G i w` times the sum over the non-backtracking walks `v : Fin (k + 1) → ι` from `w` to
`j` whose first step does not return to `i` of the products `∏ₜ H (v t) (v (t + 1))`. -/
theorem nonbacktrackingMul_apply (G H : Matrix ι ι R) (k : ℕ) (i j : ι) :
    nonbacktrackingMul G H k i j =
      ∑ w, G i w * ∑ v : Fin (k + 1) → ι with v 0 = w ∧ v (Fin.last k) = j ∧
          (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → v s ≠ v t) ∧
          ∀ t : Fin (k + 1), (t : ℕ) = 1 → v t ≠ i,
        ∏ t : Fin k, H (v t.castSucc) (v t.succ) := by
  simp [nonbacktrackingMul, nonbacktrackingAux_apply]

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (B : Matrix m n R) (C : Matrix n m R)

/-- **Only alternating walks contribute.** For `H = fromBlocks 0 B C 0` on `m ⊕ n`, entry `(x, y)`
of `nonbacktrackingPow H k` is the sum over the non-backtracking walks from `x` to `y` that are on
the side of `x` exactly at even times, since every other walk takes a step of weight zero. For the
Hermitian dilation of a rectangular matrix and a row `x = Sum.inl a`, these are the walks visiting
rows at even times and columns at odd times. -/
theorem nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_apply (k : ℕ) (x y : m ⊕ n) :
    nonbacktrackingPow (fromBlocks 0 B C 0) k x y =
      ∑ w : Fin (k + 1) → m ⊕ n with w 0 = x ∧ w (Fin.last k) = y ∧
          (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → w s ≠ w t) ∧
          ∀ t : Fin (k + 1), ((w t).isLeft = x.isLeft ↔ Even (t : ℕ)),
        ∏ t : Fin k, fromBlocks 0 B C 0 (w t.castSucc) (w t.succ) := by
  rw [nonbacktrackingPow_apply, ← sum_filter_of_ne (p := fun w : Fin (k + 1) → m ⊕ n ↦
    ∀ t : Fin (k + 1), ((w t).isLeft = x.isLeft ↔ Even (t : ℕ))), filter_filter]
  · simp only [and_assoc]
  -- A walk of nonzero weight starting at `x` alternates.
  intro w hw hne t
  rw [← (mem_filter.1 hw).2.1]
  exact isLeft_eq_iff_even_of_fromBlocks_zero₁₁_zero₂₂_ne_zero
    (fun t h ↦ hne (prod_eq_zero (mem_univ t) h)) t

/-- **Row and column words.** For `H = fromBlocks 0 B C 0` on `m ⊕ n`, entry `(a, a')` of the row
block of `nonbacktrackingPow H (2 * l)` is the sum over the row words `u : Fin (l + 1) → m` from `a`
to `a'` and the column words `v : Fin l → n` of the products
`∏ₜ B (u t) (v t) * C (v t) (u (t + 1))`, where consecutive rows are distinct and consecutive
columns are distinct. These pairs are the non-backtracking walks
`u 0, v 0, u 1, v 1, …, v (l - 1), u l` from `a` to `a'`, the open bipartite words
`TauCeti.openBipartiteWord u v`, read off at even and odd times. -/
theorem toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_two_mul_apply (l : ℕ) (a a' : m) :
    (nonbacktrackingPow (fromBlocks 0 B C 0) (2 * l)).toBlocks₁₁ a a' =
      ∑ uv : (Fin (l + 1) → m) × (Fin l → n) with uv.1 0 = a ∧ uv.1 (Fin.last l) = a' ∧
          (∀ t : Fin l, uv.1 t.castSucc ≠ uv.1 t.succ) ∧
          ∀ s t : Fin l, (s : ℕ) + 1 = t → uv.2 s ≠ uv.2 t,
        ∏ t : Fin l, B (uv.1 t.castSucc) (uv.2 t) * C (uv.2 t) (uv.1 t.succ) := by
  rw [toBlocks₁₁, of_apply, nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_apply]
  symm
  refine sum_bij (fun uv _ ↦ TauCeti.openBipartiteWord uv.1 uv.2) ?_ ?_ ?_ ?_
  · -- The open word of admissible row and column words is a non-backtracking alternating walk.
    rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and] at huv ⊢
    obtain ⟨hu0, hul, huv⟩ := huv
    exact ⟨by simp [hu0], by simp [hul],
      (TauCeti.openBipartiteWord_ne_of_val_add_two_eq_iff u v).2 huv,
      fun t ↦ by simpa using TauCeti.isLeft_openBipartiteWord u v t⟩
  · -- The row and column words are read off at even and odd times.
    rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
    simpa using h
  · -- Every alternating walk from a row arises this way.
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨hw0, hwl, hnb, halt⟩ := hw
    obtain ⟨u, v, rfl⟩ := TauCeti.exists_openBipartiteWord_eq_iff.2 fun t ↦ by simpa using halt t
    simp only [TauCeti.openBipartiteWord_zero, TauCeti.openBipartiteWord_last, Sum.inl.injEq]
      at hw0 hwl
    exact ⟨(u, v), by simpa [hw0, hwl] using
      (TauCeti.openBipartiteWord_ne_of_val_add_two_eq_iff u v).1 hnb, rfl⟩
  · -- The steps `inl t` and `inr t` read `B (u t) (v t)` and `C (v t) (u (t + 1))`.
    rintro ⟨u, v⟩ _
    rw [← (TauCeti.finSumFinInterleaveEquiv l).prod_comp, Fintype.prod_sum_type, ← prod_mul_distrib]
    simp

section ClosedWords

variable {α β : Type*} {r k : ℕ}

/-- The closed row and column words read off `r` consecutive blocks of `k + 1` steps: position
`i` of block `b` reads row `i` and column `i` of the `b`-th block. -/
private def concatBlocks (g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)) :
    (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β) :=
  (fun t ↦ (g (finProdFinEquiv.symm t).1).1 (finProdFinEquiv.symm t).2.castSucc,
    fun t ↦ (g (finProdFinEquiv.symm t).1).2 (finProdFinEquiv.symm t).2)

/-- The `b`-th block of closed row and column words: its row word ends at the first row of the
cyclically next block. -/
private def cutBlocks (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β)) (b : Fin r) :
    (Fin (k + 2) → α) × (Fin (k + 1) → β) :=
  (Fin.snoc (fun i ↦ uv.1 (finProdFinEquiv (b, i))) (uv.1 (finProdFinEquiv (finRotate r b, 0))),
    fun i ↦ uv.2 (finProdFinEquiv (b, i)))

@[simp]
private theorem fst_concatBlocks_finProdFinEquiv
    (g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)) (b : Fin r) (i : Fin (k + 1)) :
    (concatBlocks g).1 (finProdFinEquiv (b, i)) = (g b).1 i.castSucc := by
  simp only [concatBlocks, Equiv.symm_apply_apply]

@[simp]
private theorem snd_concatBlocks_finProdFinEquiv
    (g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)) (b : Fin r) (i : Fin (k + 1)) :
    (concatBlocks g).2 (finProdFinEquiv (b, i)) = (g b).2 i := by
  simp only [concatBlocks, Equiv.symm_apply_apply]

@[simp]
private theorem fst_cutBlocks_castSucc (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β))
    (b : Fin r) (i : Fin (k + 1)) :
    (cutBlocks uv b).1 i.castSucc = uv.1 (finProdFinEquiv (b, i)) := by
  simp only [cutBlocks, Fin.snoc_castSucc]

@[simp]
private theorem fst_cutBlocks_last (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β))
    (b : Fin r) :
    (cutBlocks uv b).1 (Fin.last (k + 1)) = uv.1 (finProdFinEquiv (finRotate r b, 0)) := by
  simp only [cutBlocks, Fin.snoc_last]

@[simp]
private theorem snd_cutBlocks (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β))
    (b : Fin r) (i : Fin (k + 1)) :
    (cutBlocks uv b).2 i = uv.2 (finProdFinEquiv (b, i)) := by
  simp only [cutBlocks]

/-- The row after position `i` of block `b` is row `i + 1` of that block: within the block by
definition, and at the last position by the first row of the next block. -/
private theorem fst_cutBlocks_succ (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β))
    (b : Fin r) (i : Fin (k + 1)) :
    (cutBlocks uv b).1 i.succ = uv.1 (finRotate _ (finProdFinEquiv (b, i))) := by
  by_cases hi : i = Fin.last k
  · rw [hi, Fin.finRotate_finProdFinEquiv_last, Fin.succ_last, fst_cutBlocks_last]
  · have hsucc : i.succ = (finRotate (k + 1) i).castSucc :=
      Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, coe_finRotate_of_ne_last hi])
    rw [hsucc, Fin.finRotate_finProdFinEquiv_of_ne_last b hi, fst_cutBlocks_castSucc]

/-- When each block ends at the first row of the cyclically next block, the row after position
`i` of block `b` in the concatenated closed word is row `i + 1` of that block. -/
private theorem fst_concatBlocks_finRotate {g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)}
    (hg : ∀ b, (g b).1 (Fin.last (k + 1)) = (g (finRotate r b)).1 0) (b : Fin r)
    (i : Fin (k + 1)) :
    (concatBlocks g).1 (finRotate _ (finProdFinEquiv (b, i))) = (g b).1 i.succ := by
  by_cases hi : i = Fin.last k
  · rw [hi, Fin.finRotate_finProdFinEquiv_last, fst_concatBlocks_finProdFinEquiv,
      Fin.castSucc_zero, Fin.succ_last, hg]
  · rw [Fin.finRotate_finProdFinEquiv_of_ne_last b hi, fst_concatBlocks_finProdFinEquiv]
    exact congrArg (g b).1
      (Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, coe_finRotate_of_ne_last hi]))

private theorem cutBlocks_concatBlocks {g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)}
    (hg : ∀ b, (g b).1 (Fin.last (k + 1)) = (g (finRotate r b)).1 0) :
    cutBlocks (concatBlocks g) = g := by
  funext b
  refine Prod.ext ?_ (funext fun i ↦ snd_concatBlocks_finProdFinEquiv g b i)
  simp only [cutBlocks, fst_concatBlocks_finProdFinEquiv, Fin.castSucc_zero, ← hg]
  exact Fin.snoc_init_self _

private theorem concatBlocks_cutBlocks (uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β)) :
    concatBlocks (cutBlocks uv) = uv := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;>
    obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective t
  · rw [fst_concatBlocks_finProdFinEquiv, fst_cutBlocks_castSucc]
  · rw [snd_concatBlocks_finProdFinEquiv, snd_cutBlocks]

/-- Concatenating linked blocks whose rows and columns change at every step within each block
gives closed words whose rows change at every step and whose columns change at every step
except across the joins of the blocks. -/
private theorem concatBlocks_ne {g : Fin r → (Fin (k + 2) → α) × (Fin (k + 1) → β)}
    (hg : ∀ b, (g b).1 (Fin.last (k + 1)) = (g (finRotate r b)).1 0)
    (hrow : ∀ b (t : Fin (k + 1)), (g b).1 t.castSucc ≠ (g b).1 t.succ)
    (hcol : ∀ b (s t : Fin (k + 1)), (s : ℕ) + 1 = t → (g b).2 s ≠ (g b).2 t)
    (t : Fin (r * (k + 1))) :
    (concatBlocks g).1 t ≠ (concatBlocks g).1 (finRotate _ t) ∧
      (t.modNat ≠ Fin.last k → (concatBlocks g).2 t ≠ (concatBlocks g).2 (finRotate _ t)) := by
  obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective t
  refine ⟨by rw [fst_concatBlocks_finRotate hg, fst_concatBlocks_finProdFinEquiv]; exact hrow b i,
    fun hi ↦ ?_⟩
  rw [Fin.modNat_finProdFinEquiv] at hi
  rw [Fin.finRotate_finProdFinEquiv_of_ne_last b hi, snd_concatBlocks_finProdFinEquiv,
    snd_concatBlocks_finProdFinEquiv]
  exact hcol b i _ (coe_finRotate_of_ne_last hi).symm

/-- Cutting closed words whose rows change at every step and whose columns change at every step
except across the joins of the blocks gives blocks whose rows and columns change at every step. -/
private theorem cutBlocks_ne {uv : (Fin (r * (k + 1)) → α) × (Fin (r * (k + 1)) → β)}
    (h : ∀ t, uv.1 t ≠ uv.1 (finRotate _ t) ∧
      (t.modNat ≠ Fin.last k → uv.2 t ≠ uv.2 (finRotate _ t))) (b : Fin r) :
    (∀ t : Fin (k + 1), (cutBlocks uv b).1 t.castSucc ≠ (cutBlocks uv b).1 t.succ) ∧
      ∀ s t : Fin (k + 1), (s : ℕ) + 1 = t → (cutBlocks uv b).2 s ≠ (cutBlocks uv b).2 t := by
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · rw [fst_cutBlocks_succ, fst_cutBlocks_castSucc]
    exact (h _).1
  · have hs : s ≠ Fin.last k := fun hs ↦ by
      have := t.isLt
      rw [hs, Fin.val_last] at hst
      omega
    have ht : t = finRotate _ s := Fin.ext (by rw [coe_finRotate_of_ne_last hs, hst])
    rw [snd_cutBlocks, snd_cutBlocks, ht, ← Fin.finRotate_finProdFinEquiv_of_ne_last b hs]
    exact (h _).2 (by rwa [Fin.modNat_finProdFinEquiv])

end ClosedWords

/-- **Traces of powers of the row blocks as closed words.** For `H = fromBlocks 0 B C 0` on
`m ⊕ n` and `r ≠ 0`, the trace of the `r`-th power of the row block of
`nonbacktrackingPow H (2 * (k + 1))` is the sum over the closed row words `u` and column words `v`
of length `r * (k + 1)`, read cyclically, of the products `∏ₜ B (u t) (v t) * C (v t) (u (t + 1))`.
The words are joined from `r` blocks of `k + 1` steps. Consecutive rows are always distinct, and
consecutive columns are distinct within each block, that is, except where position `t` is the last
one of its block, `t.modNat = Fin.last k`. For the Hermitian dilation of a rectangular matrix
these are the trace moments of the matrices `T(k + 1)` of Bai and Yin. -/
theorem trace_pow_toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂ {r : ℕ} (hr : r ≠ 0)
    (k : ℕ) :
    ((nonbacktrackingPow (fromBlocks 0 B C 0) (2 * (k + 1))).toBlocks₁₁ ^ r).trace =
      ∑ uv : (Fin (r * (k + 1)) → m) × (Fin (r * (k + 1)) → n) with
          ∀ t, uv.1 t ≠ uv.1 (finRotate _ t) ∧
            (t.modNat ≠ Fin.last k → uv.2 t ≠ uv.2 (finRotate _ t)),
        ∏ t, B (uv.1 t) (uv.2 t) * C (uv.2 t) (uv.1 (finRotate _ t)) := by
  -- Expand the trace over closed walks `a` of block endpoints, then each entry over its blocks.
  rw [trace_pow_eq_sum_prod _ hr]
  simp_rw [toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_two_mul_apply, prod_univ_sum]
  rw [sum_sigma']
  -- The blocks `x.2` start at the endpoints `x.1`, so each ends where the next one starts.
  have hlink {x : (_ : Fin r → m) × (Fin r → (Fin (k + 2) → m) × (Fin (k + 1) → n))}
      (hx : ∀ b, (x.2 b).1 0 = x.1 b ∧ (x.2 b).1 (Fin.last (k + 1)) = x.1 (finRotate r b) ∧
        (∀ t : Fin (k + 1), (x.2 b).1 t.castSucc ≠ (x.2 b).1 t.succ) ∧
        ∀ s t : Fin (k + 1), (s : ℕ) + 1 = t → (x.2 b).2 s ≠ (x.2 b).2 t) (b : Fin r) :
      (x.2 b).1 (Fin.last (k + 1)) = (x.2 (finRotate r b)).1 0 :=
    (hx b).2.1.trans (hx _).1.symm
  refine sum_nbij' (fun x ↦ concatBlocks x.2)
    (fun uv ↦ ⟨fun b ↦ uv.1 (finProdFinEquiv (b, 0)), cutBlocks uv⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_filter]
  · exact fun x hx ↦ concatBlocks_ne (hlink hx) (fun b ↦ (hx b).2.2.1) fun b ↦ (hx b).2.2.2
  · refine fun uv huv b ↦ ⟨?_, fst_cutBlocks_last uv b, cutBlocks_ne huv b⟩
    rw [← Fin.castSucc_zero (n := k + 1), fst_cutBlocks_castSucc]
  · refine fun x hx ↦ Sigma.ext (funext fun b ↦ ?_) (heq_of_eq (cutBlocks_concatBlocks (hlink hx)))
    dsimp only
    rw [fst_concatBlocks_finProdFinEquiv, Fin.castSucc_zero]
    exact (hx b).1
  · exact fun uv _ ↦ concatBlocks_cutBlocks uv
  · -- The weights agree block by block.
    intro x hx
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    exact prod_congr rfl fun b _ ↦ prod_congr rfl fun i _ ↦ by
      rw [fst_concatBlocks_finProdFinEquiv, snd_concatBlocks_finProdFinEquiv,
        fst_concatBlocks_finRotate (hlink hx)]

end Blocks

end Walks

section Reversal

variable [CommSemiring R]

/-- **Reversed walks.** The transpose of the non-backtracking walk matrix of `H` is the
non-backtracking walk matrix of `Hᵀ`: reversing a walk from `j` to `i` keeps it
non-backtracking and turns each step weight `H a b` into `Hᵀ b a`. -/
@[simp]
theorem transpose_nonbacktrackingPow (H : Matrix ι ι R) (k : ℕ) :
    (nonbacktrackingPow H k)ᵀ = nonbacktrackingPow Hᵀ k := by
  ext i j
  rw [transpose_apply, nonbacktrackingPow_apply, nonbacktrackingPow_apply, sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl ι)) _ _ fun w ↦ ?_
  -- The reversed walk `w ∘ Fin.rev` is non-backtracking exactly when `w` is.
  have hnb : (∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → w s.rev ≠ w t.rev) ↔
      ∀ s t : Fin (k + 1), (s : ℕ) + 2 = t → w s ≠ w t :=
    ⟨fun h s t hst ↦ by
      simpa only [Fin.rev_rev, ne_comm] using h t.rev s.rev (by simp only [Fin.val_rev]; omega),
      fun h s t hst ↦ (h t.rev s.rev (by simp only [Fin.val_rev]; omega)).symm⟩
  have hprod : ∏ t : Fin k, H (w t.rev.castSucc) (w t.rev.succ) =
      ∏ t : Fin k, H (w t.castSucc) (w t.succ) :=
    Equiv.prod_comp Fin.revPerm fun t : Fin k ↦ H (w t.castSucc) (w t.succ)
  simp only [Equiv.arrowCongr_apply, Fin.revPerm_symm, Equiv.coe_refl, Function.comp_apply,
    id_eq, Fin.revPerm_apply, Fin.rev_zero, Fin.rev_last, hnb, transpose_apply, Fin.rev_succ,
    Fin.rev_castSucc, hprod]
  exact if_congr (by tauto) rfl rfl

/-- **Reversed walks with conjugate weights.** The conjugate transpose of the non-backtracking walk
matrix of `H` is the non-backtracking walk matrix of `Hᴴ`. -/
@[simp]
theorem conjTranspose_nonbacktrackingPow [StarRing R] (H : Matrix ι ι R) (k : ℕ) :
    (nonbacktrackingPow H k)ᴴ = nonbacktrackingPow Hᴴ k := by
  have h (M : Matrix ι ι R) : Mᴴ = Mᵀ.map (starRingEnd R) := by
    ext
    simp [starRingEnd_apply]
  rw [h, h, transpose_nonbacktrackingPow, map_nonbacktrackingPow]

-- Not named `IsHermitian.nonbacktrackingPow`: that name would shadow `Matrix.nonbacktrackingPow`
-- inside every declaration of the `Matrix.IsHermitian` namespace.
/-- The non-backtracking walk matrices of a Hermitian matrix are Hermitian. -/
theorem isHermitian_nonbacktrackingPow [StarRing R] {H : Matrix ι ι R} (hH : H.IsHermitian)
    (k : ℕ) : (nonbacktrackingPow H k).IsHermitian := by
  rw [IsHermitian, conjTranspose_nonbacktrackingPow, hH.eq]

end Reversal

end Matrix
