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
import TauCeti.Data.Fin.Sum
import TauCeti.Data.Matrix.Block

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
* `Matrix.toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_two_mul_apply`: the row block of
  the walk matrix of even length `2 * l` of `fromBlocks 0 B C 0` sums over a row word
  `u : Fin (l + 1) → m` and a column word `v : Fin l → n`, consecutive rows and consecutive
  columns being distinct, the products `∏ₜ B (u t) (v t) * C (v t) (u (t + 1))`. For the Hermitian
  dilation of a rectangular matrix these are the entries of the matrices `T(l)` of Bai and Yin.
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

/-- The walk `u 0, v 0, u 1, v 1, …, v (l - 1), u l` on `m ⊕ n` that alternates between the row
word `u` and the column word `v`. -/
private def alternatingWalk {m n : Type*} {l : ℕ} (u : Fin (l + 1) → m) (v : Fin l → n)
    (s : Fin (2 * l + 1)) : m ⊕ n :=
  if h : (s : ℕ) % 2 = 0 then .inl (u ⟨s / 2, by omega⟩) else .inr (v ⟨s / 2, by omega⟩)

/-- The alternating walk visits the row `u t` at time `2 * t`. -/
private theorem alternatingWalk_of_val_eq_two_mul {m n : Type*} {l : ℕ} (u : Fin (l + 1) → m)
    (v : Fin l → n) {s : Fin (2 * l + 1)} {t : Fin (l + 1)} (h : (s : ℕ) = 2 * t) :
    alternatingWalk u v s = .inl (u t) := by
  rw [alternatingWalk, dite_eq_left (by omega)]
  exact congrArg (Sum.inl ∘ u) (Fin.ext (by simp only; omega))

/-- The alternating walk visits the column `v t` at time `2 * t + 1`. -/
private theorem alternatingWalk_of_val_eq_two_mul_add_one {m n : Type*} {l : ℕ}
    (u : Fin (l + 1) → m) (v : Fin l → n) {s : Fin (2 * l + 1)} {t : Fin l}
    (h : (s : ℕ) = 2 * t + 1) :
    alternatingWalk u v s = .inr (v t) := by
  rw [alternatingWalk, dite_eq_right (by omega)]
  exact congrArg (Sum.inr ∘ v) (Fin.ext (by simp only; omega))

/-- A non-backtracking walk from the row `a` to the row `a'` that is on the row side exactly at
even times is the alternating walk of a row word from `a` to `a'` with distinct consecutive rows
and a column word with distinct consecutive columns. -/
private theorem exists_alternatingWalk_eq {m n : Type*} {l : ℕ} {a a' : m}
    {w : Fin (2 * l + 1) → m ⊕ n} (hw0 : w 0 = .inl a) (hwl : w (Fin.last (2 * l)) = .inl a')
    (hnb : ∀ s t : Fin (2 * l + 1), (s : ℕ) + 2 = t → w s ≠ w t)
    (halt : ∀ t : Fin (2 * l + 1), (w t).isLeft ↔ Even (t : ℕ)) :
    ∃ (u : Fin (l + 1) → m) (v : Fin l → n), (u 0 = a ∧ u (Fin.last l) = a' ∧
      (∀ t : Fin l, u t.castSucc ≠ u t.succ) ∧ ∀ s t : Fin l, (s : ℕ) + 1 = t → v s ≠ v t) ∧
      alternatingWalk u v = w := by
  -- An explicit bound: `omega` here produces a proof term the kernel rejects.
  have hlt (t : Fin (l + 1)) : 2 * (t : ℕ) < 2 * l + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.isLt))
  -- The walk visits rows at even times and columns at odd times.
  have hrow (t : Fin (l + 1)) : ∃ x, w ⟨2 * t, hlt t⟩ = .inl x := by
    have := halt ⟨2 * t, hlt t⟩
    cases h : w ⟨2 * t, hlt t⟩ with
    | inl x => exact ⟨x, rfl⟩
    | inr y => simp [h] at this
  have hcol (t : Fin l) : ∃ y, w ⟨2 * t + 1, by omega⟩ = .inr y := by
    have := halt ⟨2 * t + 1, by omega⟩
    cases h : w ⟨2 * t + 1, by omega⟩ with
    | inl x => simp [h] at this
    | inr y => exact ⟨y, rfl⟩
  choose u hu using hrow
  choose v hv using hcol
  have hu' (t : Fin (l + 1)) (s : Fin (2 * l + 1)) (hs : (s : ℕ) = 2 * t) :
      w s = .inl (u t) := by
    rw [(Fin.ext hs : s = ⟨2 * t, hlt t⟩)]
    exact hu t
  have hv' (t : Fin l) (s : Fin (2 * l + 1)) (hs : (s : ℕ) = 2 * t + 1) :
      w s = .inr (v t) := by
    rw [(Fin.ext hs : s = ⟨2 * t + 1, by omega⟩)]
    exact hv t
  refine ⟨u, v, ⟨Sum.inl_injective ((hu' 0 0 (by simp)).symm.trans hw0),
    Sum.inl_injective ((hu' (Fin.last l) (Fin.last (2 * l)) (by simp)).symm.trans hwl),
    fun t ↦ ?_, fun s t hst ↦ ?_⟩, funext fun s ↦ ?_⟩
  · have := hnb ⟨2 * t, by omega⟩ ⟨2 * t + 2, by omega⟩ rfl
    rwa [hu' t.castSucc _ (by simp), hu' t.succ _ (by simp only [Fin.val_succ]; omega),
      ne_eq, Sum.inl.injEq] at this
  · have := hnb ⟨2 * s + 1, by omega⟩ ⟨2 * t + 1, by omega⟩ (by simp only; omega)
    rwa [hv' s _ rfl, hv' t _ rfl, ne_eq, Sum.inr.injEq] at this
  · rcases Nat.even_or_odd' (s : ℕ) with ⟨j, hj | hj⟩
    · rw [alternatingWalk_of_val_eq_two_mul u v (t := ⟨j, by omega⟩) hj, hu' ⟨j, by omega⟩ s hj]
    · rw [alternatingWalk_of_val_eq_two_mul_add_one u v (t := ⟨j, by omega⟩) hj,
        hv' ⟨j, by omega⟩ s hj]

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
`u 0, v 0, u 1, v 1, …, v (l - 1), u l` from `a` to `a'`, read off at even and odd times. -/
theorem toBlocks₁₁_nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_two_mul_apply (l : ℕ) (a a' : m) :
    (nonbacktrackingPow (fromBlocks 0 B C 0) (2 * l)).toBlocks₁₁ a a' =
      ∑ uv : (Fin (l + 1) → m) × (Fin l → n) with uv.1 0 = a ∧ uv.1 (Fin.last l) = a' ∧
          (∀ t : Fin l, uv.1 t.castSucc ≠ uv.1 t.succ) ∧
          ∀ s t : Fin l, (s : ℕ) + 1 = t → uv.2 s ≠ uv.2 t,
        ∏ t : Fin l, B (uv.1 t.castSucc) (uv.2 t) * C (uv.2 t) (uv.1 t.succ) := by
  rw [toBlocks₁₁, of_apply, nonbacktrackingPow_fromBlocks_zero₁₁_zero₂₂_apply]
  symm
  refine sum_bij (fun uv _ ↦ alternatingWalk uv.1 uv.2) ?_ ?_ ?_ ?_
  · -- The alternating walk of admissible row and column words is non-backtracking.
    rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and] at huv ⊢
    obtain ⟨hu0, hul, hu, hv⟩ := huv
    refine ⟨?_, ?_, fun s t hst ↦ ?_, fun t ↦ ?_⟩
    · rw [alternatingWalk_of_val_eq_two_mul u v (t := 0) (by simp), hu0]
    · rw [alternatingWalk_of_val_eq_two_mul u v (t := Fin.last l) (by simp), hul]
    · rcases Nat.even_or_odd' (s : ℕ) with ⟨j, hj | hj⟩
      · have hj' : j < l := by omega
        rw [alternatingWalk_of_val_eq_two_mul u v (t := (⟨j, hj'⟩ : Fin l).castSucc) (by simp [hj]),
          alternatingWalk_of_val_eq_two_mul u v (t := (⟨j, hj'⟩ : Fin l).succ) (by simp; omega)]
        exact fun h ↦ hu ⟨j, hj'⟩ (Sum.inl_injective h)
      · rw [alternatingWalk_of_val_eq_two_mul_add_one u v (t := ⟨j, by omega⟩) hj,
          alternatingWalk_of_val_eq_two_mul_add_one u v (t := ⟨j + 1, by omega⟩)
            (by simp only; omega)]
        exact fun h ↦ hv _ _ rfl (Sum.inr_injective h)
    · rcases Nat.even_or_odd' (t : ℕ) with ⟨j, hj | hj⟩
      · rw [alternatingWalk_of_val_eq_two_mul u v (t := ⟨j, by omega⟩) hj]
        simp [hj]
      · rw [alternatingWalk_of_val_eq_two_mul_add_one u v (t := ⟨j, by omega⟩) hj]
        simp [hj]
  · -- The row and column words are read off at even and odd times.
    rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
    refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
    · have h' := congrFun h ⟨2 * t, by omega⟩
      rwa [alternatingWalk_of_val_eq_two_mul u v (s := ⟨2 * t, by omega⟩) (t := t) rfl,
        alternatingWalk_of_val_eq_two_mul u' v' (s := ⟨2 * t, by omega⟩) (t := t) rfl,
        Sum.inl.injEq] at h'
    · have h' := congrFun h ⟨2 * t + 1, by omega⟩
      rwa [alternatingWalk_of_val_eq_two_mul_add_one u v (s := ⟨2 * t + 1, by omega⟩) (t := t) rfl,
        alternatingWalk_of_val_eq_two_mul_add_one u' v' (s := ⟨2 * t + 1, by omega⟩) (t := t) rfl,
        Sum.inr.injEq] at h'
  · -- Every alternating walk from a row arises this way.
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨u, v, huv, rfl⟩ := exists_alternatingWalk_eq hw.1 hw.2.1 hw.2.2.1
      fun t ↦ by simpa using hw.2.2.2 t
    exact ⟨(u, v), by simpa using huv, rfl⟩
  · -- The steps at times `2 * t` and `2 * t + 1` read `B (u t) (v t)` and `C (v t) (u (t + 1))`.
    rintro ⟨u, v⟩ _
    rw [← (TauCeti.finSumFinInterleaveEquiv l).prod_comp, Fintype.prod_sum_type, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ ↦ ?_
    rw [alternatingWalk_of_val_eq_two_mul u v (t := t.castSucc) (by simp),
      alternatingWalk_of_val_eq_two_mul_add_one u v (t := t) (by simp),
      alternatingWalk_of_val_eq_two_mul_add_one u v (t := t) (by simp),
      alternatingWalk_of_val_eq_two_mul u v (t := t.succ) (by simp; omega)]
    simp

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
