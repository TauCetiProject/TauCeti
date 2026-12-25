/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.AssociationScheme.Krein
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The absolute bound for association schemes

Let `E_0, …, E_d` be the primitive idempotents of a symmetric association scheme on `X`, with
multiplicities `m_k = tr E_k = rk E_k` and Krein parameters `q^k_ij`. The absolute bound says that
the multiplicities `m_k` with `q^k_ij ≠ 0` add up to at most `m_i m_j`, and for `i = j` to at most
`m_i (m_i + 1) / 2`. If no `q^k_ij` vanishes, the sum is `∑ k, m_k = |X|`, and the bound limits the
number of points.

By the expansion `E_i ⊙ E_j = |X|⁻¹ ∑_k q^k_ij E_k` the sum of these multiplicities is exactly the
rank of the entrywise product `E_i ⊙ E_j`, and the two inequalities are the bounds
`Matrix.rank_hadamard_le` and `Matrix.two_mul_rank_hadamard_self_le` for the rank of an entrywise
product and of an entrywise square.

## Main results

* `TauCeti.rank_hadamard_eq_sum_trace`: the rank of `E_i ⊙ E_j` is the sum of the `m_k` with
  `q^k_ij ≠ 0`.
* `TauCeti.sum_trace_le_of_kreinParam`, `TauCeti.two_mul_sum_trace_le_of_kreinParam`: the absolute
  bound, for `E_i ⊙ E_j` and for `E_i ⊙ E_i`.
* `TauCeti.card_le_of_kreinParam_ne_zero`, `TauCeti.two_mul_card_le_of_kreinParam_ne_zero`: if no
  `q^k_ij` vanishes, then `|X| ≤ m_i m_j`; if no `q^k_ii` vanishes, then `2 |X| ≤ m_i (m_i + 1)`.

Brouwer and Haemers state the first inequality for `i ≠ j`. It holds for all `i` and `j`, though for
`i = j` the second one is at least as strong.

The examples at the end treat the schemes with one class, those of the complete graphs. With three
points the second bound on `|X|` is attained; with two points a Krein parameter vanishes and both
bounds on `|X|` fail.

## References

* A. Neumaier, *New inequalities for the parameters of an association scheme*, in: Combinatorics
  and Graph Theory, Lecture Notes in Mathematics 885, Springer, 1981, pp. 365–367.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 11.4.3, p. 171.
* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, Theorem 2.3.3, p. 51.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, Proposition 1.3.13, p. 29.
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} {rel : X → X → Fin (d + 1)}
  {E : Fin (d + 1) → Matrix X X ℝ}

/-- On a scheme, the rank of the entrywise product `E_i ⊙ E_j` of two primitive idempotents is the
sum of the multiplicities `m_k = tr E_k` over the `k` with `q^k_ij ≠ 0`. -/
theorem rank_hadamard_eq_sum_trace (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    ((E i ⊙ E j).rank : ℝ) = ∑ k with kreinParam rel E i j k ≠ 0, (E k).trace := by
  rw [hadamard_eq_sum_kreinParam h hE, smul_sum]
  simp_rw [smul_smul]
  rw [Matrix.OrthogonalIdempotents.rank_sum_smul hE.complete.toOrthogonalIdempotents, Nat.cast_sum]
  simp only [ne_eq, mul_eq_zero, inv_eq_zero, h.natCast_card_ne_zero, false_or,
    Matrix.IsIdempotentElem.trace_eq_rank (hE.complete.idem _)]

/-- **The absolute bound.** On a scheme, the multiplicities `m_k = tr E_k` with `q^k_ij ≠ 0` add up
to at most `m_i m_j`. -/
theorem sum_trace_le_of_kreinParam (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (i j : Fin (d + 1)) :
    ∑ k with kreinParam rel E i j k ≠ 0, (E k).trace ≤ (E i).trace * (E j).trace := by
  rw [← rank_hadamard_eq_sum_trace h hE, Matrix.IsIdempotentElem.trace_eq_rank (hE.complete.idem i),
    Matrix.IsIdempotentElem.trace_eq_rank (hE.complete.idem j)]
  exact_mod_cast rank_hadamard_le (E i) (E j)

/-- **The absolute bound for `i = j`.** On a scheme, twice the sum of the multiplicities
`m_k = tr E_k` with `q^k_ii ≠ 0` is at most `m_i (m_i + 1)`. -/
theorem two_mul_sum_trace_le_of_kreinParam (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (i : Fin (d + 1)) :
    2 * ∑ k with kreinParam rel E i i k ≠ 0, (E k).trace ≤ (E i).trace * ((E i).trace + 1) := by
  rw [← rank_hadamard_eq_sum_trace h hE, Matrix.IsIdempotentElem.trace_eq_rank (hE.complete.idem i)]
  exact_mod_cast two_mul_rank_hadamard_self_le (E i)

/-- **The absolute bound on the number of points.** If none of the Krein parameters `q^k_ij` of a
scheme on `X` vanishes, for fixed `i` and `j`, then `|X| ≤ m_i m_j`, where `m_i = tr E_i`. -/
theorem card_le_of_kreinParam_ne_zero (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    {i j : Fin (d + 1)} (hq : ∀ k, kreinParam rel E i j k ≠ 0) :
    (Fintype.card X : ℝ) ≤ (E i).trace * (E j).trace := by
  have hsum := sum_trace_le_of_kreinParam h hE i j
  rwa [filter_true_of_mem fun k _ ↦ hq k, hE.sum_trace] at hsum

/-- **The absolute bound on the number of points for `i = j`.** If none of the Krein parameters
`q^k_ii` of a scheme on `X` vanishes, for a fixed `i`, then `2 |X| ≤ m_i (m_i + 1)`, where
`m_i = tr E_i`. -/
theorem two_mul_card_le_of_kreinParam_ne_zero (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {i : Fin (d + 1)}
    (hq : ∀ k, kreinParam rel E i i k ≠ 0) :
    2 * (Fintype.card X : ℝ) ≤ (E i).trace * ((E i).trace + 1) := by
  have hsum := two_mul_sum_trace_le_of_kreinParam h hE i
  rwa [filter_true_of_mem fun k _ ↦ hq k, hE.sum_trace] at hsum

/-! ### Schemes with one class -/

section OneClass

variable {rel : X → X → Fin 2} {E : Fin 2 → Matrix X X ℝ}

/-- In a scheme with one class, `m_1 = |X| - 1`. -/
private theorem trace_apply_one (hE : IsPrimitiveIdempotents rel E) :
    (E 1).trace = Fintype.card X - 1 := by
  have hsum := hE.sum_trace
  rw [Fin.sum_univ_two, hE.trace_apply_zero] at hsum
  linarith

/-- In a scheme with one class, `q^1_11 = |X| - 2`. -/
private theorem kreinParam_one_one_one (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) :
    kreinParam rel E 1 1 1 = Fintype.card X - 2 := by
  have hsum := sum_kreinParam h hE 1 1
  rw [Fin.sum_univ_two, kreinParam_zero_left h hE, ite_eq_left rfl, trace_apply_one hE] at hsum
  linarith

/-- In a scheme with one class on at least three points, no `q^k_11` vanishes: `q^0_11 = |X| - 1`
and `q^1_11 = |X| - 2`. -/
private theorem kreinParam_one_one_ne_zero (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hX : 3 ≤ Fintype.card X) :
    ∀ k, kreinParam rel E 1 1 k ≠ 0 := by
  have hX' : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  rw [Fin.forall_fin_two, kreinParam_apply_zero h hE, ite_eq_left rfl, trace_apply_one hE,
    kreinParam_one_one_one h hE]
  exact ⟨ne_of_gt (by linarith), ne_of_gt (by linarith)⟩

-- Equality and inequality of two points are the classes of a scheme on three points, that of the
-- complete graph.
example : IsAssocScheme fun x y : Fin 3 ↦ if x = y then (0 : Fin 2) else 1 :=
  isAssocScheme_ite_eq

-- On three points no `q^k_11` vanishes, and `2 |X| ≤ m_1 (m_1 + 1)` is an equality.
example (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) (hX : Fintype.card X = 3) :
    (∀ k, kreinParam rel E 1 1 k ≠ 0) ∧
      2 * (Fintype.card X : ℝ) = (E 1).trace * ((E 1).trace + 1) := by
  refine ⟨kreinParam_one_one_ne_zero h hE hX.ge, ?_⟩
  rw [trace_apply_one hE, hX]
  norm_num

-- On two points `q^1_11 = 0`, and neither `|X| ≤ m_1 m_1` nor `2 |X| ≤ m_1 (m_1 + 1)` holds.
example (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) (hX : Fintype.card X = 2) :
    kreinParam rel E 1 1 1 = 0 ∧ (E 1).trace * (E 1).trace < Fintype.card X ∧
      (E 1).trace * ((E 1).trace + 1) < 2 * Fintype.card X := by
  rw [kreinParam_one_one_one h hE, trace_apply_one hE, hX]
  norm_num

-- On four points no `q^k_11` vanishes, but `|X| ≤ m_1` fails: `4 > 3`.
example (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E) (hX : Fintype.card X = 4) :
    (∀ k, kreinParam rel E 1 1 k ≠ 0) ∧ (E 1).trace < Fintype.card X := by
  refine ⟨kreinParam_one_one_ne_zero h hE (by omega), ?_⟩
  rw [trace_apply_one hE]
  linarith

end OneClass

end TauCeti
