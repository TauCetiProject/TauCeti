/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Shortest recurrences for Markov parameters

A realization gives a common scalar recurrence for all the matrix entries by
Cayley–Hamilton. Conversely, when there is at most one output, each column of
the response can itself serve as an initial state in the solution space of the
recurrence. The state transition is the forward shift and the output reads
the zeroth term. Transposition handles the single-input case.

Thus the least recurrence order equals the least state dimension if either
channel set is subsingleton. This includes the zero-state realization, and
the other channel set need not be finite.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Corollary 6.6.6.
-/

public section

open Module Polynomial
open scoped Matrix

namespace LinearRecurrence

variable {R : Type*} [CommSemiring R] (E : LinearRecurrence R)

/-- The forward shift on solutions of a linear recurrence. -/
def solutionShift : End R E.solSpace :=
  (LinearMap.funLeft R R Nat.succ).restrict fun u hu ↦ by
    rw [← E.is_sol_iff_mem_solSpace] at hu ⊢
    intro k
    change u (k + E.order + 1) = ∑ j, E.coeffs j * u (k + j + 1)
    simpa only [Nat.add_right_comm k 1] using hu (k + 1)

/-- Advancing a solution by `k` steps shifts every index by `k`. -/
@[simp]
theorem solutionShift_pow_apply (k : ℕ) (u : E.solSpace) (i : ℕ) :
    ((E.solutionShift ^ k) u).val i = u.val (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((E.solutionShift ^ k) u).val (i + 1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

/-- In the initial-value basis the transition matrix shifts the solution, and
evaluation at index zero reads off the requested term. -/
theorem sum_solutionShift_pow_repr (k : ℕ) (u : E.solSpace) :
    let A := LinearMap.toMatrix E.basis E.basis E.solutionShift
    ∑ i, (E.basis i).val 0 * (A ^ k *ᵥ ⇑(E.basis.repr u)) i = u.val k := by
  dsimp only
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_mulVec_repr]
  have h := congrArg (fun v : E.solSpace ↦ v.val 0)
    (E.basis.sum_repr ((E.solutionShift ^ k) u))
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, solutionShift_pow_apply, zero_add] using h

end LinearRecurrence

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {u : ℕ → V} {r : ℕ}

/-- If no scalar recurrence of order below `r` holds for a sequence, its first
`r` translates are linearly independent. This holds for arbitrary vector-valued
sequences, not only Markov parameters. -/
theorem linearIndependent_shifts_of_le_recurrence_order
    (h : ∀ (d : ℕ) (a : Fin d → K), (∀ k, u (k + d) = ∑ j, a j • u (k + j)) → r ≤ d) :
    LinearIndependent K (fun i : Fin r ↦ fun k : ℕ ↦ u (k + i)) := by
  induction r with
  | zero => exact linearIndependent_empty_type
  | succ r ih =>
    rw [linearIndependent_finSucc']
    refine ⟨ih (fun d a ha ↦ Nat.le_of_succ_le (h d a ha)), ?_⟩
    intro hm
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    apply Nat.not_succ_le_self r
    apply h r a
    intro k
    simpa only [Finset.sum_apply, Pi.smul_apply, Fin.init, Fin.val_castSucc,
      Fin.val_last] using (congrFun ha k).symm

/-- The coefficients at a least recurrence order are unique. -/
theorem eq_of_le_recurrence_order
    (h : ∀ (d : ℕ) (a : Fin d → K), (∀ k, u (k + d) = ∑ j, a j • u (k + j)) → r ≤ d)
    {a b : Fin r → K} (ha : ∀ k, u (k + r) = ∑ j, a j • u (k + j))
    (hb : ∀ k, u (k + r) = ∑ j, b j • u (k + j)) : a = b := by
  have hi := linearIndependent_shifts_of_le_recurrence_order (K := K) (u := u) (r := r) h
  rw [Fintype.linearIndependent_iff] at hi
  have hz : ∑ i, (a i - b i) • (fun k : ℕ ↦ u (k + i)) = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      ← ha, ← hb, sub_self, Pi.zero_apply]
  exact funext fun i ↦ sub_eq_zero.mp (hi (fun j ↦ a j - b j) hz i)

end TauCeti

namespace Matrix

variable {R m n p : Type*} {M : ℕ → Matrix p m R} {d : ℕ} {a : Fin d → R}

/-- **Realization from scalar recurrences with at most one output.** Use the response
to each input as an initial state in the common solution space. -/
theorem exists_mul_pow_mul_of_recurrence_of_subsingleton_output [CommSemiring R]
    [Subsingleton p] (h : ∀ k, M (k + d) = ∑ j, a j • M (k + j)) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      ∀ k : ℕ, C * A ^ k * B = M k := by
  cases isEmpty_or_nonempty p with
  | inl hp => exact ⟨0, 0, 0, fun _ ↦ Subsingleton.elim _ _⟩
  | inr hp =>
    obtain ⟨i⟩ := hp
    let E : LinearRecurrence R := ⟨d, a⟩
    have hs (j : m) : E.IsSolution (fun k ↦ M k i j) := by
      intro k
      simpa only [E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun D ↦ D i j) (h k)
    let u (j : m) : E.solSpace := ⟨fun k ↦ M k i j, hs j⟩
    refine ⟨LinearMap.toMatrix E.basis E.basis E.solutionShift,
      of fun r j ↦ E.basis.repr (u j) r, of fun _ r ↦ (E.basis r).val 0, fun k ↦ ?_⟩
    rw [Matrix.mul_assoc]
    ext i' j
    rw [Subsingleton.elim i' i]
    exact E.sum_solutionShift_pow_repr k (u j)

/-- **Realization in the recurrence order.** It suffices for one of the two
channel sets to be subsingleton. The other one is arbitrary. -/
theorem exists_mul_pow_mul_of_recurrence [CommSemiring R]
    (hmp : Subsingleton m ∨ Subsingleton p) (h : ∀ k, M (k + d) = ∑ j, a j • M (k + j)) :
    ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
      ∀ k : ℕ, C * A ^ k * B = M k := by
  rcases hmp with hm | hp
  · have ht (k : ℕ) : (M (k + d))ᵀ = ∑ j, a j • (M (k + j))ᵀ := by
      rw [h, transpose_sum]
      simp only [transpose_smul]
    obtain ⟨A, B, C, hA⟩ := exists_mul_pow_mul_of_recurrence_of_subsingleton_output
      (M := fun k ↦ (M k)ᵀ) ht
    refine ⟨Aᵀ, Cᵀ, Bᵀ, fun k ↦ ?_⟩
    simpa only [transpose_mul, transpose_pow, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose (hA k)
  · exact exists_mul_pow_mul_of_recurrence_of_subsingleton_output h

/-- **Cayley–Hamilton recurrence for Markov parameters.** This direction allows
arbitrary input and output sets and does not require minimality. -/
theorem mul_pow_mul_recurrence_charpoly [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) (k : ℕ) :
    C * A ^ (k + Fintype.card n) * B =
      ∑ j : Fin (Fintype.card n), -(A.charpoly.coeff j) • (C * A ^ (k + j.val) * B) := by
  nontriviality R
  have h := A.aeval_self_charpoly
  have hsum := A.charpoly_monic.as_sum
  rw [charpoly_natDegree_eq_dim, ← Fin.sum_univ_eq_sum_range] at hsum
  conv_lhs at h => rw [hsum]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
    add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib, ← neg_smul] at h
  rw [pow_add, h]
  simp only [pow_add, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

variable {K : Type*} [Field K] {S : ℕ → Matrix p m K} {r : ℕ}

/-- **Least recurrence order equals McMillan degree with at most one input or
at most one output.** The coefficients are unique, and are the negatives of
the lower coefficients of every minimal state matrix's characteristic polynomial. -/
theorem isLeast_recurrence_order_of_isLeast_realization
    (hmp : Subsingleton m ∨ Subsingleton p)
    (h : IsLeast {n : ℕ | ∃ (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) m K)
      (C : Matrix p (Fin n) K), ∀ k : ℕ, C * A ^ k * B = S k} r) :
    IsLeast {d : ℕ | ∃ a : Fin d → K, ∀ k, S (k + d) = ∑ j, a j • S (k + j)} r ∧
    (∀ a b : Fin r → K, (∀ k, S (k + r) = ∑ j, a j • S (k + j)) →
      (∀ k, S (k + r) = ∑ j, b j • S (k + j)) → a = b) ∧
    ∀ (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K),
      (∀ k : ℕ, C * A ^ k * B = S k) →
        ∀ k, S (k + r) = ∑ j : Fin r, -(A.charpoly.coeff j) • S (k + j) := by
  have lower (d : ℕ) (a : Fin d → K) (ha : ∀ k, S (k + d) = ∑ j, a j • S (k + j)) : r ≤ d :=
    h.2 (exists_mul_pow_mul_of_recurrence hmp ha)
  have recA (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin r) m K) (C : Matrix p (Fin r) K)
      (hA : ∀ k : ℕ, C * A ^ k * B = S k) (k : ℕ) :
      S (k + r) = ∑ j : Fin r, -(A.charpoly.coeff j) • S (k + j) := by
    have hm := mul_pow_mul_recurrence_charpoly A B C k
    rw [Fintype.card_fin] at hm
    simpa only [hA] using hm
  obtain ⟨A, B, C, hA⟩ := h.1
  exact ⟨⟨⟨_, recA A B C hA⟩, fun _ ⟨a, ha⟩ ↦ lower _ a ha⟩,
    fun _ _ ↦ TauCeti.eq_of_le_recurrence_order (u := S) lower, recA⟩

end Matrix
