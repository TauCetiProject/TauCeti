/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.Cyclicity
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Eigenvalue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples for max-plus eigenvalues

Max-plus matrices over `ℝ` that test the eigenvalue theorems
`Matrix.mem_cycleMeans_of_isEigenpair`, `Matrix.isGreatest_eigenvalues_of_isGreatest_cycleMeans`
and `Matrix.eigenvalue_eq_maxCycleMean`.

* The vector with all coordinates `⊥` satisfies `A ⊗ x = μ + x` for every matrix and every `μ`,
  so an eigenvector must have a finite coordinate.
* `epsilon = (ε)` sends every vector to `(ε)`. It has no cycle mean and no real eigenvalue: `ε`
  is not admitted as an eigenvalue, and the hypothesis that some cycle mean exists cannot be
  dropped from `Matrix.exists_isGreatest_cycleMeans_eigenvalues`.
* The diagonal matrices `diagTwo a b = [[a, ε], [ε, b]]` have the cycle means and the eigenvalues
  `a` and `b`, with eigenvectors `(0, ε)` and `(ε, 0)`. So `diag(0, 1)` has the two eigenvalues
  `0` and `1`, the greatest being its maximum cycle mean `1`, and `[[1, ε], [ε, 2]]` (Baccelli,
  Cohen, Olsder and Quadrat, Example 3.26) has the eigenvalues `1` and `2`. Their patterns are not
  irreducible: an irreducible matrix has a single eigenvalue and finite eigenvectors.
* The loop `(3)`, the swap `[[ε, 0], [0, ε]]` and `[[0, 1], [1, ε]]` are irreducible, with the
  single eigenvalues `3`, `0` and `1`.
* `irreducibleThree = [[1, -2, ε], [ε, ε, 3], [0, ε, -1]]` is irreducible, with cycle means `1`
  (the loop at the first index), `-1` (the loop at the last index) and `1 / 3` (the three-cycle).
  Its only eigenvalue is `1`, with eigenvector `(0, 1, -1)`.
* On the empty index type the pattern is irreducible, vacuously, but there is no eigenvalue: the
  nonemptiness hypothesis of `Matrix.eigenvalue_eq_maxCycleMean` cannot be dropped.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.23, Remark 3.24 and Example 3.26,
  pp. 111–112.
-/

public section

namespace TauCeti.MaxPlus.Examples

open Matrix

/-! ### The vector of `⊥` entries -/

/-- The vector with all coordinates `⊥` satisfies the eigenvector equation `A ⊗ x = μ + x` for
every max-plus matrix `A` and every `μ`: both sides are `⊥` everywhere. -/
theorem mpMulVec_bot_eq_add {n : Type*} [Fintype n] (A : Matrix n n (WithBot ℝ)) (μ : ℝ) :
    A.mpMulVec (fun _ ↦ ⊥) = fun _ ↦ (μ : WithBot ℝ) + ⊥ := by
  ext i
  simp [mpMulVec_apply]

/-- The vector with all coordinates `⊥` is not an eigenvector. -/
theorem not_isEigenpair_bot {n : Type*} [Fintype n] (A : Matrix n n (WithBot ℝ)) (μ : ℝ) :
    ¬A.IsEigenpair μ fun _ ↦ ⊥ :=
  fun h ↦ h.exists_ne_bot.elim fun _ hi ↦ hi rfl

/-! ### The matrix `(ε)` -/

/-- The one-index matrix `(ε)`, whose only entry is `⊥`. -/
def epsilon : Matrix (Fin 1) (Fin 1) (WithBot ℝ) :=
  of fun _ _ ↦ ⊥

@[simp]
theorem epsilon_apply (i j : Fin 1) : epsilon i j = ⊥ :=
  (rfl)

/-- The matrix `(ε)` sends every vector to `(ε)`, in particular the vector `(0)`. -/
theorem mpMulVec_epsilon (x : Fin 1 → WithBot ℝ) : epsilon.mpMulVec x = fun _ ↦ ⊥ := by
  ext i
  simp [mpMulVec_apply]

/-- The matrix `(ε)` has no closed walk of finite weight. -/
@[simp]
theorem cycleMeans_epsilon : epsilon.cycleMeans = ∅ :=
  Set.eq_empty_of_forall_notMem fun μ hμ ↦ by
    obtain ⟨k, c, hc⟩ := (mem_cycleMeans_iff _ μ).mp hμ
    exact (cycleWeight_ne_bot_iff _ c).mp (hc ▸ WithBot.coe_ne_bot) 0 (epsilon_apply _ _)

/-- The matrix `(ε)` has no real eigenvalue. -/
theorem not_isEigenpair_epsilon (μ : ℝ) (x : Fin 1 → WithBot ℝ) : ¬epsilon.IsEigenpair μ x :=
  fun h ↦ by simpa using mem_cycleMeans_of_isEigenpair h

/-- The pattern of finite entries of `(ε)` is not irreducible. -/
theorem not_isIrreducible_mpPattern_epsilon : ¬epsilon.mpPattern.IsIrreducible := fun h ↦ by
  obtain ⟨μ, hμ⟩ := cycleMeans_nonempty_of_isIrreducible h
  simp at hμ

/-! ### Two-index diagonal matrices -/

/-- The diagonal max-plus matrix `[[a, ε], [ε, b]]`. -/
def diagTwo (a b : ℝ) : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![(a : WithBot ℝ), ⊥; ⊥, (b : WithBot ℝ)]

/-- Unfolds `diagTwo`. -/
theorem diagTwo_def (a b : ℝ) : diagTwo a b = !![(a : WithBot ℝ), ⊥; ⊥, (b : WithBot ℝ)] :=
  (rfl)

/-- A closed walk of finite weight in `diagTwo a b` stays at its first index. -/
private theorem eq_of_cycleWeight_diagTwo_ne_bot {a b : ℝ} {k : ℕ} {c : Fin (k + 1) → Fin 2}
    (hc : (diagTwo a b).cycleWeight c ≠ ⊥) (t : Fin (k + 1)) : c t = c 0 := by
  have hstep (s : Fin (k + 1)) : c (s + 1) = c s := by
    have hs := (cycleWeight_ne_bot_iff _ c).mp hc s
    by_contra hne
    revert hs hne
    generalize c s = u
    generalize c (s + 1) = v
    fin_cases u <;> fin_cases v <;> simp [diagTwo_def]
  induction t using Fin.induction with
  | zero => rfl
  | succ s ih => rw [← Fin.coeSucc_eq_succ, hstep, ih]

/-- The cycle means of `diagTwo a b` are its two loop weights. -/
theorem cycleMeans_diagTwo (a b : ℝ) : (diagTwo a b).cycleMeans = {a, b} := by
  ext μ
  constructor
  · intro hμ
    obtain ⟨k, c, hc⟩ := (mem_cycleMeans_iff _ μ).mp hμ
    have hconst := eq_of_cycleWeight_diagTwo_ne_bot (hc ▸ WithBot.coe_ne_bot)
    have hweight : (diagTwo a b).cycleWeight c = (k + 1) • diagTwo a b (c 0) (c 0) := by
      simp [cycleWeight_def, hconst]
    have hdiag (i : Fin 2) : diagTwo a b i i = ↑(![a, b] i) := by
      fin_cases i <;> simp [diagTwo_def]
    rw [hweight, hdiag, ← WithBot.coe_nsmul, WithBot.coe_inj] at hc
    rw [← nsmul_right_injective k.succ_ne_zero hc]
    generalize c 0 = i
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact mem_cycleMeans_of_apply_self_eq (i := 0) (by simp [diagTwo_def])
    · exact mem_cycleMeans_of_apply_self_eq (i := 1) (by simp [diagTwo_def])

/-- The vector `(0, ε)` is an eigenvector of `diagTwo a b` for the eigenvalue `a`. -/
theorem isEigenpair_diagTwo_left (a b : ℝ) : (diagTwo a b).IsEigenpair a ![0, ⊥] := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;> simp [mpMulVec_apply, diagTwo_def, Finset.univ_fin2]

/-- The vector `(ε, 0)` is an eigenvector of `diagTwo a b` for the eigenvalue `b`. -/
theorem isEigenpair_diagTwo_right (a b : ℝ) : (diagTwo a b).IsEigenpair b ![⊥, 0] := by
  refine ⟨⟨1, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;> simp [mpMulVec_apply, diagTwo_def, Finset.univ_fin2]

/-- The eigenvalues of `diagTwo a b` are its two loop weights. -/
theorem eigenvalues_diagTwo (a b : ℝ) :
    {ν | ∃ x, (diagTwo a b).IsEigenpair ν x} = {a, b} := by
  ext ν
  constructor
  · rintro ⟨x, h⟩
    rw [← cycleMeans_diagTwo]
    exact mem_cycleMeans_of_isEigenpair h
  · rintro (rfl | rfl)
    exacts [⟨_, isEigenpair_diagTwo_left ν b⟩, ⟨_, isEigenpair_diagTwo_right a ν⟩]

/-- The pattern of finite entries of `diagTwo a b` is not irreducible: its eigenvector `(0, ε)`
has the coordinate `⊥`. -/
theorem not_isIrreducible_mpPattern_diagTwo (a b : ℝ) :
    ¬(diagTwo a b).mpPattern.IsIrreducible := fun h ↦
  (isEigenpair_diagTwo_left a b).apply_ne_bot_of_isIrreducible h 1 (by simp)

/-- `diag(0, 1)` has the two eigenvalues `0` and `1`. -/
example : {ν | ∃ x, (diagTwo 0 1).IsEigenpair ν x} = {0, 1} :=
  eigenvalues_diagTwo 0 1

/-- The greatest eigenvalue of `diag(0, 1)` is its maximum cycle mean `1`. -/
example : IsGreatest {ν | ∃ x, (diagTwo 0 1).IsEigenpair ν x} 1 := by
  refine isGreatest_eigenvalues_of_isGreatest_cycleMeans ?_
  rw [cycleMeans_diagTwo]
  exact ⟨by simp, by simp [upperBounds]⟩

/-- `[[1, ε], [ε, 2]]`, Baccelli, Cohen, Olsder and Quadrat, Example 3.26, has the two
eigenvalues `1` and `2`. -/
example : {ν | ∃ x, (diagTwo 1 2).IsEigenpair ν x} = {1, 2} :=
  eigenvalues_diagTwo 1 2

/-! ### Irreducible matrices with one or two indices -/

/-- The vector `(0)` is an eigenvector of the loop `(3)` for the eigenvalue `3`. -/
theorem isEigenpair_positiveLoop : positiveLoop.IsEigenpair 3 fun _ ↦ 0 := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  simp [mpMulVec_apply]

/-- The pattern of finite entries of the loop `(3)` is irreducible. -/
theorem isIrreducible_mpPattern_positiveLoop : positiveLoop.mpPattern.IsIrreducible :=
  (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ⟨1, one_pos, by simp⟩

/-- The only eigenvalue of the loop `(3)` is `3`. -/
theorem eigenvalues_positiveLoop : {ν | ∃ x, positiveLoop.IsEigenpair ν x} = {3} :=
  isEigenpair_positiveLoop.eigenvalues_eq_singleton isIrreducible_mpPattern_positiveLoop

/-- The only eigenvalue of the swap is `0`. -/
theorem eigenvalues_swap : {ν | ∃ x, swap.IsEigenpair ν x} = {0} :=
  isEigenpair_swap.eigenvalues_eq_singleton isIrreducible_mpPattern_swap

/-- The only eigenvalue of `[[0, 1], [1, ε]]` is `1`. -/
theorem eigenvalues_vanDerWoudeOlsder : {ν | ∃ x, vanDerWoudeOlsder.IsEigenpair ν x} = {1} :=
  isEigenpair_vanDerWoudeOlsder.eigenvalues_eq_singleton isIrreducible_mpPattern_vanDerWoudeOlsder

/-! ### An irreducible three-index matrix -/

/-- The matrix `[[1, -2, ε], [ε, ε, 3], [0, ε, -1]]`: loops of weights `1` and `-1` at the first
and last index, and the three-cycle `0 → 1 → 2 → 0` of weight `1`. -/
def irreducibleThree : Matrix (Fin 3) (Fin 3) (WithBot ℝ) :=
  !![1, ((-2 : ℝ) : WithBot ℝ), ⊥; ⊥, ⊥, 3; 0, ⊥, ((-1 : ℝ) : WithBot ℝ)]

/-- Unfolds `irreducibleThree`. -/
theorem irreducibleThree_def : irreducibleThree =
    !![1, ((-2 : ℝ) : WithBot ℝ), ⊥; ⊥, ⊥, 3; 0, ⊥, ((-1 : ℝ) : WithBot ℝ)] :=
  (rfl)

/-- The second power of `irreducibleThree`. -/
theorem mpPow_irreducibleThree_two : mpPow irreducibleThree 2 =
    !![2, ((-1 : ℝ) : WithBot ℝ), 1;
      3, ⊥, 2;
      1, ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpPow_succ, mpMul_apply, irreducibleThree_def, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;> norm_num

/-- The third power of `irreducibleThree`: every entry is finite. -/
theorem mpPow_irreducibleThree_three : mpPow irreducibleThree 3 =
    !![3, 0, 2; 4, 1, 1; 2, ((-1 : ℝ) : WithBot ℝ), 1] := by
  rw [mpPow_succ, mpPow_irreducibleThree_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, irreducibleThree_def, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;>
    norm_num [← WithBot.coe_ofNat]

/-- The pattern of finite entries of `irreducibleThree` is irreducible. -/
theorem isIrreducible_mpPattern_irreducibleThree : irreducibleThree.mpPattern.IsIrreducible := by
  refine (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ⟨3, three_pos, ?_⟩
  rw [mpPow_irreducibleThree_three]
  fin_cases i <;> fin_cases j <;> simp

/-- The vector `(0, 1, -1)` is an eigenvector of `irreducibleThree` for the eigenvalue `1`. -/
theorem isEigenpair_irreducibleThree :
    irreducibleThree.IsEigenpair 1 ![0, 1, ((-1 : ℝ) : WithBot ℝ)] := by
  refine ⟨⟨0, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;>
    simp [mpMulVec_apply, irreducibleThree_def, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add]
  norm_num

/-- The maximum cycle mean of `irreducibleThree` is `1`. -/
theorem isGreatest_cycleMeans_irreducibleThree : IsGreatest irreducibleThree.cycleMeans 1 :=
  isEigenpair_irreducibleThree.isGreatest_cycleMeans fun i ↦ by fin_cases i <;> simp

/-- The loop at the last index of `irreducibleThree` has mean `-1`. -/
theorem neg_one_mem_cycleMeans_irreducibleThree : -1 ∈ irreducibleThree.cycleMeans :=
  mem_cycleMeans_of_apply_self_eq (i := 2) (by simp [irreducibleThree_def])

/-- The three-cycle of `irreducibleThree` has mean `1 / 3`. -/
theorem one_div_three_mem_cycleMeans_irreducibleThree : 1 / 3 ∈ irreducibleThree.cycleMeans := by
  refine irreducibleThree.mem_cycleMeans_of_mpPow_apply_self_eq (k := 2) (i := 1) ?_
  rw [mpPow_irreducibleThree_three]
  norm_num

/-- The only eigenvalue of `irreducibleThree` is `1`. -/
theorem eigenvalues_irreducibleThree : {ν | ∃ x, irreducibleThree.IsEigenpair ν x} = {1} :=
  isEigenpair_irreducibleThree.eigenvalues_eq_singleton isIrreducible_mpPattern_irreducibleThree

/-! ### The empty index type -/

/-- On the empty index type, the pattern of every max-plus matrix is irreducible, vacuously. -/
theorem isIrreducible_mpPattern_fin_zero (A : Matrix (Fin 0) (Fin 0) (WithBot ℝ)) :
    A.mpPattern.IsIrreducible :=
  (isIrreducible_mpPattern_iff _).mpr fun i ↦ i.elim0

/-- On the empty index type, no max-plus matrix has an eigenvalue. -/
theorem eigenvalues_fin_zero (A : Matrix (Fin 0) (Fin 0) (WithBot ℝ)) :
    {ν | ∃ x, A.IsEigenpair ν x} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ ↦ by simpa using mem_cycleMeans_of_isEigenpair h

end TauCeti.MaxPlus.Examples
