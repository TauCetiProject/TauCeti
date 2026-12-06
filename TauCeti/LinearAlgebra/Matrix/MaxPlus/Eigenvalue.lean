/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Eigenpair
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.KleenePlus
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.MaximumCycleMean

/-!
# The maximum cycle mean as the greatest max-plus eigenvalue

For a square max-plus matrix `A` over a finite index type, every eigenvalue is a cycle mean
(`Matrix.mem_cycleMeans_of_isEigenpair`). This file proves the converse statement for the
maximum: when the cycle means have a greatest element `μ`, it is an eigenvalue, hence the greatest
eigenvalue of `A`. No irreducibility is needed. The eigenvector is a column of the Kleene plus of
the normalized matrix `B`, obtained by subtracting `μ` from every finite entry: `B` has no closed
walk of positive weight, and its Kleene plus has diagonal entry `0` on a cycle of maximum mean.

When the pattern of finite entries of `A` is irreducible, every eigenvector has all coordinates
finite, so summing the eigenvector inequalities around any closed walk bounds its mean by the
eigenvalue. Hence an irreducible matrix on a nonempty index type has exactly one eigenvalue, its
maximum cycle mean.

## Main results

* `Matrix.isEigenpair_kleenePlus_col_of_apply_self_eq_zero`: without closed walks of positive
  weight, a column of the Kleene plus with diagonal entry `0` is an eigenvector for `0`.
* `Matrix.isGreatest_eigenvalues_of_isGreatest_cycleMeans`: the maximum cycle mean is the
  greatest eigenvalue.
* `Matrix.IsEigenpair.isGreatest_cycleMeans`: an eigenvalue with an eigenvector whose
  coordinates are all finite is the maximum cycle mean.
* `Matrix.IsEigenpair.apply_ne_bot_of_isIrreducible`: eigenvectors of a matrix with irreducible
  pattern have all coordinates finite.
* `Matrix.eigenvalue_eq_maxCycleMean`: a matrix with irreducible pattern on a nonempty index type
  has a maximum cycle mean, which is its only eigenvalue, and all its eigenvectors are finite.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.23 with its proof and
  Remark 3.24, pp. 111–112.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n]

section KleenePlus

variable [DecidableEq n] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- If no closed walk has positive weight, a column of the Kleene plus whose diagonal entry is
`0` is an eigenvector for the eigenvalue `0`. -/
theorem isEigenpair_kleenePlus_col_of_apply_self_eq_zero (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) {i : n} (hi : kleenePlus A i i = 0) :
    A.IsEigenpair 0 fun l ↦ kleenePlus A l i where
  exists_ne_bot := ⟨i, by simp [hi]⟩
  apply_eq l := by
    have hcol : A.mpMulVec (fun l ↦ kleenePlus A l i) l = mpMul A (kleenePlus A) l i := by
      rw [mpMulVec_apply, mpMul_apply]
    have hle : A l i ≤ mpMul A (kleenePlus A) l i := by
      rw [mpMul_apply]
      exact le_sup_of_le (mem_univ i) (by simp [hi])
    rw [hcol, WithBot.coe_zero, zero_add, ← A.mpMul_kleenePlus_sup_self hA l i,
      sup_eq_left.mpr hle]

end KleenePlus

section Irreducible

variable [AddCancelCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
variable {A : Matrix n n (WithBot R)} {μ : R} {x : n → WithBot R}

/-- Every eigenvector of a max-plus matrix whose pattern is irreducible has all coordinates
finite. -/
theorem IsEigenpair.apply_ne_bot_of_isIrreducible (h : A.IsEigenpair μ x)
    (hA : (mpPattern A).IsIrreducible) (i : n) : x i ≠ ⊥ := by
  classical
  obtain ⟨j, hj⟩ := h.exists_ne_bot
  obtain ⟨k, -, hk⟩ := A.isIrreducible_mpPattern_iff.mp hA i j
  exact h.apply_ne_bot_of_mpPow_ne_bot hk hj

omit [IsOrderedAddMonoid R] in
/-- An eigenvalue with an eigenvector whose coordinates are all finite is the maximum cycle
mean. -/
theorem IsEigenpair.isGreatest_cycleMeans [IsOrderedCancelAddMonoid R] (h : A.IsEigenpair μ x)
    (hx : ∀ i, x i ≠ ⊥) : IsGreatest A.cycleMeans μ := by
  classical
  refine ⟨mem_cycleMeans_of_isEigenpair h,
    A.mem_upperBounds_cycleMeans_of_mpPow_apply_self_le fun k i ↦ ?_⟩
  exact (WithBot.add_le_add_iff_right (hx i)).mp (h.mpPow_apply_add_le (k + 1) i i)

end Irreducible

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {A : Matrix n n (WithBot R)} {μ : R} {x : n → WithBot R}

/-- The maximum cycle mean is an eigenvalue. The matrix need not be irreducible. -/
theorem exists_isEigenpair_of_isGreatest_cycleMeans (hμ : IsGreatest A.cycleMeans μ) :
    ∃ x, A.IsEigenpair μ x := by
  classical
  -- Normalize: `B` has maximum cycle mean `0`.
  set B := A.map (· + ((-μ : R) : WithBot R))
  have hB : IsGreatest B.cycleMeans 0 := by
    rw [cycleMeans_map_add, ← add_neg_cancel μ]
    exact Monotone.map_isGreatest (f := (· + -μ)) (fun _ _ h ↦ add_le_add_left h _) hμ
  have hBpow (k : ℕ) (i : n) : B.mpPow (k + 1) i i ≤ 0 := by
    simpa using B.mpPow_apply_self_le_nsmul hB.2 k i
  -- A vertex `i` on a cycle of mean `0` has Kleene-plus diagonal entry `0`.
  obtain ⟨k, i, hk, hki⟩ := B.exists_mpPow_apply_self_eq_of_isGreatest_cycleMeans hB
  have hi : kleenePlus B i i = 0 := le_antisymm (B.kleenePlus_apply_self_nonpos hBpow i)
    (by simpa [hki] using B.mpPow_le_kleenePlus_of_le_card (Nat.succ_pos k) hk i i)
  refine ⟨fun l ↦ kleenePlus B l i, (isEigenpair_map_add_iff (-μ)).mp ?_⟩
  rw [add_neg_cancel]
  exact B.isEigenpair_kleenePlus_col_of_apply_self_eq_zero hBpow hi

/-- If the maximum cycle mean exists, it is the greatest eigenvalue. The matrix need not be
irreducible. -/
theorem isGreatest_eigenvalues_of_isGreatest_cycleMeans (hμ : IsGreatest A.cycleMeans μ) :
    IsGreatest {ν | ∃ x, A.IsEigenpair ν x} μ :=
  ⟨exists_isEigenpair_of_isGreatest_cycleMeans hμ,
    fun _ ⟨_, h⟩ ↦ hμ.2 (mem_cycleMeans_of_isEigenpair h)⟩

/-- If some closed walk has finite weight, the cycle means have a greatest element, and it is the
greatest eigenvalue. -/
theorem exists_isGreatest_cycleMeans_eigenvalues (hA : A.cycleMeans.Nonempty) :
    ∃ μ, IsGreatest A.cycleMeans μ ∧ IsGreatest {ν | ∃ x, A.IsEigenpair ν x} μ := by
  obtain ⟨μ, hμ, -⟩ := A.exists_isGreatest_cycleMeans hA
  exact ⟨μ, hμ, isGreatest_eigenvalues_of_isGreatest_cycleMeans hμ⟩

omit [Fintype n] in
/-- A max-plus matrix whose pattern is irreducible, on a nonempty index type, has a cycle mean. -/
theorem cycleMeans_nonempty_of_isIrreducible [Finite n] [Nonempty n]
    (hA : (mpPattern A).IsIrreducible) : A.cycleMeans.Nonempty := by
  classical
  have := Fintype.ofFinite n
  let i : n := Classical.arbitrary n
  obtain ⟨k, hk, hki⟩ := A.isIrreducible_mpPattern_iff.mp hA i i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact A.cycleMeans_nonempty_iff.mpr ⟨k, i, hki⟩

/-- **The eigenvalue of an irreducible max-plus matrix.** If the pattern of finite entries of `A`
is irreducible and the index type is nonempty, then the maximum cycle mean `μ` exists, `μ` is the
only eigenvalue of `A`, and every eigenvector of `A` has all coordinates finite. -/
theorem eigenvalue_eq_maxCycleMean [Nonempty n] (hA : (mpPattern A).IsIrreducible) :
    ∃ μ, IsGreatest A.cycleMeans μ ∧ {ν | ∃ x, A.IsEigenpair ν x} = {μ} ∧
      ∀ ν x, A.IsEigenpair ν x → ∀ i, x i ≠ ⊥ := by
  obtain ⟨μ, hμ, -⟩ := A.exists_isGreatest_cycleMeans (cycleMeans_nonempty_of_isIrreducible hA)
  refine ⟨μ, hμ, Set.eq_singleton_iff_unique_mem.mpr
    ⟨exists_isEigenpair_of_isGreatest_cycleMeans hμ, ?_⟩,
    fun _ _ h ↦ h.apply_ne_bot_of_isIrreducible hA⟩
  rintro ν ⟨x, h⟩
  exact (h.isGreatest_cycleMeans (h.apply_ne_bot_of_isIrreducible hA)).unique hμ

end Matrix
