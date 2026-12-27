/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Data.Matrix.LineSum.Component
public import TauCeti.Data.Matrix.TotalSupport
import TauCeti.GroupTheory.Perm.Basic

/-!
# Sums of permutation matrices

A square matrix of natural numbers all of whose row and column sums are equal to `r` is a sum of
`r` permutation matrices. This is the integral form of Birkhoff's theorem on doubly stochastic
matrices, and it is equivalent to König's theorem that a regular bipartite multigraph is a union of
perfect matchings.

For `r = 2` the matrix is `P_σ + P_τ` for two permutations `σ` and `τ`, and its components in the
sense of `Matrix.IsLineSumComponent` can be read off the permutation `σ⁻¹ * τ`: they are the pairs
`(S, σ(S))` for the nonempty sets `S` of rows with `σ(S) = τ(S)`, the irreducible ones being those
for which `S` is a cycle of `σ⁻¹ * τ`. In particular, for a nonempty set of rows, `P_σ + P_τ` is
irreducible exactly when `σ⁻¹ * τ` is a single cycle on all the rows, and then it determines the
unordered pair `{σ, τ}`. This is what makes it possible to count the irreducible matrices with line
sum two.

## Main results

* `Matrix.HasMarginals.hasTotalSupport`: a nonempty matrix of natural numbers with constant nonzero
  line sums has total support.
* `Matrix.hasMarginals_iff_exists_eq_sum_permMatrix`: the matrices of natural numbers with all line
  sums equal to `r` are the sums of `r` permutation matrices.
* `Matrix.hasMarginals_two_iff_exists_eq_permMatrix_add_permMatrix`: the case `r = 2`.
* `Matrix.isLineSumComponent_permMatrix_add_permMatrix_iff`: the components of `P_σ + P_τ`.
* `Matrix.isIrreducibleLineSumComponent_permMatrix_add_permMatrix_iff`: its irreducible components.
* `Equiv.Perm.IsCycleOn.permMatrix_add_permMatrix_eq_iff`: if `σ⁻¹ * τ` is a single cycle, then
  `P_σ + P_τ` determines the unordered pair `{σ, τ}`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, the discussion
  preceding Proposition 5.5.10.
* The statements for line sum two, and the proofs that a matrix with line sum two is a sum of two
  permutation matrices and that an irreducible one determines them, are adapted from
  `EnumerativeCombinatorics/ExponentialFormula/LineSumTwo.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`). The existence of a permutation along which the
  entries are nonzero is adapted from `exists_perm_one_le_of_isMagicSquare` in
  `EnumerativeCombinatorics/Polyhedral/MagicSquare.lean` there.
-/

public section

open Finset Equiv

namespace Matrix

variable {n : Type*} [DecidableEq n]

section Decomposition

variable [Fintype n] {A : Matrix n n ℕ} {r : ℕ}

omit [DecidableEq n] in
/-- A nonempty square matrix of natural numbers whose line sums are all equal to `r ≠ 0` has total
support: every nonzero entry lies on a permutation diagonal of nonzero entries. -/
theorem HasMarginals.hasTotalSupport [Nonempty n]
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) : A.HasTotalSupport := by
  classical
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ _ _).1 hA
  -- Dividing by `r` gives a doubly stochastic matrix with the same zero pattern.
  have hP : (of fun i j => (A i j : ℚ) / r) ∈ doublyStochastic ℚ n :=
    mem_doublyStochastic_iff_sum.2 ⟨fun i j => by simp only [of_apply]; positivity,
      fun i => by simp only [of_apply, ← sum_div, ← Nat.cast_sum, hrow i, div_self hr'],
      fun j => by simp only [of_apply, ← sum_div, ← Nat.cast_sum, hcol j, div_self hr']⟩
  simpa [hasTotalSupport_iff, ← Matrix.ext_iff, hr] using hasTotalSupport_of_mem_doublyStochastic hP

omit [DecidableEq n] in
/-- If the line sums of a square matrix of natural numbers are all equal to `r ≠ 0`, then there is a
permutation along which all entries are nonzero. -/
theorem HasMarginals.exists_perm_forall_apply_ne_zero
    (hA : A.HasMarginals (fun _ => r) (fun _ => r)) (hr : r ≠ 0) :
    ∃ σ : Perm n, ∀ i, A i (σ i) ≠ 0 := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, isEmptyElim⟩
  · obtain ⟨j, hj⟩ := (hA.biTotal_ne_zero (fun _ => hr) fun _ => hr).1 (Classical.arbitrary n)
    obtain ⟨σ, -, hσ⟩ := (hasTotalSupport_iff.1 (hA.hasTotalSupport hr)).2 _ _ hj
    exact ⟨σ, hσ⟩

/-- **Matrices with constant line sums are sums of permutation matrices**: the row and column sums
of a square matrix of natural numbers are all equal to `r` exactly when it is a sum of `r`
permutation matrices. -/
theorem hasMarginals_iff_exists_eq_sum_permMatrix :
    A.HasMarginals (fun _ => r) (fun _ => r) ↔
      ∃ σ : Fin r → Perm n, A = ∑ k, (σ k).permMatrix ℕ := by
  have hsucc (r : ℕ) : (fun _ : n => r + 1) = 1 + fun _ => r := funext fun _ => add_comm _ _
  induction r generalizing A with
  | zero =>
    simp only [hasMarginals_def, sum_eq_zero_iff, mem_univ, true_imp_iff, univ_eq_empty, sum_empty,
      exists_const, ← Matrix.ext_iff, Matrix.zero_apply]
    exact ⟨fun h => h.1, fun h => ⟨h, fun j i => h i j⟩⟩
  | succ r ih =>
    simp only [Fin.exists_fin_succ_pi, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨fun hA => ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := hA.exists_perm_forall_apply_ne_zero r.succ_ne_zero
      -- Subtracting the permutation matrix of `σ` leaves a matrix with line sums `r`.
      obtain ⟨B, rfl⟩ : ∃ B, A = σ.permMatrix ℕ + B := by
        refine ⟨A - σ.permMatrix ℕ, Matrix.ext fun i j => ?_⟩
        have := hσ i
        simp only [Matrix.add_apply, Matrix.sub_apply, PEquiv.toMatrix_toPEquiv_apply,
          Pi.single_apply]
        grind
      rw [hsucc] at hA
      obtain ⟨τ, rfl⟩ := ih.1 (σ.hasMarginals_toMatrix_toPEquiv.add_iff_right.1 hA)
      exact ⟨σ, τ, rfl⟩
    · rintro ⟨σ, τ, rfl⟩
      rw [hsucc]
      exact σ.hasMarginals_toMatrix_toPEquiv.add (ih.2 ⟨τ, rfl⟩)

/-- The row and column sums of a square matrix of natural numbers are all equal to `2` exactly when
it is a sum of two permutation matrices. -/
theorem hasMarginals_two_iff_exists_eq_permMatrix_add_permMatrix :
    A.HasMarginals (fun _ => 2) (fun _ => 2) ↔
      ∃ σ τ : Perm n, A = σ.permMatrix ℕ + τ.permMatrix ℕ := by
  rw [hasMarginals_iff_exists_eq_sum_permMatrix]
  simp only [Fin.sum_univ_two]
  exact ⟨fun ⟨σ, h⟩ => ⟨σ 0, σ 1, h⟩, fun ⟨σ, τ, h⟩ => ⟨![σ, τ], h⟩⟩

end Decomposition

section LineSumTwo

variable {σ τ σ' τ' : Perm n} {S T : Finset n}

/-- The row and column sums of a sum of two permutation matrices are equal to `2`. -/
theorem hasMarginals_permMatrix_add_permMatrix [Fintype n] :
    (σ.permMatrix ℕ + τ.permMatrix ℕ).HasMarginals (fun _ => 2) (fun _ => 2) :=
  hasMarginals_two_iff_exists_eq_permMatrix_add_permMatrix.2 ⟨σ, τ, rfl⟩

/-- **The components of a sum of two permutation matrices**: `(S, T)` is a component of `P_σ + P_τ`
for the line sum `2` exactly when `S` is nonempty and `σ(S) = T = τ(S)`. -/
@[simp]
theorem isLineSumComponent_permMatrix_add_permMatrix_iff :
    (σ.permMatrix ℕ + τ.permMatrix ℕ).IsLineSumComponent 2 S T ↔
      S.Nonempty ∧ S.map σ.toEmbedding = T ∧ S.map τ.toEmbedding = T := by
  have hrow (i : n) : ∑ j ∈ T, (σ.permMatrix ℕ + τ.permMatrix ℕ) i j = 2 ↔ σ i ∈ T ∧ τ i ∈ T := by
    simp only [Matrix.add_apply, sum_add_distrib, PEquiv.toMatrix_toPEquiv_apply, sum_pi_single']
    grind
  have hcol (j : n) :
      ∑ i ∈ S, (σ.permMatrix ℕ + τ.permMatrix ℕ) i j = 2 ↔ σ.symm j ∈ S ∧ τ.symm j ∈ S := by
    simp only [Matrix.add_apply, sum_add_distrib, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply,
      ← Equiv.symm_apply_eq, sum_ite_eq]
    grind
  simp only [isLineSumComponent_iff, hrow, hcol]
  refine and_congr_right fun _ => ⟨fun ⟨hcard, h, _⟩ => ?_, ?_⟩
  · have hmap (e : Perm n) (he : ∀ i ∈ S, e i ∈ T) : S.map e.toEmbedding = T :=
      eq_of_subset_of_card_le (subset_iff.2 (forall_mem_map.2 he)) (by rw [card_map, hcard])
    exact ⟨hmap σ fun i hi => (h i hi).1, hmap τ fun i hi => (h i hi).2⟩
  · rintro ⟨rfl, h⟩
    refine ⟨(card_map _).symm, fun i hi => ⟨by simpa, ?_⟩, fun j hj => ⟨by simpa using hj, ?_⟩⟩
    · simpa [← h] using hi
    · simpa [← h] using hj

/-- **The irreducible components of a sum of two permutation matrices**: `(S, T)` is an irreducible
component of `P_σ + P_τ` for the line sum `2` exactly when `S` is a cycle of `σ⁻¹ * τ`, where a
fixed point counts as a cycle, and `T = σ(S)`. -/
@[simp]
theorem isIrreducibleLineSumComponent_permMatrix_add_permMatrix_iff :
    (σ.permMatrix ℕ + τ.permMatrix ℕ).IsIrreducibleLineSumComponent 2 S T ↔
      S.Nonempty ∧ (σ⁻¹ * τ).IsCycleOn S ∧ S.map σ.toEmbedding = T := by
  -- The components are the pairs `(S, σ(S))` with `S` nonempty and invariant under `σ⁻¹ * τ`.
  have hcomp (S T : Finset n) : (σ.permMatrix ℕ + τ.permMatrix ℕ).IsLineSumComponent 2 S T ↔
      S.Nonempty ∧ (∀ i, (σ⁻¹ * τ) i ∈ S ↔ i ∈ S) ∧ S.map σ.toEmbedding = T := by
    rw [isLineSumComponent_permMatrix_add_permMatrix_iff]
    refine and_congr_right fun _ => ?_
    rw [and_comm]
    refine and_congr_left ?_
    rintro rfl
    rw [Finset.ext_iff, τ.surjective.forall]
    simp [Perm.inv_def, iff_comm]
  rw [isIrreducibleLineSumComponent_iff, hcomp]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, hS, rfl⟩, hmin⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    classical
    -- The cycle of `i` gives a component inside `(S, σ(S))`.
    let O : Finset n := {j ∈ S | (σ⁻¹ * τ).SameCycle i j}
    have hO : O ⊆ S := filter_subset _ _
    have h := (hmin O _ ((hcomp _ _).2 ⟨⟨i, by simp [O, hi, Perm.SameCycle.rfl]⟩,
      fun j => by simp only [O, mem_filter, hS, Perm.sameCycle_apply_right], rfl⟩) hO
        (map_subset_map.2 hO)).1
    have hcyc (j : n) (hj : j ∈ S) : (σ⁻¹ * τ).SameCycle i j := (filter_eq_self.1 h) j hj
    exact ⟨(σ⁻¹ * τ).bijOn fun j => hS j, fun j hj k hk => (hcyc j hj).symm.trans (hcyc k hk)⟩
  · rintro ⟨hS, hcyc, rfl⟩
    refine ⟨⟨hS, fun i => by simpa using hcyc.apply_mem_iff (x := i), rfl⟩, fun S' T' h hS' _ => ?_⟩
    obtain ⟨⟨i, hi⟩, hinv, rfl⟩ := (hcomp _ _).1 h
    have : S' = S := hS'.antisymm fun j hj => by
      obtain ⟨k, rfl⟩ := hcyc.2 (hS' hi) hj
      exact (Perm.zpow_apply_iff_of_apply_iff _ hinv k i).2 hi
    exact ⟨this, by rw [this]⟩

/-- The matrix `P_σ + P_τ` is irreducible for the line sum `2` exactly when it is nonempty and
`σ⁻¹ * τ` is a single cycle on all the rows. -/
theorem isIrreducibleLineSumComponent_permMatrix_add_permMatrix_univ_iff [Fintype n] :
    (σ.permMatrix ℕ + τ.permMatrix ℕ).IsIrreducibleLineSumComponent 2 univ univ ↔
      Nonempty n ∧ (σ⁻¹ * τ).IsCycleOn Set.univ := by
  simp [univ_nonempty_iff]

/-- **An irreducible sum of two permutation matrices determines the two permutations**, up to their
order: if `σ⁻¹ * τ` is a single cycle on all the rows, then `P_σ + P_τ = P_σ' + P_τ'` exactly when
the unordered pairs `{σ, τ}` and `{σ', τ'}` are equal. -/
theorem _root_.Equiv.Perm.IsCycleOn.permMatrix_add_permMatrix_eq_iff
    (h : (σ⁻¹ * τ).IsCycleOn Set.univ) :
    σ.permMatrix ℕ + τ.permMatrix ℕ = σ'.permMatrix ℕ + τ'.permMatrix ℕ ↔
      s(σ, τ) = s(σ', τ') := by
  rw [Sym2.eq_iff]
  refine ⟨fun hP => ?_, ?_⟩
  · -- In each row the two matrices have their ones in the same columns.
    have hrow (i : n) : σ i = σ' i ∧ τ i = τ' i ∨ σ i = τ' i ∧ τ i = σ' i := by
      have hentry (j : n) := congrFun₂ hP i j
      simp only [Matrix.add_apply, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply] at hentry
      have := hentry (σ i)
      have := hentry (τ i)
      grind
    -- The rows in which `σ` and `σ'` agree are a union of cycles of `σ⁻¹ * τ`.
    have hinv (i : n) : σ ((σ⁻¹ * τ) i) = σ' ((σ⁻¹ * τ) i) ↔ σ i = σ' i := by
      have hσ : σ ((σ⁻¹ * τ) i) = τ i := by simp
      have := hrow i
      have := hrow ((σ⁻¹ * τ) i)
      have := σ'.injective.eq_iff (a := (σ⁻¹ * τ) i) (b := i)
      have := τ'.injective.eq_iff (a := (σ⁻¹ * τ) i) (b := i)
      grind
    by_cases hσ : ∃ i, σ i = σ' i
    · obtain ⟨i, hi⟩ := hσ
      have hσσ' : σ = σ' := Equiv.ext fun j => by
        obtain ⟨k, rfl⟩ := h.2 (Set.mem_univ i) (Set.mem_univ j)
        exact (Perm.zpow_apply_iff_of_apply_iff (P := fun x => σ x = σ' x) _ hinv k i).2 hi
      subst hσσ'
      exact .inl ⟨rfl, Perm.permMatrix_injective (add_left_cancel hP)⟩
    · push Not at hσ
      exact .inr ⟨Equiv.ext fun i => ((hrow i).resolve_left fun h => hσ i h.1).1,
        Equiv.ext fun i => ((hrow i).resolve_left fun h => hσ i h.1).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

end LineSumTwo

end Matrix
