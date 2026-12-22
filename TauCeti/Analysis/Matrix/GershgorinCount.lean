/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Count
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Topology.Instances.Matrix

/-!
# Gershgorin's count of eigenvalues

Let `A` be a complex square matrix and `I` a set of row indices such that every Gershgorin disc
of a row in `I` is disjoint from every Gershgorin disc of a row outside `I`. Then the union of the
discs of the rows in `I` contains exactly `#I` roots of the characteristic polynomial of `A`,
counted with multiplicity.

The proof deforms `A` to its diagonal along `A(t) = diagonal A.diag + t • (A - diagonal A.diag)`,
`t ∈ [0, 1]`. The discs of `A(t)` lie in those of `A`
(`Matrix.exists_mem_closedBall_of_isRoot_charpoly_diagonal_add_smul`), so each root of the
characteristic polynomial of `A(t)` lies in the union `U` of the discs of the rows in `I` or in
the union `V` of the other discs. These are disjoint closed sets, so the number of roots in `U`
does not depend on `t` (`Polynomial.countP_roots_eq_of_isPreconnected`). At `t = 0` the roots
are the diagonal entries, and `A i i ∈ U` exactly when `i ∈ I`.

## Main statements

* `Matrix.card_filter_roots_charpoly_eq_card_of_disjoint_closedBall`: **Gershgorin's count.**

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd edition, SIAM (2011),
  Theorem 3.12 (p. 78).
-/

public section

open Metric Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Classical in
/-- **Gershgorin's count.** If the Gershgorin discs of the rows in `I` are disjoint from those
of the rows outside `I`, the union of the discs of the rows in `I` contains exactly `#I` roots of
the characteristic polynomial of `A`, counted with multiplicity. -/
theorem card_filter_roots_charpoly_eq_card_of_disjoint_closedBall (A : Matrix n n ℂ) (I : Finset n)
    (hI : ∀ i ∈ I, ∀ j ∉ I, Disjoint
      (closedBall (A i i) (∑ k ∈ Finset.univ.erase i, ‖A i k‖))
      (closedBall (A j j) (∑ k ∈ Finset.univ.erase j, ‖A j k‖))) :
    (A.charpoly.roots.filter (fun z => ∃ i ∈ I,
      z ∈ closedBall (A i i) (∑ k ∈ Finset.univ.erase i, ‖A i k‖))).card = I.card := by
  set D : n → Set ℂ := fun i => closedBall (A i i) (∑ k ∈ Finset.univ.erase i, ‖A i k‖)
  set U := ⋃ i ∈ I, D i
  set V := ⋃ (j) (_ : j ∉ I), D j
  -- `D`, `U` and `V` are local definitions: the lemmas on `closedBall` and `⋃` below see
  -- through them
  have hUV : Disjoint U V := Set.disjoint_left.2 fun z hzU hzV => by
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 hzU
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.1 hzV
    exact Set.disjoint_left.1 (hI i hi j hj) hzi hzj
  -- the diagonal entry `A i i` is the centre of the disc of row `i`
  have hdiag (i : n) : A i i ∈ U ↔ i ∈ I := by
    have hc : A i i ∈ D i := mem_closedBall_self (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine ⟨fun h => by_contra fun hi => Set.disjoint_left.1 hUV h ?_, fun hi => ?_⟩
    · exact Set.mem_iUnion₂_of_mem hi hc
    · exact Set.mem_iUnion₂_of_mem hi hc
  -- the roots of the characteristic polynomial of `A(t)` lie in `U` or in `V`
  have hroots (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
      (hz : z ∈ (diagonal A.diag + (t : ℂ) • (A - diagonal A.diag)).charpoly.roots) :
      z ∈ U ∪ V := by
    have htn : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2
    obtain ⟨k, hk⟩ := exists_mem_closedBall_of_isRoot_charpoly_diagonal_add_smul htn
      (isRoot_of_mem_roots hz)
    by_cases hkI : k ∈ I
    · exact Or.inl (Set.mem_iUnion₂_of_mem hkI hk)
    · exact Or.inr (Set.mem_iUnion₂_of_mem hkI hk)
  have hcount := countP_roots_eq_of_isPreconnected
    (F := fun t : ℝ => (diagonal A.diag + (t : ℂ) • (A - diagonal A.diag)).charpoly)
    (n := Fintype.card n) (U := U) (V := V) isPreconnected_Icc
    (fun _ _ i _ => ((continuous_charpoly_coeff i).comp (by fun_prop)).continuousAt)
    (fun _ _ => Filter.Eventually.of_forall fun _ => charpoly_degree_eq_dim _)
    (normal_separation
      (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
      (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
      hUV) hroots
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have h0 : diagonal A.diag + ((0 : ℝ) : ℂ) • (A - diagonal A.diag) = diagonal A.diag := by simp
  have h1 : diagonal A.diag + ((1 : ℝ) : ℂ) • (A - diagonal A.diag) = A := by simp
  rw [h0, h1, roots_charpoly_diagonal, Multiset.countP_map] at hcount
  simp only [diag_apply, hdiag] at hcount
  have hpred (z : ℂ) : (∃ i ∈ I, z ∈ D i) ↔ z ∈ U := by simp [U, D]
  have hindex : Multiset.card (Finset.univ.val.filter (· ∈ I)) = I.card := by
    simpa only [Finset.card_def, Finset.filter_val] using
      congrArg Finset.card (Finset.filter_univ_mem I)
  calc _ = A.charpoly.roots.countP (· ∈ U) := by
        rw [Multiset.filter_congr fun z _ => hpred z, Multiset.countP_eq_card_filter]
    _ = Multiset.card (Finset.univ.val.filter (· ∈ I)) := hcount.symm
    _ = I.card := hindex

end Matrix
