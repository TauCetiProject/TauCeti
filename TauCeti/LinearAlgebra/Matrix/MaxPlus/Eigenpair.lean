/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.CycleMean
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Basic
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.FinRotate

/-!
# Max-plus eigenvalues are cycle means

A max-plus eigenpair consists of an eigenvalue and a vector with at least one finite entry
satisfying the max-plus eigenvector equation. Every such eigenvalue is the mean of a closed
walk, without any irreducibility assumption on the matrix.

At each finite coordinate, a maximizing arc leads to another finite coordinate. Following
these arcs in the finite index set produces a closed walk. The eigenvector equations summed
around that walk identify its mean with the eigenvalue.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Remark 3.24 and the graph interpretation
  in the proof of Theorem 3.23, p. 112.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [LinearOrder R]

section Eigenpair

variable [Add R]

/-- A max-plus eigenvalue and an eigenvector with at least one finite coordinate. -/
structure IsEigenpair (A : Matrix n n (WithBot R)) (μ : R) (x : n → WithBot R) : Prop where
  exists_ne_bot : ∃ i, x i ≠ ⊥
  apply_eq : ∀ i, A.mpMulVec x i = μ + x i

variable {A : Matrix n n (WithBot R)} {μ : R} {x : n → WithBot R}

/-- At a finite coordinate of an eigenvector, a maximizing arc has finite weight and leads to
another finite coordinate. -/
theorem IsEigenpair.exists_saturating_entry (h : A.IsEigenpair μ x) {i : n} (hi : x i ≠ ⊥) :
    ∃ j, x j ≠ ⊥ ∧ A i j ≠ ⊥ ∧ A i j + x j = μ + x i := by
  classical
  have : Nonempty n := ⟨i⟩
  obtain ⟨j, _, hj⟩ := univ.exists_mem_eq_sup univ_nonempty (fun j ↦ A i j + x j)
  have heq : A i j + x j = μ + x i := by
    rw [← hj, ← mpMulVec_apply, h.apply_eq]
  have hfinite : A i j + x j ≠ ⊥ := by rw [heq]; simpa using hi
  exact ⟨j, (WithBot.add_ne_bot.mp hfinite).2, (WithBot.add_ne_bot.mp hfinite).1, heq⟩

end Eigenpair

variable [AddCancelCommMonoid R]
variable {A : Matrix n n (WithBot R)} {μ : R} {x : n → WithBot R}

/-- Every eigenvalue of a max-plus matrix over a finite index type is the mean of a closed
walk of finite weight. The matrix need not be irreducible and may have entries `⊥`. -/
theorem mem_cycleMeans_of_isEigenpair (h : A.IsEigenpair μ x) : μ ∈ A.cycleMeans := by
  classical
  let S := {i // x i ≠ ⊥}
  obtain ⟨i, hi⟩ := h.exists_ne_bot
  have hs (s : S) := h.exists_saturating_entry s.property
  let f : S → S := fun s ↦ ⟨(hs s).choose, (hs s).choose_spec.1⟩
  have hf (s : S) : A s (f s) + x (f s) = μ + x s := (hs s).choose_spec.2.2
  let s : S := f^[Nat.card S] ⟨i, hi⟩
  have hp : s ∈ Function.periodicPts f := Function.iterate_mem_periodicPts_of_card_le le_rfl _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Function.minimalPeriod_pos_of_mem_periodicPts hp).ne'
  let c : Fin (k + 1) → n := fun t ↦ (f^[t.val] s).val
  rw [mem_cycleMeans_iff]
  refine ⟨k, c, A.cycleWeight_eq_of_saturated c (fun t ↦ (f^[t.val] s).property) ?_⟩
  intro t
  have hstep : f^[(t + 1).val] s = f (f^[t.val] s) := by
    simpa only [finRotate_apply] using (Function.iterate_finRotate f s hk t).symm
  simpa only [c, hstep] using hf (f^[t.val] s)

end Matrix
