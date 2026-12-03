/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.CycleMean
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Max-plus eigenvalues are cycle means

A max-plus eigenpair consists of a real eigenvalue and a vector with at least one finite entry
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

variable {n : Type*} [Fintype n]

/-- A real max-plus eigenvalue and an eigenvector with at least one finite coordinate. -/
structure IsEigenpair (A : Matrix n n (WithBot ℝ)) (μ : ℝ) (x : n → WithBot ℝ) : Prop where
  exists_ne_bot : ∃ i, x i ≠ ⊥
  apply_eq : ∀ i, A.mpMulVec x i = μ + x i

variable {A : Matrix n n (WithBot ℝ)} {μ : ℝ} {x : n → WithBot ℝ}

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

/-- Every real eigenvalue of a finite max-plus matrix is the mean of a closed walk.
The matrix need not be irreducible. -/
theorem mem_cycleMeans_of_isEigenpair (h : A.IsEigenpair μ x) : μ ∈ A.cycleMeans := by
  classical
  let S := {i // x i ≠ ⊥}
  obtain ⟨i, hi⟩ := h.exists_ne_bot
  have hs (s : S) := h.exists_saturating_entry s.property
  let f : S → S := fun s ↦ ⟨(hs s).choose, (hs s).choose_spec.1⟩
  have hf (s : S) : A s (f s) + x (f s) = μ + x s := (hs s).choose_spec.2.2
  have hex : ∃ a b : ℕ, a < b ∧ f^[a] ⟨i, hi⟩ = f^[b] ⟨i, hi⟩ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun m : ℕ ↦ f^[m] ⟨i, hi⟩)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, heq⟩
    · exact ⟨b, a, hlt, heq.symm⟩
  obtain ⟨a, b, hlt, heq⟩ := hex
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))
  let s : S := f^[a] ⟨i, hi⟩
  have hp : f^[k + 1] s = s := calc
    f^[k + 1] s = f^[(k + 1) + a] ⟨i, hi⟩ := (Function.iterate_add_apply ..).symm
    _ = f^[b] ⟨i, hi⟩ := by congr 1; omega
    _ = s := heq.symm
  let c : Fin (k + 1) → n := fun t ↦ (f^[t.val] s).val
  rw [mem_cycleMeans_iff]
  refine ⟨k, c, A.cycleWeight_eq_of_saturated c (fun t ↦ (f^[t.val] s).property) ?_⟩
  intro t
  have hstep : f^[(t + 1).val] s = f (f^[t.val] s) := by
    rw [Fin.val_add_one]
    split_ifs with ht
    · subst t
      simpa only [Function.iterate_zero_apply, Fin.val_last, Function.iterate_succ_apply']
        using hp.symm
    · exact Function.iterate_succ_apply' _ _ _
  simpa only [c, hstep] using hf (f^[t.val] s)

end Matrix
