/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.CycleMean
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Basic
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Walk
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

The `k`-th max-plus power acts on an eigenvector by adding `k` times the eigenvalue
(`Matrix.IsEigenpair.mpMulVec_mpPow`), so a coordinate of an eigenvector is finite as soon as a
walk of finite weight leads from it to a finite coordinate; when the pattern of finite entries is
irreducible, every coordinate of an eigenvector is finite
(`Matrix.IsEigenpair.apply_ne_bot_of_isIrreducible`). Adding a finite constant to every
entry of the matrix translates the eigenvalues by that constant
(`Matrix.isEigenpair_map_add_iff`); this normalizes a maximum cycle mean to `0`.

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

section Power

variable [AddCommMonoid R] [IsOrderedAddMonoid R] [DecidableEq n]
variable {A : Matrix n n (WithBot R)} {μ : R} {x : n → WithBot R}

/-- The `k`-th max-plus power acts on an eigenvector by adding `k` times the eigenvalue. -/
theorem IsEigenpair.mpMulVec_mpPow (h : A.IsEigenpair μ x) (k : ℕ) :
    (A.mpPow k).mpMulVec x = fun i ↦ ↑(k • μ) + x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext i
    simp only [mpPow_succ', mpMulVec_mpMul, ih, mpMulVec_const_add, h.apply_eq, succ_nsmul,
      WithBot.coe_add, add_assoc]

/-- Along an eigenvector, the weight of every walk of length `k` from `i` to `j`, plus `x j`, is
at most `k` times the eigenvalue plus `x i`. When both coordinates are finite, this bounds the walk
weight by `k • μ` plus the change of coordinates `x i - x j`. -/
theorem IsEigenpair.mpPow_apply_add_le (h : A.IsEigenpair μ x) (k : ℕ) (i j : n) :
    A.mpPow k i j + x j ≤ ↑(k • μ) + x i := by
  rw [← congrFun (h.mpMulVec_mpPow k) i, mpMulVec_apply]
  exact le_sup (f := fun j ↦ A.mpPow k i j + x j) (mem_univ j)

/-- If a finite coordinate of an eigenvector is reached from `i` along a walk of finite weight,
then the coordinate at `i` is finite. -/
theorem IsEigenpair.apply_ne_bot_of_mpPow_ne_bot (h : A.IsEigenpair μ x) {k : ℕ} {i j : n}
    (hk : A.mpPow k i j ≠ ⊥) (hj : x j ≠ ⊥) : x i ≠ ⊥ := by
  have hle := h.mpPow_apply_add_le k i j
  intro hi
  rw [hi, WithBot.add_bot, le_bot_iff] at hle
  exact WithBot.add_ne_bot.mpr ⟨hk, hj⟩ hle

omit [DecidableEq n] in
/-- Every eigenvector of a max-plus matrix whose pattern is irreducible has all coordinates
finite. -/
theorem IsEigenpair.apply_ne_bot_of_isIrreducible (h : A.IsEigenpair μ x)
    (hA : (mpPattern A).IsIrreducible) (i : n) : x i ≠ ⊥ := by
  classical
  obtain ⟨j, hj⟩ := h.exists_ne_bot
  obtain ⟨k, -, hk⟩ := A.isIrreducible_mpPattern_iff.mp hA i j
  exact h.apply_ne_bot_of_mpPow_ne_bot hk hj

end Power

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

variable [IsOrderedAddMonoid R]

/-- Adding a finite constant `a` to every entry of the matrix adds `a` to every eigenvalue and
keeps the eigenvectors. -/
theorem isEigenpair_map_add_iff (a : R) :
    (A.map (· + (a : WithBot R))).IsEigenpair (μ + a) x ↔ A.IsEigenpair μ x := by
  have key (i : n) : (A.map (· + (a : WithBot R))).mpMulVec x i = ↑(μ + a) + x i ↔
      A.mpMulVec x i = μ + x i := by
    rw [mpMulVec_map_add, WithBot.coe_add, add_right_comm,
      WithBot.add_right_inj WithBot.coe_ne_bot]
  exact ⟨fun h ↦ ⟨h.exists_ne_bot, fun i ↦ (key i).mp (h.apply_eq i)⟩,
    fun h ↦ ⟨h.exists_ne_bot, fun i ↦ (key i).mpr (h.apply_eq i)⟩⟩

end Matrix
