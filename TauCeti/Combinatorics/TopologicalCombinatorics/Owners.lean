/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Owners of Kuhn staircase vertices

The owner of an integer barycentric vector is its coordinate sum weighted by
`n, n - 1, …, 0`, reduced modulo `n + 1`. Every staircase step increases this sum by one,
so each owner occurs exactly once among the vertices of a Kuhn staircase. `val_kuhnOwner` computes
the owner as a remainder of integers.

`kuhnVertexByOwner` indexes the same vertices by their owners. This allows a family of
labellings, one for each owner, to be read at the vertex belonging to that owner; bijectivity
of the resulting labels is equivalent to full labelling in the original staircase order.
This is the owner-colouring device of F. E. Su, *Rental harmony: Sperner's lemma in fair
division*, Amer. Math. Monthly 106 (1999), 930–942, §§3–4.
-/

public section

open scoped BigOperators

namespace TauCeti.TopologicalCombinatorics

/-- The owner of `x` is its sum with weights `n, n - 1, …, 0`, modulo `n + 1`.
The formula applies to every integer vector, without a nonnegativity requirement. -/
def kuhnOwner {n : ℕ} (x : Fin (n + 1) → ℤ) : Fin (n + 1) :=
  (ZMod.finEquiv (n + 1)).symm ((∑ i, ((n : ℤ) - i.val) * x i : ℤ) : ZMod (n + 1))

/-- Under the canonical identification with residues, the owner is the weighted sum. -/
theorem finEquiv_kuhnOwner {n : ℕ} (x : Fin (n + 1) → ℤ) :
    ZMod.finEquiv (n + 1) (kuhnOwner x) =
      ((∑ i, ((n : ℤ) - i.val) * x i : ℤ) : ZMod (n + 1)) := by
  simp [kuhnOwner]

open scoped Fin.CommRing in
/-- The owner of `x` is the remainder of the weighted sum modulo `n + 1`. -/
theorem val_kuhnOwner {n : ℕ} (x : Fin (n + 1) → ℤ) :
    ((kuhnOwner x).val : ℤ) = (∑ i, ((n : ℤ) - i.val) * x i) % (n + 1 : ℕ) := by
  have h := finEquiv_kuhnOwner x
  rw [← Fin.cast_val_eq_self (kuhnOwner x), map_natCast, ← Int.cast_natCast,
    ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (kuhnOwner x).isLt)] at h

/-- The corner `a • e_n` of the simplex has owner `0`. -/
@[simp] theorem kuhnOwner_single_last {n : ℕ} (a : ℤ) :
    kuhnOwner (Pi.single (Fin.last n) a) = 0 := by
  apply (ZMod.finEquiv (n + 1)).injective
  simp [finEquiv_kuhnOwner, Pi.single_apply]

/-- Along a Kuhn staircase, the integer sum defining owners increases by the vertex index. -/
theorem owner_weighted_sum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    ∑ i, ((n : ℤ) - i.val) * kuhnVertex v σ t i =
      (∑ i, ((n : ℤ) - i.val) * v i) + t.val := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_kuhnVertex, weighted_sum_kuhnVertex]
  ring

open scoped Fin.CommRing in
/-- The owner advances cyclically by one at each staircase step. -/
@[simp] theorem kuhnOwner_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    kuhnOwner (kuhnVertex v σ t) = kuhnOwner v + t := by
  apply (ZMod.finEquiv (n + 1)).injective
  simp only [finEquiv_kuhnOwner, owner_weighted_sum_kuhnVertex, Int.cast_add,
    Int.cast_natCast, map_add, ← map_natCast (ZMod.finEquiv (n + 1)) t.val,
    Fin.cast_val_eq_self]

/-- Every owner occurs exactly once in a Kuhn staircase, even when the staircase is not
contained in a simplex grid. -/
theorem kuhnOwner_kuhnVertex_bijective {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) : Function.Bijective (fun t => kuhnOwner (kuhnVertex v σ t)) := by
  simpa only [kuhnOwner_kuhnVertex, Equiv.coe_addLeft] using
    (Equiv.addLeft (kuhnOwner v)).bijective

/-- The vertex owned by `p`, obtained by translating the staircase index cyclically.
No choice is needed to select this vertex. -/
def kuhnVertexByOwner {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (p : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  kuhnVertex v σ (p - kuhnOwner v)

/-- An explicit staircase index for the vertex owned by `p`. -/
theorem kuhnVertexByOwner_eq {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    kuhnVertexByOwner v σ p = kuhnVertex v σ (p - kuhnOwner v) := (rfl)

/-- The vertex selected for `p` has owner `p`. -/
@[simp] theorem kuhnOwner_kuhnVertexByOwner {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    kuhnOwner (kuhnVertexByOwner v σ p) = p := by
  simp [kuhnVertexByOwner]

/-- Distinct owners select distinct vertices of a Kuhn staircase. -/
theorem kuhnVertexByOwner_injective {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) : Function.Injective (kuhnVertexByOwner v σ) :=
  Function.LeftInverse.injective (kuhnOwner_kuhnVertexByOwner v σ)

/-- Two owner-indexed vertices are equal exactly when their owners are equal. -/
@[simp] theorem kuhnVertexByOwner_inj {n : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} {p q : Fin (n + 1)} :
    kuhnVertexByOwner v σ p = kuhnVertexByOwner v σ q ↔ p = q :=
  (kuhnVertexByOwner_injective v σ).eq_iff

/-- Adding the base owner to a staircase index selects the vertex at that index. -/
@[simp] theorem kuhnVertexByOwner_add {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    kuhnVertexByOwner v σ (kuhnOwner v + t) = kuhnVertex v σ t := by
  simp [kuhnVertexByOwner]

/-- The vertex owned by `p` is the unique vertex of the staircase with that owner. -/
@[simp] theorem kuhnVertex_eq_kuhnVertexByOwner_iff {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (t p : Fin (n + 1)) :
    kuhnVertex v σ t = kuhnVertexByOwner v σ p ↔ kuhnOwner (kuhnVertex v σ t) = p := by
  constructor
  · intro h
    rw [h, kuhnOwner_kuhnVertexByOwner]
  · intro h
    rw [← h, kuhnOwner_kuhnVertex, kuhnVertexByOwner_add]

/-- Reindexing a staircase by owners preserves its set of vertices. -/
@[simp] theorem range_kuhnVertexByOwner {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    Set.range (kuhnVertexByOwner v σ) = Set.range (kuhnVertex v σ) := by
  simpa only [Function.comp_def, Equiv.subRight_apply, ← kuhnVertexByOwner_eq] using
    (Equiv.subRight (kuhnOwner v)).surjective.range_comp (kuhnVertex v σ)

/-- Reading a family of labellings at the vertex belonging to each owner is bijective
exactly when the owner-dependent labelling is bijective in the staircase order.
This converts a fully labelled staircase into an assignment with distinct labels. -/
theorem labels_kuhnVertexByOwner_bijective_iff {α : Type*} {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) (L : Fin (n + 1) → (Fin (n + 1) → ℤ) → α) :
    Function.Bijective (fun p => L p (kuhnVertexByOwner v σ p)) ↔
      Function.Bijective (fun t =>
        L (kuhnOwner (kuhnVertex v σ t)) (kuhnVertex v σ t)) := by
  simpa only [Function.comp_def, kuhnOwner_kuhnVertex, kuhnVertexByOwner_add] using
    (kuhnOwner_kuhnVertex_bijective v σ).of_comp_iff
      (fun p => L p (kuhnVertexByOwner v σ p)) |>.symm

end TauCeti.TopologicalCombinatorics
