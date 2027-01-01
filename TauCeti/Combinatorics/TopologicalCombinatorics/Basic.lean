/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Data.Fin.Basic

/-!
# Simplex grids and staircase vertices

`simplexGrid` enumerates the integer barycentric coordinates of the scaled simplex, using
`Fintype.piFinset` for the coordinate box; by `cons_zero_mem_simplexGrid_iff` its points on the
facet `x₀ = 0` are those of the grid of one dimension less. `kuhnVertex` adds the steps
`kuhnStep j`, the differences of consecutive unit vectors `Pi.single i 1`, in the order specified
by a permutation. Distinct steps are distinct vectors (`kuhnStep_injective`), and the steps of
the facet `x₀ = 0` are those of one dimension less with a zero prepended (`kuhnStep_succ`).
`sum_kuhnVertex` shows that this operation preserves the coordinate sum, and `sum_kuhnStep_smul` and
`sum_kuhnVertex_smul` compute the combinations of points with the coordinates of a step and of a
staircase vertex as weights. `kuhnVertex_injective`
distinguishes the vertices by the sum of their coordinates weighted by the coordinate indices, and
`weighted_sum_sub_val_eq_of_kuhnVertex_eq` compares the positions of a common vertex of two
staircases by the same weight.

`kuhnVertex_apply` computes a coordinate of a staircase vertex by counting the steps taken
so far that raise and that lower it. Hence a coordinate does not decrease between two vertices
when no step in between lowers it (`kuhnVertex_apply_le_of_forall_ne_succ`), and dually
(`kuhnVertex_apply_le_of_forall_ne_castSucc`). By `eq_kuhnVertex`, the staircase vertices are the
only sequence starting at the base vector and taking the steps `kuhnStep (σ j)` in turn; for the
steps in decreasing order, `kuhnVertex_revPerm` gives them in closed form. By
`exists_kuhnVertex_apply_ne_zero` no coordinate vanishes at every vertex of a staircase.

For `N > 0`, `simplexGrid` is the vertex set of the Kuhn triangulation of the scaled
simplex. The staircase chains that stay in `simplexGrid` span its maximal simplices.
Cumulative-coordinate formulas (`prefixSum_kuhnVertex`) describe each step and show that any two
vertices are coordinatewise within one, even when the staircase leaves the grid. They also show that
a staircase with a nonnegative base vector meets the multiples of the last unit vector only at its
base (`kuhnVertex_eq_single_last_iff`).

This triangulation provides the cells for Sperner labellings; see H. W. Kuhn,
*Some combinatorial lemmas in topology* (1960).
-/

-- Cumulative-coordinate and distance proofs adapted from TauCetiProject/TauCeti#58337.

public section

open scoped BigOperators

open Finset

namespace TauCeti.TopologicalCombinatorics

/-- The nonnegative integer coordinate vectors of length `n + 1` with total `N`. -/
def simplexGrid (n N : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (0 : ℤ) N).filter
    fun x => ∑ i, x i = (N : ℤ)

/-- Membership in `simplexGrid n N` is equivalent to nonnegativity and total `N`. -/
@[simp] theorem mem_simplexGrid {n N : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ simplexGrid n N ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (N : ℤ) := by
  rw [simplexGrid, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  constructor
  · intro ⟨hx, hsum⟩
    exact ⟨fun i => (hx i).1, hsum⟩
  · intro ⟨hx, hsum⟩
    refine ⟨fun i => ⟨hx i, ?_⟩, hsum⟩
    have hi : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    exact hi.trans_eq hsum

/-- The grid points on the facet `x₀ = 0` are the grid points of dimension one less with a zero
prepended. -/
theorem cons_zero_mem_simplexGrid_iff {n N : ℕ} {y : Fin (n + 1) → ℤ} :
    (Fin.cons 0 y : Fin (n + 2) → ℤ) ∈ simplexGrid (n + 1) N ↔ y ∈ simplexGrid n N := by
  simp [mem_simplexGrid, Fin.sum_cons, Fin.forall_fin_succ]

/-- Grid membership is equivalent to having total `N` and weakly increasing partial sums
between zero and `N`. -/
theorem mem_simplexGrid_iff_prefixSum {n N : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ simplexGrid n N ↔ (∑ j, x j = (N : ℤ)) ∧
      (∀ i : Fin n, 0 ≤ prefixSum (i.val + 1) x ∧ prefixSum (i.val + 1) x ≤ (N : ℤ)) ∧
      Monotone (fun i : Fin n ↦ prefixSum (i.val + 1) x) := by
  rw [mem_simplexGrid]
  constructor
  · rintro ⟨hx, hsum⟩
    have hm := monotone_prefixSum (x := x) hx
    refine ⟨hsum, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ hm (Nat.succ_le_succ hij)⟩
    · simpa using hm (Nat.zero_le (i.val + 1))
    · rw [← hsum, ← prefixSum_of_le (le_refl (n + 1))]
      exact hm (by omega)
  · rintro ⟨hsum, hb, hm⟩
    refine ⟨fun i ↦ ?_, hsum⟩
    cases n with
    | zero =>
      have hN : 0 ≤ (N : ℤ) := by omega
      simpa [Fin.eq_zero i] using hN.trans_eq hsum.symm
    | succ n =>
      revert i
      refine Fin.lastCases ?_ (Fin.cases ?_ ?_)
      · have h := (hb (Fin.last n)).2
        rw [← hsum, Fin.val_last, ← prefixSum_of_le (le_refl (n + 2)),
          prefixSum_succ (Nat.lt_succ_self (n + 1)) x] at h
        simpa [Fin.last] using h
      · simpa using (hb 0).1
      · intro i
        have h := hm (Fin.castSucc_le_succ i)
        simp only [Fin.val_castSucc, Fin.val_succ] at h
        rw [prefixSum_succ (by omega : i.val + 1 < n + 2) x] at h
        have hi : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = i.succ.castSucc := Fin.ext rfl
        simpa only [hi, le_add_iff_nonneg_right] using h

/-- The step `e_j - e_(j+1)` of a staircase. -/
def kuhnStep {n : ℕ} (j : Fin n) : Fin (n + 1) → ℤ := Pi.single j.castSucc 1 - Pi.single j.succ 1

/-- The coordinates of a step: `1` at `j`, `-1` at `j + 1`, and `0` elsewhere. -/
theorem kuhnStep_apply {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    kuhnStep j i = (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0) := by
  simp [kuhnStep, Pi.single_apply]

/-- The step `j + 1` is the step `j` with a zero coordinate prepended: a step of the facet
`x₀ = 0`, seen in the simplex. -/
theorem kuhnStep_succ {n : ℕ} (j : Fin n) :
    kuhnStep j.succ = (Fin.cons 0 (kuhnStep j) : Fin (n + 2) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [kuhnStep_apply, (Fin.succ_ne_zero _).symm]
  · simp [kuhnStep_apply]

/-- Distinct steps are distinct vectors. -/
theorem kuhnStep_injective {n : ℕ} : Function.Injective (kuhnStep (n := n)) := by
  intro a b h
  by_contra hab
  have h' := congrFun h a.castSucc
  have h1 : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ (i := a)).ne
  have h2 : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective _ h)
  simp only [kuhnStep_apply, h1, h2, ↓reduceIte] at h'
  split_ifs at h' <;> omega

/-- Starting at `v`, take the first `t` steps in the order `σ`. At position `j : Fin n`,
the step `kuhnStep (σ j)` adds one at `(σ j).castSucc` and subtracts one at `(σ j).succ`.
The result need not be nonnegative. -/
def kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  v + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < t), kuhnStep (σ j)

/-- The staircase vertex at position `0` is the base vector `v`. -/
@[simp] theorem kuhnVertex_zero {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    kuhnVertex v σ 0 = v := by
  simp [kuhnVertex]

/-- The vertex at position `t.succ` is obtained by taking the next step indexed by `σ t`. -/
@[simp] theorem kuhnVertex_succ {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin n) :
    kuhnVertex v σ t.succ = kuhnVertex v σ t.castSucc + kuhnStep (σ t) := by
  have hfilter :
      Finset.univ.filter (fun j : Fin n => j.castSucc < t.succ) =
        insert t (Finset.univ.filter fun j : Fin n => j.castSucc < t.castSucc) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, le_iff_eq_or_lt]
  have ht : t ∉ Finset.univ.filter (fun j : Fin n => j.castSucc < t.castSucc) := by
    simp
  simp only [kuhnVertex, hfilter, Finset.sum_insert ht, ← add_assoc]
  rw [add_right_comm]

/-- Every staircase vertex has the same coordinate sum as its base vector `v`. -/
@[simp] theorem sum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) : ∑ i, kuhnVertex v σ t i = ∑ i, v i := by
  have hstep (j : Fin n) : ∑ i, kuhnStep (σ j) i = 0 := by
    simp only [kuhnStep, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_self]
  rw [kuhnVertex]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [hstep, Finset.sum_const_zero, add_zero]

/-- The combination of points `p i` with the coordinates of a step as weights is the difference
`p j - p (j + 1)`. -/
@[simp] theorem sum_kuhnStep_smul {n : ℕ} {E : Type*} [AddCommGroup E] (p : Fin (n + 1) → E)
    (j : Fin n) : ∑ i, kuhnStep j i • p i = p j.castSucc - p j.succ := by
  simp [kuhnStep_apply, sub_smul, sum_sub_distrib, ite_smul]

/-- The combination of points `p i` with the coordinates of a staircase vertex as weights: the
combination for the base vector `v`, plus the steps `p j - p (j + 1)` taken before the position
`t`. -/
theorem sum_kuhnVertex_smul {n : ℕ} {E : Type*} [AddCommGroup E] (p : Fin (n + 1) → E)
    (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    ∑ i, kuhnVertex v σ t i • p i = ∑ i, v i • p i +
      ∑ j, (if (σ.symm j).castSucc < t then 1 else 0 : ℤ) • (p j.castSucc - p j.succ) := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
    have hlt (j : Fin n) : (if (σ.symm j).castSucc < t.succ then 1 else 0 : ℤ) =
        (if (σ.symm j).castSucc < t.castSucc then 1 else 0) + if j = σ t then 1 else 0 := by
      have h : σ.symm j = t ↔ j = σ t := Equiv.symm_apply_eq σ
      grind
    simp only [kuhnVertex_succ, Pi.add_apply, add_smul, sum_add_distrib, ih, sum_kuhnStep_smul, hlt,
      add_assoc]
    simp

/-- The coordinate-index-weighted sum of a staircase vertex recovers its position. -/
theorem weighted_sum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
   (t : Fin (n + 1)) :
   ∑ i, (i.val : ℤ) * kuhnVertex v σ t i = (∑ i, (i.val : ℤ) * v i) - t.val := by
  induction t using Fin.induction with
  | zero => simp
  | succ t ih =>
      have hsingle (j : Fin (n + 1)) :
          ∑ i, (i.val : ℤ) * (Pi.single j 1 : Fin (n + 1) → ℤ) i = j.val := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      simp only [kuhnVertex_succ, kuhnStep, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsingle, ih, Fin.val_castSucc,
        Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega

/-- A point that is a vertex of two staircases, at positions `a` and `b`, has the base weights of
the two staircases differ by the difference of the positions. -/
theorem weighted_sum_sub_val_eq_of_kuhnVertex_eq {n : ℕ} {v w : Fin (n + 1) → ℤ}
    {σ τ : Equiv.Perm (Fin n)} {a b : Fin (n + 1)} (h : kuhnVertex w τ a = kuhnVertex v σ b) :
    (∑ i, (i.val : ℤ) * w i) - a.val = (∑ i, (i.val : ℤ) * v i) - b.val := by
  simpa only [weighted_sum_kuhnVertex] using
    congrArg (fun x : Fin (n + 1) → ℤ => ∑ i, (i.val : ℤ) * x i) h

/-- For a fixed base vector `v` and permutation `σ`, the vertices `kuhnVertex v σ t`
are distinct as `t` varies. -/
theorem kuhnVertex_injective {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (kuhnVertex v σ) := by
  intro s t h
  have heq : (∑ i, (i.val : ℤ) * kuhnVertex v σ s i) =
      ∑ i, (i.val : ℤ) * kuhnVertex v σ t i := by rw [h]
  rw [weighted_sum_kuhnVertex, weighted_sum_kuhnVertex] at heq
  apply Fin.ext
  omega

/-- Two staircase vertices of the same chain are equal exactly when their indices agree. -/
@[simp] theorem kuhnVertex_inj {n : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {s t : Fin (n + 1)} : kuhnVertex v σ s = kuhnVertex v σ t ↔ s = t :=
  (kuhnVertex_injective v σ).eq_iff

/-- The `i`-th coordinate of a staircase vertex: the base coordinate, plus one for each step so far
that raises coordinate `i`, minus one for each step so far that lowers it. -/
theorem kuhnVertex_apply {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t i : Fin (n + 1)) :
    kuhnVertex v σ t i = v i + #{k | k.castSucc < t ∧ i = (σ k).castSucc} -
      #{k | k.castSucc < t ∧ i = (σ k).succ} := by
  simp [kuhnVertex, kuhnStep, Finset.sum_apply, Pi.single_apply, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.filter_filter, add_sub_assoc]

/-- The staircase vertices are the only sequence starting at `v` and taking the steps `σ`. -/
theorem eq_kuhnVertex {n : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    {f : Fin (n + 1) → Fin (n + 1) → ℤ} (h0 : f 0 = v)
    (hs : ∀ k, f k.succ = f k.castSucc + kuhnStep (σ k)) : f = kuhnVertex v σ := by
  funext t
  induction t using Fin.induction with
  | zero => simp [h0]
  | succ k ih => rw [hs, ih, kuhnVertex_succ]

/-- The staircase taking its steps in decreasing order moves a single unit from the last coordinate
down to the first: at position `t` that unit has reached the coordinate `t.rev`. -/
theorem kuhnVertex_revPerm {n : ℕ} (v : Fin (n + 1) → ℤ) (t : Fin (n + 1)) :
    kuhnVertex v Fin.revPerm t = v - Pi.single (Fin.last n) 1 + Pi.single t.rev 1 := by
  refine congrFun (eq_kuhnVertex (v := v) (σ := Fin.revPerm)
    (f := fun t => v - Pi.single (Fin.last n) 1 + Pi.single t.rev 1) (by simp) fun k => ?_).symm t
  simp [kuhnStep, Fin.rev_succ, Fin.rev_castSucc]

/-- Not every vertex of a staircase with at least one step lies on a given facet `xᵢ = 0`: some
step changes the coordinate `i`. -/
theorem exists_kuhnVertex_apply_ne_zero {n : ℕ} (v : Fin (n + 2) → ℤ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 2)) : ∃ s, kuhnVertex v σ s i ≠ 0 := by
  -- a step `j` with `kuhnStep j i ≠ 0`
  obtain ⟨j, hj⟩ : ∃ j, kuhnStep j i ≠ 0 := by
    refine Fin.lastCases ⟨Fin.last n, ?_⟩ (fun j => ⟨j, ?_⟩) i
    · simp [kuhnStep_apply, (Fin.castSucc_ne_last (Fin.last n)).symm]
    · simp [kuhnStep_apply, (Fin.castSucc_lt_succ (i := j)).ne]
  by_contra hall
  simp only [not_exists, not_not] at hall
  have := congrFun (kuhnVertex_succ v σ (σ.symm j)) i
  simp only [Pi.add_apply, hall, Equiv.apply_symm_apply, zero_add] at this
  exact hj this.symm

/-- Along a staircase, coordinate `i` can only decrease at a step `σ k` with `(σ k).succ = i`. -/
theorem kuhnVertex_apply_le_of_forall_ne_succ {n : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} {s t i : Fin (n + 1)} (hst : s ≤ t)
    (h : ∀ k : Fin n, s ≤ k.castSucc → k.castSucc < t → i ≠ (σ k).succ) :
    kuhnVertex v σ s i ≤ kuhnVertex v σ t i := by
  rw [kuhnVertex_apply, kuhnVertex_apply]
  have h1 : #{k | k.castSucc < s ∧ i = (σ k).castSucc} ≤
      #{k | k.castSucc < t ∧ i = (σ k).castSucc} :=
    card_le_card fun k => by simp only [mem_filter, mem_univ, true_and]; grind
  have h2 : #{k | k.castSucc < t ∧ i = (σ k).succ} ≤ #{k | k.castSucc < s ∧ i = (σ k).succ} :=
    card_le_card fun k => by
      simp only [mem_filter, mem_univ, true_and]
      intro ⟨hk, hi⟩
      exact ⟨not_le.1 fun hsk => h k hsk hk hi, hi⟩
  omega

/-- Along a staircase, coordinate `i` can only increase at a step `σ k` with
`(σ k).castSucc = i`. -/
theorem kuhnVertex_apply_le_of_forall_ne_castSucc {n : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} {s t i : Fin (n + 1)} (hst : s ≤ t)
    (h : ∀ k : Fin n, s ≤ k.castSucc → k.castSucc < t → i ≠ (σ k).castSucc) :
    kuhnVertex v σ t i ≤ kuhnVertex v σ s i := by
  rw [kuhnVertex_apply, kuhnVertex_apply]
  have h1 : #{k | k.castSucc < t ∧ i = (σ k).castSucc} ≤
      #{k | k.castSucc < s ∧ i = (σ k).castSucc} :=
    card_le_card fun k => by
      simp only [mem_filter, mem_univ, true_and]
      intro ⟨hk, hi⟩
      exact ⟨not_le.1 fun hsk => h k hsk hk hi, hi⟩
  have h2 : #{k | k.castSucc < s ∧ i = (σ k).succ} ≤ #{k | k.castSucc < t ∧ i = (σ k).succ} :=
    card_le_card fun k => by simp only [mem_filter, mem_univ, true_and]; grind
  omega

/-- In cumulative coordinates the step at position `σ.symm j` is the only one that changes
the sum up to the coordinate `j.castSucc`, and it increments that sum by one. -/
theorem sum_Iic_kuhnVertex_castSucc {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) (j : Fin n) :
    ∑ i ∈ Iic j.castSucc, kuhnVertex v σ t i =
      (∑ i ∈ Iic j.castSucc, v i) + if (σ.symm j).castSucc < t then 1 else 0 := by
  have hstep (k : Fin n) :
      ∑ i ∈ Iic j.castSucc, kuhnStep k i = if k = j then 1 else 0 := by
    simp only [kuhnStep, Pi.sub_apply, sum_sub_distrib, Pi.single_apply, sum_ite_eq', mem_Iic,
      Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
    rcases lt_trichotomy k j with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [h.not_ge, h.not_gt, h.ne']
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [kuhnVertex_succ, Pi.add_apply, sum_add_distrib, ih, hstep,
      ← σ.eq_symm_apply, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
    by_cases h : σ.symm j = k
    · simp [h]
    · simp [h, Ne.symm h, le_iff_lt_or_eq]

/-- The prefix sum of length `i + 1` of a staircase vertex is that of the base vector, plus one once
the step `i` has been taken. -/
theorem prefixSum_kuhnVertex {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) (i : Fin n) :
    prefixSum (i.val + 1) (kuhnVertex v σ t) =
      prefixSum (i.val + 1) v + if (σ.symm i).castSucc < t then 1 else 0 := by
  simpa only [← prefixSum_val_add_one_eq_sum_Iic, Fin.val_castSucc] using
    sum_Iic_kuhnVertex_castSucc v σ t i

/-- Each prefix sum of a later vertex of a staircase chain exceeds that of an earlier vertex by `0`
or `1`. -/
theorem prefixSum_kuhnVertex_eq_or_eq_add_one {n : ℕ} (v : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin n)) {s t : Fin (n + 1)} (hst : s ≤ t) (k : ℕ) :
    prefixSum k (kuhnVertex v σ t) = prefixSum k (kuhnVertex v σ s) ∨
      prefixSum k (kuhnVertex v σ t) = prefixSum k (kuhnVertex v σ s) + 1 := by
  obtain _ | k := k
  · simp
  by_cases hk : k < n
  · have := prefixSum_kuhnVertex v σ s ⟨k, hk⟩
    have := prefixSum_kuhnVertex v σ t ⟨k, hk⟩
    grind
  · simp [prefixSum_of_le (show n + 1 ≤ k + 1 by omega)]

/-- A staircase with a nonnegative base point can contain a multiple `a • e_n` of the last unit
vector only as that base point. -/
theorem kuhnVertex_eq_single_last_iff {n : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)}
    (hv : 0 ≤ v) {t : Fin (n + 1)} {a : ℤ} :
    kuhnVertex v σ t = Pi.single (Fin.last n) a ↔ v = Pi.single (Fin.last n) a ∧ t = 0 := by
  refine ⟨fun h => ?_, fun ⟨h, ht⟩ => by rw [ht, kuhnVertex_zero, h]⟩
  suffices ht : t = 0 from ⟨by rw [← h, ht, kuhnVertex_zero], ht⟩
  by_contra ht
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ht
  -- the step into the vertex `k.succ` raises a nonnegative partial sum, so that partial sum is
  -- positive there, while every proper partial sum of `a • e_n` vanishes
  have hp := prefixSum_kuhnVertex v σ k.succ (σ k)
  have hnonneg := monotone_prefixSum hv (Nat.zero_le ((σ k).val + 1))
  simp only [prefixSum_zero] at hnonneg
  simp [h] at hp
  omega

/-- The partial sums of a later vertex of a staircase chain exceed those of an earlier vertex by `0`
or `1`. -/
theorem sum_Iic_kuhnVertex_sub_mem_Icc {n : ℕ}
    (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) {s t : Fin (n + 1)} (hst : s ≤ t)
    (i : Fin (n + 1)) :
    (∑ k ∈ Iic i, kuhnVertex v σ t k) - (∑ k ∈ Iic i, kuhnVertex v σ s k) ∈
      Icc (0 : ℤ) 1 := by
  rw [← prefixSum_val_add_one_eq_sum_Iic, ← prefixSum_val_add_one_eq_sum_Iic, mem_Icc]
  have := prefixSum_kuhnVertex_eq_or_eq_add_one v σ hst (i.val + 1)
  omega

private theorem sum_Iio_kuhnVertex_sub_mem_Icc {n : ℕ}
    (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) {s t : Fin (n + 1)} (hst : s ≤ t)
    (i : Fin (n + 1)) :
    (∑ k ∈ Iio i, kuhnVertex v σ t k) - (∑ k ∈ Iio i, kuhnVertex v σ s k) ∈
      Icc (0 : ℤ) 1 := by
  refine Fin.cases (by simp [← bot_eq_zero]) (fun j => ?_) i
  rw [← Fin.Iic_sub_one_eq_Iio (Fin.succ_pos j), Fin.succ_sub_one_eq_castSucc]
  exact sum_Iic_kuhnVertex_sub_mem_Icc v σ hst _

/-- In any coordinate, two vertices of the same staircase chain are at distance at most one,
even when the chain leaves the simplex grid. -/
theorem abs_kuhnVertex_sub_le_one {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (s t i : Fin (n + 1)) : |kuhnVertex v σ s i - kuhnVertex v σ t i| ≤ 1 := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hle := mem_Icc.1 (sum_Iic_kuhnVertex_sub_mem_Icc v σ hst i)
  have hlt := mem_Icc.1 (sum_Iio_kuhnVertex_sub_mem_Icc v σ hst i)
  simp only [← Finset.sum_Iio_add_eq_sum_Iic] at hle
  rw [abs_le]
  omega

/-- The last coordinate drops by one when the chain takes the step indexed by `Fin.last n`. -/
theorem kuhnVertex_apply_last {n : ℕ} (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    kuhnVertex v σ t (Fin.last (n + 1)) =
      v (Fin.last (n + 1)) - if (σ.symm (Fin.last n)).castSucc < t then 1 else 0 := by
  have hprefix := sum_Iic_kuhnVertex_castSucc v σ t (Fin.last n)
  simp only [Fin.sum_Iic_castSucc, ← Fin.top_eq_last, Iic_top] at hprefix
  simp only [Fin.top_eq_last] at hprefix
  have htotal := sum_kuhnVertex v σ t
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := v)] at htotal
  omega

end TopologicalCombinatorics

end TauCeti
