/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The core of a cooperative game

For a real worth function on coalitions of a finite player set, the core consists of efficient
payoff vectors that give every coalition at least its worth. The empty coalition is included,
so a nonempty core forces its worth to be nonpositive. No normalization is assumed.

The core is convex, closed, and compact. Its coordinate bounds express individual rationality
and the upper bound obtained from the complementary coalition. Core payoffs bound the total
worth of any partition. Additive games have a singleton core, and positive scaling and additive
shifts transport the core exactly. Payoffs from two cores can also be added.

The definition uses the profit convention of L. S. Shapley, *On balanced sets and cores*, RAND
RM-4601-PR (1965), Section 2, equations (1)–(2).
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι]

/-- The core of a coalition worth function: total payoff equals the grand coalition's worth,
and every coalition, including the empty one, receives at least its worth. -/
def core (v : Finset ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, x i = v univ ∧ ∀ S, v S ≤ ∑ i ∈ S, x i}

/-- Membership in the core is efficiency together with all coalition inequalities. -/
@[simp]
theorem mem_core {v : Finset ι → ℝ} {x : ι → ℝ} :
    x ∈ core v ↔ ∑ i, x i = v univ ∧ ∀ S, v S ≤ ∑ i ∈ S, x i := Iff.rfl

/-- A core payoff is efficient. -/
theorem sum_eq_of_mem_core {v : Finset ι → ℝ} {x : ι → ℝ} (hx : x ∈ core v) :
    ∑ i, x i = v univ :=
  (mem_core.mp hx).1

/-- A core payoff gives a coalition at least its worth. -/
theorem le_sum_of_mem_core {v : Finset ι → ℝ} {x : ι → ℝ} (hx : x ∈ core v)
    (S : Finset ι) : v S ≤ ∑ i ∈ S, x i :=
  (mem_core.mp hx).2 S

/-- Every player receives at least the worth of its singleton coalition. -/
theorem singleton_le_of_mem_core {v : Finset ι → ℝ} {x : ι → ℝ} (hx : x ∈ core v)
    (i : ι) : v {i} ≤ x i := by
  simpa using le_sum_of_mem_core hx {i}

/-- A player's payoff cannot exceed the grand worth minus the worth of all the other players. -/
theorem apply_le_of_mem_core [DecidableEq ι] {v : Finset ι → ℝ} {x : ι → ℝ} (hx : x ∈ core v)
    (i : ι) : x i ≤ v univ - v (univ \ {i}) := by
  have h := le_sum_of_mem_core hx (univ \ {i})
  have hs := sum_sdiff (f := x) (subset_univ ({i} : Finset ι))
  simp only [sum_singleton, sum_eq_of_mem_core hx] at hs
  linarith

/-- A nonempty core forces nonpositive worth at the empty coalition. -/
theorem empty_nonpos_of_core_nonempty {v : Finset ι → ℝ} (h : (core v).Nonempty) :
    v ∅ ≤ 0 := by
  obtain ⟨x, hx⟩ := h
  simpa using le_sum_of_mem_core hx ∅

/-- The core is convex for every worth function. -/
theorem convex_core (v : Finset ι → ℝ) : Convex ℝ (core v) := by
  rintro x hx y hy a b ha hb hab
  obtain ⟨hxsum, hxle⟩ := mem_core.mp hx
  obtain ⟨hysum, hyle⟩ := mem_core.mp hy
  refine mem_core.mpr ⟨?_, fun S ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [hxsum, hysum, ← add_mul, hab, one_mul]
  · have h := add_le_add (mul_le_mul_of_nonneg_left (hxle S) ha)
      (mul_le_mul_of_nonneg_left (hyle S) hb)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      ← add_mul, hab, one_mul] using h

/-- The core is closed, since efficiency and the coalition constraints are closed conditions. -/
theorem isClosed_core (v : Finset ι → ℝ) : IsClosed (core v) := by
  have hs : IsClosed {x : ι → ℝ | ∑ i, x i = v univ} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  have hc : IsClosed {x : ι → ℝ | ∀ S, v S ≤ ∑ i ∈ S, x i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun S ↦
      isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
  exact hs.inter hc

/-- Coordinate bounds place the core in a closed box. -/
theorem core_subset_Icc [DecidableEq ι] (v : Finset ι → ℝ) :
    core v ⊆ Set.Icc (fun i ↦ v {i}) (fun i ↦ v univ - v (univ \ {i})) := by
  intro x hx
  exact ⟨singleton_le_of_mem_core hx, apply_le_of_mem_core hx⟩

/-- The core is compact, including when it is empty or there are no players. -/
theorem isCompact_core (v : Finset ι → ℝ) : IsCompact (core v) := by
  classical
  exact isCompact_Icc.of_isClosed_subset (isClosed_core v) (core_subset_Icc v)

/-- In a game with a core payoff, the total worth of a finite partition is at most the grand
coalition's worth. Empty blocks are allowed. -/
theorem sum_le_of_core_nonempty [DecidableEq ι] {v : Finset ι → ℝ} (hv : (core v).Nonempty)
    {κ : Type*} (t : Finset κ) (P : κ → Finset ι) (hd : (t : Set κ).PairwiseDisjoint P)
    (hu : t.biUnion P = univ) : ∑ k ∈ t, v (P k) ≤ v univ := by
  obtain ⟨x, hx⟩ := hv
  calc
    ∑ k ∈ t, v (P k) ≤ ∑ k ∈ t, ∑ i ∈ P k, x i :=
      sum_le_sum fun k _ ↦ le_sum_of_mem_core hx (P k)
    _ = ∑ i ∈ t.biUnion P, x i := (sum_biUnion hd).symm
    _ = v univ := by rw [hu, sum_eq_of_mem_core hx]

/-- The core of an additive worth function consists exactly of its player weights. -/
@[simp]
theorem core_finsetSum (a : ι → ℝ) : core (fun S ↦ ∑ i ∈ S, a i) = {a} := by
  classical
  ext x
  constructor
  · intro hx
    have hle : ∀ i ∈ univ, a i ≤ x i := fun i _ ↦ by
      simpa using singleton_le_of_mem_core hx i
    have heq := (sum_eq_sum_iff_of_le hle).mp (sum_eq_of_mem_core hx).symm
    exact Set.mem_singleton_iff.mpr (funext fun i ↦ (heq i (mem_univ i)).symm)
  · rintro rfl
    exact mem_core.mpr ⟨rfl, fun _ ↦ le_rfl⟩

/-- Core payoffs add to a core payoff for the sum of the worth functions. -/
theorem add_mem_core {v w : Finset ι → ℝ} {x y : ι → ℝ} (hx : x ∈ core v)
    (hy : y ∈ core w) : x + y ∈ core (v + w) := by
  refine mem_core.mpr ⟨?_, fun S ↦ ?_⟩
  · simpa only [Pi.add_apply, sum_add_distrib] using
      congrArg₂ (· + ·) (sum_eq_of_mem_core hx) (sum_eq_of_mem_core hy)
  · simpa only [Pi.add_apply, sum_add_distrib] using
      add_le_add (le_sum_of_mem_core hx S) (le_sum_of_mem_core hy S)

/-- Positive scaling and an additive shift transport the core exactly. -/
theorem smul_add_mem_core_iff {v : Finset ι → ℝ} {c : ℝ} (hc : 0 < c)
    (a x : ι → ℝ) :
    c • x + a ∈ core (fun S ↦ c * v S + ∑ i ∈ S, a i) ↔ x ∈ core v := by
  simp only [mem_core, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, add_left_inj, mul_right_inj' hc.ne', add_le_add_iff_right, mul_le_mul_iff_right₀ hc]

end TauCeti
