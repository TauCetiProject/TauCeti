/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Ordered half-open boxes

On the simplex `c < x₀ < ⋯ < xₙ₋₁`, products of nonoverlapping intervals `(aᵢ, bᵢ]` in
increasing order form a π-system generating the Borel σ-algebra. For arrival times these
are the events whose probabilities can be computed by counting in disjoint intervals.
-/

public section

open Filter MeasurableSpace Set
open scoped Topology

namespace TauCeti

/-- Half-open boxes in the space of strictly increasing tuples above `c`. The right
endpoint of one interval may equal the left endpoint of the next. -/
def orderedIocBoxes (n : ℕ) (c : ℝ) :
    Set (Set {x : Fin n → ℝ // (∀ i, c < x i) ∧ StrictMono x}) :=
  {s | ∃ a b : Fin n → ℝ, (∀ i, c ≤ a i) ∧ (∀ i, a i < b i) ∧
    (∀ i j, i < j → b i ≤ a j) ∧ s = {x | ∀ i, x.val i ∈ Ioc (a i) (b i)}}

variable {n : ℕ} {c : ℝ}

/-- Membership in the family of ordered half-open boxes. -/
theorem mem_orderedIocBoxes_iff {s} :
    s ∈ orderedIocBoxes n c ↔
      ∃ a b : Fin n → ℝ, (∀ i, c ≤ a i) ∧ (∀ i, a i < b i) ∧
        (∀ i j, i < j → b i ≤ a j) ∧ s = {x | ∀ i, x.val i ∈ Ioc (a i) (b i)} :=
  Iff.rfl

/-- Nonempty intersections of ordered half-open boxes are ordered half-open boxes. -/
theorem isPiSystem_orderedIocBoxes (n : ℕ) (c : ℝ) : IsPiSystem (orderedIocBoxes n c) := by
  rintro _ ⟨a, b, ha, -, hab, rfl⟩ _ ⟨u, v, -, -, -, rfl⟩ ⟨x, hx, hx'⟩
  refine ⟨fun i ↦ max (a i) (u i), fun i ↦ min (b i) (v i),
    fun i ↦ (ha i).trans (le_max_left _ _), fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · exact (max_lt (hx i).1 (hx' i).1).trans_le (le_min (hx i).2 (hx' i).2)
  · exact (min_le_left _ _).trans ((hab i j hij).trans (le_max_left _ _))
  · ext y
    rw [mem_inter_iff]
    simp only [mem_ofPred_eq, ← forall_and, ← mem_inter_iff, Ioc_inter_Ioc]

/-- Every neighbourhood of an ordered tuple contains an ordered half-open box that is
itself a neighbourhood of that tuple. -/
theorem exists_mem_orderedIocBoxes_subset_of_mem_nhds
    {x : {x : Fin n → ℝ // (∀ i, c < x i) ∧ StrictMono x}} {s} (hs : s ∈ 𝓝 x) :
    ∃ t ∈ orderedIocBoxes n c, t ∈ 𝓝 x ∧ t ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have small {u : ℝ} (hu : 0 < u) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < u :=
    (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ < x.val i - c :=
    eventually_all.mpr fun i ↦ small (sub_pos.mpr (x.property.1 i))
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i < j → δ < (x.val j - x.val i) / 2 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i < j
    · exact (small (half_pos (sub_pos.mpr (x.property.2 hij)))).mono
        fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  obtain ⟨δ, hδ, hδr, hlow, hsep⟩ :=
    (eventually_mem_nhdsWithin.and ((small hr).and (h₁.and h₂))).exists
  have hd : 0 < δ := hδ
  refine ⟨_, ⟨fun i ↦ x.val i - δ, fun i ↦ x.val i + δ, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_, rfl⟩, ?_, ?_⟩
  · linarith [hlow i]
  · linarith
  · linarith [hsep i j hij]
  · refine mem_of_superset (Metric.ball_mem_nhds x hd) ?_
    intro y hy i
    have h := (dist_pi_lt_iff hd).mp (Metric.mem_ball.mp hy : dist y.val x.val < δ) i
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  · intro y hy
    apply hsub
    refine (dist_pi_lt_iff (f := y.val) (g := x.val) hr).mpr fun i ↦ ?_
    rw [Real.dist_eq, abs_lt]
    obtain ⟨hl, hu⟩ := hy i
    constructor <;> linarith

/-- Ordered half-open boxes generate the Borel sets of the open ordered simplex. -/
theorem borel_eq_generateFrom_orderedIocBoxes (n : ℕ) (c : ℝ) :
    borel _ = generateFrom (orderedIocBoxes n c) := by
  apply le_antisymm
  · unfold borel
    apply generateFrom_le
    intro s hs
    have ho : IsOpen s := hs
    choose! U hU hm hsub using fun x (hx : x ∈ s) ↦
      exists_mem_orderedIocBoxes_subset_of_mem_nhds (ho.mem_nhds hx)
    obtain ⟨t, hts, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := s) (f := U)
      fun x hx ↦ nhdsWithin_le_nhds (hm x hx)
    rw [Subset.antisymm hcov (iUnion₂_subset fun x hx ↦ hsub x (hts hx))]
    exact MeasurableSet.biUnion ht fun x hx ↦ measurableSet_generateFrom (hU x (hts hx))
  · rw [← BorelSpace.measurable_eq]
    apply generateFrom_le
    rintro _ ⟨a, b, -, -, -, rfl⟩
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i |>.comp measurable_subtypeVal) measurableSet_Ioc

end TauCeti
