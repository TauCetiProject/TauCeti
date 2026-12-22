/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets

/-!
# Approximation of a vector measure on a σ-finite carrier

If a vector measure is carried by a set of σ-finite reference measure, its value on a
measurable set is the limit of its values on the finite-measure subsets ordered by inclusion.
This uses countable additivity even when the directed family has no countable cofinal sequence.
-/

public section

open Filter Set TauCeti
open scoped Topology

namespace MeasureTheory.VectorMeasure

/-- Truncating a measurable set by the finite-measure sets ordered by inclusion recovers its
vector measure whenever the vector measure is carried by a σ-finite set. -/
theorem tendsto_inter_finiteMeasuredSets {S M : Type*} [MeasurableSpace S] [AddCommMonoid M]
    [TopologicalSpace M] [T2Space M] {μ : Measure S} (v : VectorMeasure S M)
    {C A : Set S} (hC : MeasurableSet C) [SigmaFinite (μ.restrict C)]
    (hv : v.restrict C = v) (hA : MeasurableSet A) :
    Tendsto (fun B : FiniteMeasuredSets μ ↦ v (A ∩ B)) atTop (𝓝 (v A)) := by
  classical
  intro U hU
  rw [mem_map, mem_atTop_sets]
  by_contra! h
  choose next hle hbad using h
  -- A sequence of bad truncations can be made increasing and forced to cover the carrier.
  let K (n : ℕ) : FiniteMeasuredSets μ :=
    (FiniteMeasuredSets.ofMeasurableSet _ (measurableSet_spanningSets (μ.restrict C) n)
      (measure_spanningSets_lt_top _ n).ne).ofRestrict hC
  let B : ℕ → FiniteMeasuredSets μ :=
    Nat.rec (next (K 0)) (fun n b ↦ next (b ⊔ K (n + 1)))
  have hmono : Monotone B := monotone_nat_of_le_succ fun n ↦
    le_sup_left.trans (hle (B n ⊔ K (n + 1)))
  have hKB (n : ℕ) : K n ≤ B n := by
    cases n with
    | zero => exact hle _
    | succ n => exact le_sup_right.trans (hle _)
  have hcover : C ⊆ ⋃ n : ℕ, SetLike.coe (B n) := by
    intro x hx
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.1 (iUnion_spanningSets (μ.restrict C)) x
    apply mem_iUnion_of_mem n
    apply SetLike.coe_subset_coe.mpr (hKB n)
    simpa only [K, FiniteMeasuredSets.coe_ofRestrict, FiniteMeasuredSets.coe_ofMeasurableSet,
      mem_inter_iff] using And.intro hn hx
  have hlim := tendsto_vectorMeasure_iUnion_atTop_nat (v := v)
    (s := fun n ↦ A ∩ SetLike.coe (B n))
    (fun i j hij ↦ inter_subset_inter_right A (SetLike.coe_subset_coe.mpr (hmono hij)))
    (fun n ↦ hA.inter (B n).measurableSet)
  -- The union may miss points of A, but it agrees with A on the carrier of v.
  have hval : v (A ∩ ⋃ n : ℕ, SetLike.coe (B n)) = v A := by
    rw [← hv, restrict_apply _ hC (hA.inter (.iUnion fun n ↦ (B n).measurableSet)),
      restrict_apply _ hC hA, inter_assoc, inter_eq_right.2 hcover]
  rw [← inter_iUnion, hval] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_mem hU).exists
  cases n with
  | zero => exact hbad _ hn
  | succ n => exact hbad _ hn

end MeasureTheory.VectorMeasure
