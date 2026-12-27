/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Tight.Sequence
import Mathlib.SetTheory.Ordinal.Topology
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Aldous
import TauCeti.Probability.Process.SkorokhodSpace.Separable

/-!
# Checks: tightness of a family of measures and of its sequences

These examples check `TauCeti.isTightMeasureSet_range_iff_forall_seq`, by which a family of measures
on a second-countable space is tight iff all its sequences are.

* Aldous's criterion `TauCeti.Cadlag.isTightMeasureSet_of_aldous` is stated for sequences of random
  càdlàg paths. It holds for families indexed by an arbitrary type if its condition on stopping
  times is assumed along every sequence of indices. The criterion
  `TauCeti.Cadlag.isTightMeasureSet_of_forall_exists_eventually_measure_le_dist_le` for such
  families assumes instead a bound on the increments that is uniform over all but finitely many
  members of the family.
* Second countability cannot be omitted: on the space of countable ordinals with its order topology,
  every sequence of Dirac masses is tight, but the family of all Dirac masses is not.
-/

open Filter MeasureTheory Set
open scoped NNReal Topology

public section

namespace TauCeti.Examples.TightSequence

/-- **Aldous's criterion for a family.** Let `E` be a complete separable pseudometric space and let
`X i` be random càdlàg paths in `E` under finite measures, adapted to filtrations `F i`, for `i` in
an arbitrary type. Suppose that the laws of `X i t` form a tight set for each `t` in a dense set of
times, and that along every sequence `i n` of indices, for all `F (i n)`-stopping times `τ n` with a
common bound and all constants `δ n → 0`, the increments of `X (i n)` over `[τ n, τ n + δ n]` tend
to `0` in probability. Then the laws of the paths `X i` form a tight set for the J1 topology. -/
example {E ι : Type*} [PseudoMetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {F : ∀ i, Filtration ℝ≥0 (m i)}
    {X : ∀ i, Ω i → Cadlag E} (hX : ∀ i, Adapted (F i) fun t ω ↦ X i ω t)
    {D : Set ℝ≥0} (hD : Dense D)
    (heval : ∀ t ∈ D, IsTightMeasureSet (range fun i ↦ (μ i).map fun ω ↦ X i ω t))
    (h : ∀ (i : ℕ → ι) (N : ℝ≥0) (τ : ∀ n, Ω (i n) → ℝ≥0) (δ : ℕ → ℝ≥0),
      (∀ n, IsStoppingTime (F (i n)) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) → (∀ n ω, τ n ω ≤ N) →
        Tendsto δ atTop (𝓝 0) → TendstoInProbability (fun n ↦ μ (i n))
          (fun n ω ↦ dist (X (i n) ω (τ n ω + δ n)) (X (i n) ω (τ n ω))) atTop 0) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) :=
  isTightMeasureSet_range_iff_forall_seq.2 fun i ↦
    Cadlag.isTightMeasureSet_of_aldous (fun n ↦ hX (i n)) hD
      (fun t ht ↦ isTightMeasureSet_range_iff_forall_seq.1 (heval t ht) i) (h i)

open scoped Ordinal in
/-- **Second countability cannot be omitted.** On the countable ordinals with the order topology,
every sequence of Dirac masses is tight, since a sequence of countable ordinals is bounded by a
countable ordinal. All Dirac masses together are not tight, since every nonempty compact set of
countable ordinals has a largest element. -/
example [MeasurableSpace (Iio ω₁)] [OpensMeasurableSpace (Iio ω₁)] :
    (∀ α : ℕ → Iio ω₁, IsTightMeasureSet (range fun n ↦ Measure.dirac (α n))) ∧
      ¬ IsTightMeasureSet (range fun α : Iio ω₁ ↦ Measure.dirac α) := by
  refine ⟨fun α ↦ isTightMeasureSet_range_dirac_iff.2 ?_, fun h ↦ ?_⟩
  · have hα : ⨆ n, (α n : Ordinal) < ω₁ := Ordinal.iSup_lt_omega_one fun n ↦ (α n).property
    exact ⟨_, Topology.IsInducing.subtypeVal.isCompact_preimage'
        (isCompact_Icc (a := 0) (b := ⨆ n, (α n : Ordinal)))
        fun β hβ ↦ ⟨⟨β, hβ.2.trans_lt hα⟩, rfl⟩,
      fun n ↦ ⟨zero_le, Ordinal.le_iSup (fun n ↦ (α n : Ordinal)) n⟩⟩
  · obtain ⟨K, hK, h⟩ := isTightMeasureSet_range_dirac_iff.1 h
    obtain ⟨β, -, hβ⟩ := hK.exists_isGreatest ⟨_, h ⟨0, Ordinal.omega_pos 1⟩⟩
    exact (Order.lt_succ (β : Ordinal)).not_ge
      (hβ (h ⟨_, (Cardinal.isSuccLimit_omega 1).succ_lt β.property⟩))

end TauCeti.Examples.TightSequence
