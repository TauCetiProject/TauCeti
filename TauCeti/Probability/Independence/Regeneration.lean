/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Independence of successive cycles

Let `θ` be a transformation preserving a probability measure, and let `X` be a random variable
independent of `θ`. Then `X, X ∘ θ, X ∘ θ ∘ θ, …` are independent with the same law
(`MeasureTheory.MeasurePreserving.isIndependentIdenticallyDistributed_comp_iterate`).

The main example is a sequence `u` of independent draws restarted at a stopping time `T` that is
almost surely finite: `θ u = (u (T u), u (T u + 1), …)` has the law of `u` and is independent of the
draws before `T`, by the results of `TauCeti.Probability.Independence.DrawShift`. If `X u` is
determined by the draws before `T`, the variables above are the quantities attached to the
successive cycles.

## Main results

* `MeasureTheory.MeasurePreserving.isIndependentIdenticallyDistributed_comp_iterate`: the
  successive values along the iterates are independent and identically distributed.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace MeasureTheory.MeasurePreserving

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {θ : Ω → Ω} {X : Ω → E}

/-- **Independent cycles.** If `θ` preserves the probability measure `μ` and `X` is independent of
`θ`, the random variables `X, X ∘ θ, X ∘ θ ∘ θ, …` are independent with the same law. -/
theorem isIndependentIdenticallyDistributed_comp_iterate (hθ : MeasurePreserving θ μ μ)
    (hX : Measurable X) (hXθ : X ⟂ᵢ[μ] θ) :
    TauCeti.IsIndependentIdenticallyDistributed μ (fun n ω ↦ X (θ^[n] ω)) (μ.map X) := by
  have hmeas (n : ℕ) : Measurable fun ω ↦ X (θ^[n] ω) := hX.comp (hθ.iterate n).measurable
  have hprob (n : ℕ) {s : Set E} (hs : MeasurableSet s) :
      μ ((fun ω ↦ X (θ^[n] ω)) ⁻¹' s) = μ (X ⁻¹' s) :=
    (hθ.iterate n).measure_preimage (hX hs).nullMeasurableSet
  -- The product formula for the first `n` variables, by splitting off the first one.
  have hprod (n : ℕ) : ∀ s : ℕ → Set E, (∀ i, MeasurableSet (s i)) →
      μ (⋂ i ∈ range n, (fun ω ↦ X (θ^[i] ω)) ⁻¹' s i) = ∏ i ∈ range n, μ (X ⁻¹' s i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      have hset : ⋂ i ∈ range (n + 1), (fun ω ↦ X (θ^[i] ω)) ⁻¹' s i =
          X ⁻¹' s 0 ∩ θ ⁻¹' ⋂ i ∈ range n, (fun ω ↦ X (θ^[i] ω)) ⁻¹' s (i + 1) := by
        ext ω
        simp only [Set.mem_iInter, mem_range, Nat.forall_lt_succ_left, Function.iterate_succ_apply,
          Function.iterate_zero_apply, Set.mem_inter_iff, Set.mem_preimage]
      have hB : MeasurableSet (⋂ i ∈ range n, (fun ω ↦ X (θ^[i] ω)) ⁻¹' s (i + 1)) :=
        .biInter (Set.to_countable _) fun i _ ↦ hmeas i (hs _)
      rw [hset, hXθ.measure_inter_preimage_eq_mul _ _ (hs 0) hB,
        hθ.measure_preimage hB.nullMeasurableSet, ih _ fun i ↦ hs _, prod_range_succ', mul_comm]
  refine TauCeti.isIndependentIdenticallyDistributed_def.2 ⟨hmeas,
    iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S s hs ↦ ?_,
    fun n ↦ Measure.ext fun s hs ↦ ?_⟩
  · -- Fill the missing indices with the whole space.
    obtain ⟨n, hn⟩ := exists_nat_subset_range S
    have h := hprod n (fun i ↦ if i ∈ S then s i else Set.univ) fun i ↦ by
      split_ifs with hi
      exacts [hs i hi, .univ]
    have hsub : range n ∩ S = S := inter_eq_right.2 hn
    have hinter : ⋂ i ∈ range n, (fun ω ↦ X (θ^[i] ω)) ⁻¹' (if i ∈ S then s i else Set.univ) =
        ⋂ i ∈ S, (fun ω ↦ X (θ^[i] ω)) ⁻¹' s i := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h i hi ↦ by simpa [hi] using h i (hn hi), fun h i _ ↦ ?_⟩
      split_ifs with hi
      exacts [h i hi, trivial]
    rw [← hinter, h, prod_congr rfl fun i hi ↦ hprob i (hs i hi)]
    simp only [apply_ite, Set.preimage_univ, measure_univ, prod_ite_mem, hsub]
  · rw [Measure.map_apply (hmeas n) hs, Measure.map_apply hX hs, hprob n hs]

end MeasureTheory.MeasurePreserving
