/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.ProductMeasure

/-!
# Regeneration of independent sequences

Let `u` be a sequence of independent draws from a probability measure `ρ`, and let `T u` be a time
that is determined by the draws before it, on an event `A` determined in the same way. Then the
draws from the time `T` on form again an independent sequence of law `ρ`, independent of the event
`A` (`Measurable.infinitePi_inter_preimage_shift_time_eq_mul`). This is the strong Markov property
of the sequence, for a time with values in `ℕ` whose value off `A` is irrelevant; in particular `T`
may have a default value where it should be infinite. For stopping times of the filtration of the
draws, possibly infinite, see `TauCeti.Probability.Independence.DrawShift`.

Such a shift `θ u = (u (T u), u (T u + 1), …)` can be iterated. If `θ` is any transformation
preserving a probability measure and `X` is independent of `θ`, then `X, X ∘ θ, X ∘ θ ∘ θ, …` are
independent with the same law
(`MeasureTheory.MeasurePreserving.isIndependentIdenticallyDistributed_comp_iterate`): they are the
quantities attached to the successive cycles.

## Main results

* `Measurable.infinitePi_inter_preimage_shift_time_eq_mul`: restarting at a time determined by the
  past.
* `MeasureTheory.MeasurePreserving.isIndependentIdenticallyDistributed_comp_iterate`: the
  successive values along the iterates are independent and identically distributed.

## References

* R. Durrett, *Probability: Theory and Examples*, 4th edition, Cambridge University Press
  (2010), Section 4.1 (stopping times of random walks).
-/

public section

open MeasureTheory ProbabilityTheory Finset

/-- **Restarting an independent sequence at a time determined by the past.** Let `A` be an event
such that a sequence that agrees with some `u ∈ A` before the time `T u` is also in `A`, with the
same time. Then the sequence from the time `T` on has its original law, independently of `A`. -/
theorem Measurable.infinitePi_inter_preimage_shift_time_eq_mul {ξ : Type*} [MeasurableSpace ξ]
    {ρ : Measure ξ} {T : (ℕ → ξ) → ℕ} (hT : Measurable T) {A : Set (ℕ → ξ)}
    (hA : ∀ u ∈ A, ∀ v, (∀ k < T u, u k = v k) → v ∈ A ∧ T v = T u) (B : Set (ℕ → ξ)) :
    Measure.infinitePi (fun _ : ℕ ↦ ρ) (A ∩ (fun u k ↦ u (T u + k)) ⁻¹' B) =
      Measure.infinitePi (fun _ : ℕ ↦ ρ) A * Measure.infinitePi (fun _ : ℕ ↦ ρ) B := by
  -- Split over the value `n` of `T`, and restart at the fixed time `n`.
  rw [← tsum_measure_inter_preimage_singleton hT, ← tsum_measure_inter_preimage_singleton hT A,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hset : A ∩ (fun u k ↦ u (T u + k)) ⁻¹' B ∩ T ⁻¹' {n} =
      A ∩ T ⁻¹' {n} ∩ (fun u k ↦ u (n + k)) ⁻¹' B := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hu, hB⟩, rfl⟩
      exact ⟨⟨hu, rfl⟩, hB⟩
    · rintro ⟨⟨hu, rfl⟩, hB⟩
      exact ⟨⟨hu, hB⟩, rfl⟩
  rw [hset, TauCeti.infinitePi_inter_preimage_shift_eq_mul]
  have hstep {u v : ℕ → ξ} (huv : ∀ k < n, u k = v k) (hu : u ∈ A ∩ T ⁻¹' {n}) :
      v ∈ A ∩ T ⁻¹' {n} := by
    obtain ⟨huA, rfl⟩ := hu
    exact hA u huA v huv
  exact fun u v huv ↦ ⟨hstep huv, hstep fun k hk ↦ (huv k hk).symm⟩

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
