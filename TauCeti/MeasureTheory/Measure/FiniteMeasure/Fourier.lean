/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.FiniteMeasure.DenseSpan

/-!
# Fourier criteria for weak convergence on the circle

Let `T ≠ 0`. Finite measures on the additive circle `AddCircle T` converge narrowly to a finite
measure `μ` exactly when each of their Fourier moments of nonnegative frequency converges to that of
`μ` (`MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto`), and the same
criterion characterizes weak convergence of probability measures
(`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto`). The moments of
negative frequency are the complex conjugates of these. Likewise a finite measure on `AddCircle T`
is determined by its Fourier moments of nonnegative frequency
(`MeasureTheory.Measure.ext_of_forall_integral_fourier_eq`).

For `T > 0`, probability measures converge weakly to Haar probability exactly when every Fourier
moment of positive frequency tends to zero
(`MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff`). This detects uniform limits of
wrapped distributions without requiring a density representation.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory

variable {T : ℝ}

/-- For `T ≠ 0`, the characters `AddCircle.fourier n`, `n : ℤ`, have dense linear span in
`C(AddCircle T, ℂ)`. Mathlib's `AddCircle.span_fourier_closure_eq_top` is the case `T > 0`. -/
private theorem dense_span_range_fourier (hT : T ≠ 0) :
    Dense (Submodule.span ℂ (range (AddCircle.fourier (T := T))) : Set C(AddCircle T, ℂ)) := by
  have : CompactSpace (AddCircle T) := (AddCircle.homeomorphCircle hT).symm.compactSpace
  have hmem : AddCircle.fourier 1 ∈ AddCircle.fourierSubalgebra (T := T) := by
    rw [← StarSubalgebra.mem_toSubalgebra, ← Subalgebra.mem_toSubmodule,
      AddCircle.fourierSubalgebra_coe]
    exact Submodule.subset_span (mem_range_self 1)
  -- The character `fourier 1` separates points, so the Stone–Weierstrass theorem applies.
  have hsep : (AddCircle.fourierSubalgebra (T := T)).SeparatesPoints := fun x y hxy ↦
    ⟨_, mem_image_of_mem _ hmem, by
      simpa only [AddCircle.fourier_one, ne_eq, Circle.coe_inj] using
        (AddCircle.injective_toCircle hT).ne hxy⟩
  rw [← AddCircle.fourierSubalgebra_coe, Subalgebra.coe_toSubmodule,
    StarSubalgebra.coe_toSubalgebra, StarSubalgebra.dense_iff_topologicalClosure_eq_top]
  exact ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep

/-- For `T ≠ 0`, finite measures on `AddCircle T` converge narrowly to a finite measure `μ` if and
only if each of their Fourier moments of nonnegative frequency converges to the corresponding moment
of `μ`. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto (hT : T ≠ 0) {ι : Type*}
    {L : Filter ι} {μs : ι → FiniteMeasure (AddCircle T)} {μ : FiniteMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℕ,
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)))) := by
  have : CompactSpace (AddCircle T) := (AddCircle.homeomorphCircle hT).symm.compactSpace
  rw [FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense_span
    (dense_span_range_fourier hT), forall_mem_range]
  refine ⟨fun h n ↦ h n, fun h n ↦ ?_⟩
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h m
  · simpa only [AddCircle.fourier_neg, integral_conj, Function.comp_def] using
      (Complex.continuous_conj.tendsto _).comp (h m)

/-- For `T ≠ 0`, probability measures on `AddCircle T` converge weakly to a probability measure `μ`
if and only if each of their Fourier moments of nonnegative frequency converges to the corresponding
moment of `μ`. -/
theorem ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto (hT : T ≠ 0) {ι : Type*}
    {L : Filter ι} {μs : ι → ProbabilityMeasure (AddCircle T)}
    {μ : ProbabilityMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ n : ℕ,
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L
        (𝓝 (∫ x, AddCircle.fourier n x ∂(μ : Measure (AddCircle T)))) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds,
    FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto hT]
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]

/-- Probability measures on an additive circle of positive period converge weakly to Haar
probability if and only if each of their Fourier moments of positive frequency tends to zero. -/
theorem ProbabilityMeasure.tendsto_haarAddCircle_iff [hT : Fact (0 < T)] {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (AddCircle T)} :
    Tendsto μs L (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) ↔ ∀ n : ℕ, n ≠ 0 →
      Tendsto (fun i ↦ ∫ x, AddCircle.fourier n x ∂(μs i : Measure (AddCircle T))) L (𝓝 0) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto hT.out.ne']
  simp only [Measure.coe_toProbabilityMeasure, AddCircle.integral_fourier_haarAddCircle,
    Nat.cast_eq_zero]
  refine ⟨fun h n hn ↦ by simpa [hn] using h n, fun h n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (1 : ℂ)) L (𝓝 1))
  · simpa [hn] using h n hn

/-- For `T ≠ 0`, two finite measures on `AddCircle T` with the same Fourier moments of nonnegative
frequency are equal. -/
theorem Measure.ext_of_forall_integral_fourier_eq (hT : T ≠ 0) {μ ν : Measure (AddCircle T)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, AddCircle.fourier n x ∂μ = ∫ x, AddCircle.fourier n x ∂ν) :
    μ = ν := by
  let μf : FiniteMeasure (AddCircle T) := ⟨μ, ‹_›⟩
  let νf : FiniteMeasure (AddCircle T) := ⟨ν, ‹_›⟩
  have hlim : Tendsto (fun _ : ℕ ↦ μf) atTop (𝓝 νf) :=
    (FiniteMeasure.tendsto_iff_forall_integral_fourier_tendsto hT).2 fun n ↦ by
      simpa only [μf, νf, FiniteMeasure.toMeasure_mk, h n] using tendsto_const_nhds
  simpa only [μf, νf, FiniteMeasure.toMeasure_mk] using
    congrArg FiniteMeasure.toMeasure (tendsto_const_nhds_iff.1 hlim)

end MeasureTheory
