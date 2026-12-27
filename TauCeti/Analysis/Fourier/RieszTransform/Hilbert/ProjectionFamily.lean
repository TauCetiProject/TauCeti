/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily

/-!
# Sharp interval decompositions on the line

A Hilbert transform bound gives a projection family for disjoint open intervals
that cover each compact set away from zero almost everywhere with finitely many
members. The finite sums of ranges are dense for finite exponents above one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- A disjoint family of bounded open intervals with finite covers off zero yields
a dense projection decomposition whenever the line Hilbert transform is bounded. -/
theorem FourierMultiplierBound.exists_intervalProjectionFamily
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (ht : p ≠ ∞) {S : ι → Set ℝ} (hi : ∀ i, ∃ a b, S i = Ioo a b)
    (hd : Pairwise (Disjoint on S))
    (hc : ∀ K : Set ℝ, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, S i) :
    ∃ D : ProjectionFamily ι ℂ (Lp X p (volume : Measure ℝ)),
      (∀ i, ‖D.component i‖ ≤ C) ∧ Dense D.finiteSumsOfRanges ∧
      ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
  classical
  choose l u hu using hi
  have hb (i) := h.intervalProjection_of_hilbert hp.le (l i) (u i)
  have he (i) := exists_fourierMultiplier_extension ht
    (fun _ ha _ ↦ (hb i).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb i).memLp_and_eLpNorm_le ha hap).2)
  choose P hPnorm hP _ using he
  have ho : OrthogonalIdempotents P := by
    refine orthogonalIdempotents_of_fourier ht (fun i ↦ (hb i).isFourierSymbol) ?_ P hP
    intro i j
    filter_upwards with ξ
    by_cases hij : i = j
    · subst j
      simp only [intervalProjectionSymbol_apply, ite_true]
      split <;> simp
    have hdis := hd hij
    rw [Function.onFun, hu, hu] at hdis
    by_cases hx : ξ ∈ Ioo (l i) (u i)
    · have hy := disjoint_left.mp hdis hx
      simp only [mem_Ioo] at hy
      simp [hij, hy]
    · simp [intervalProjectionSymbol_apply, hij, ← mem_Ioo, hx]
  let D : ProjectionFamily ι ℂ (Lp X p (volume : Measure ℝ)) := ⟨P, ho⟩
  have hD (i) (a : ℝ → X) (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
      (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
    rw [hu, ← intervalProjectionSymbol_apply_eq_indicator]
    exact hP i a ha hap
  exact ⟨D, hPnorm, D.dense_finiteSumsOfRanges_of_fourier_indicator hp ht
    (fun i ↦ by rw [hu]; exact measurableSet_Ioo.nullMeasurableSet)
    (hd.mono fun _ _ hij ↦ hij.aedisjoint) hc hD, hD⟩

end TauCeti
