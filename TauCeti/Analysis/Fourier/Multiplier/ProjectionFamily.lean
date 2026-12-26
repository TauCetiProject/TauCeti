/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import Mathlib.RingTheory.Idempotents

/-!
# Orthogonal projections from Fourier symbols

Full-core Fourier multiplier realizations inherit orthogonal idempotence from their
symbols, even when the symbol identities hold only almost everywhere. The proof uses
composition on the inverse Fourier core and its density at finite exponents. This gives
the algebraic projection identities needed for sharp frequency decompositions without
a uniform bound on the family or any particular geometry of its frequency sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace TauCeti

open fourierInvLpDomain

variable {V X ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Bounded full-core realizations of almost-everywhere orthogonal idempotent Fourier
symbols are orthogonal idempotents at every finite exponent `p ≥ 1`. The index type is
arbitrary, and no uniform bound on the realizations is required. -/
theorem orthogonalIdempotents_of_fourier [DecidableEq ι] (hp : p ≠ ∞)
    {m : ι → V → X →L[ℂ] X} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hcomp : ∀ i j, ∀ᵐ ξ ∂volume,
      (m i ξ).comp (m j ξ) = if i = j then m i ξ else 0)
    (D : ι → Lp X p (volume : Measure V) →L[ℂ] Lp X p (volume : Measure V))
    (hD : ∀ i (a : V → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (D i (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m i ξ (a ξ))) :
    OrthogonalIdempotents D := by
  apply OrthogonalIdempotents.iff_mul_eq.mpr
  intro j k
  apply DFunLike.coe_injective
  refine (fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).equalizer
    (D j * D k).continuous (if j = k then D j else 0).continuous ?_
  funext a
  have hint := (hm k).integrable_apply (integrable a)
  have hDjDk := (D j).comp_apply_of_fourier (D k) (hD k) (hD j)
    a (integrable a) (memLp a) hint
  rw [← fourierInvLpDomain.toLp_def a] at hDjDk
  have heq : (fun ξ ↦ m j ξ (m k ξ ((a : V → X) ξ))) =ᵐ[volume]
      if j = k then (fun ξ ↦ m j ξ ((a : V → X) ξ)) else 0 := by
    filter_upwards [hcomp j k] with ξ hξ
    have hid := congrArg (fun T : X →L[ℂ] X ↦ T ((a : V → X) ξ)) hξ
    split_ifs at * <;> simpa only [ContinuousLinearMap.comp_apply, zero_apply, Pi.zero_apply]
      using hid
  have hfourier := funext (Real.fourierInv_congr_ae heq)
  rw [hfourier] at hDjDk
  by_cases hjk : j = k
  · apply Lp.ext
    rw [ite_eq_left hjk] at hDjDk
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_left hjk,
      fourierInvLpDomain.toLp_def] using
      hDjDk.trans (hD j a (integrable a) (memLp a)).symm
  · simp only [ite_eq_right hjk]
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hz : 𝓕⁻ (0 : V → X) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    simpa only [Function.comp_apply, mul_apply_eq_comp, ite_eq_right hjk, hz] using hDjDk

end TauCeti
