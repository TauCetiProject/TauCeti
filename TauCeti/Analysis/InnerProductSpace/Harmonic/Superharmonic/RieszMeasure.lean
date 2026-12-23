/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.WeaklySubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.RieszMeasure

/-!
# The Riesz measure of a superharmonic function

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`Ω ⊆ E` be open, and let `s : E → (-∞, ⊤]` be superharmonic on `Ω` (`TauCeti.IsSuperharmonicOn`).
Its real part is locally integrable on `Ω` and finite almost everywhere there
(`TauCeti.IsSuperharmonicOn.locallyIntegrableOn`, `TauCeti.IsSuperharmonicOn.ae_ne_top`), and at
almost every point it dominates its averages over balls
(`TauCeti.IsSuperharmonicOn.ae_setAverage_toReal_le`). So the negative of the real part is weakly
subharmonic (`TauCeti.IsSuperharmonicOn.weaklySubharmonicOn_neg_toReal`): the distributional
Laplacian of a superharmonic function is a negative measure. Its negative is the **Riesz measure**
`ν = TauCeti.rieszMeasure μ Ω (fun x ↦ -(s x).toReal)`, the unique regular measure on `Ω` with

`∫ Δφ * (s x).toReal ∂μ = -∫ φ dν`

for every test function `φ` on `Ω` (`TauCeti.IsSuperharmonicOn.integral_laplacian_mul_toReal_eq`,
`TauCeti.IsSuperharmonicOn.rieszMeasure_eq`). Its mass on a compact set is bounded by the `L¹`
norm of `s` near that set (`TauCeti.IsSuperharmonicOn.measureReal_rieszMeasure_le`).

In the sign convention of subharmonic functions `u = -s` this is the statement that `Δu` is a
positive Radon measure `μ_u`, the measure in the Riesz representation
`u = P[u] - ∫ G(·, y) dμ_u(y)` of `u` on a ball. A harmonic function has Riesz measure zero
(`TauCeti.WeaklyHarmonicOn.rieszMeasure_eq_zero`), and outside dimension two the Newtonian kernel
with pole `a`, the fundamental solution of `-Δ`, has the Dirac mass at `a`
(`TauCeti.rieszMeasure_neg_newtonianKernel_sub`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §4.1.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : E → EReal}

/-- **A superharmonic function has a nonpositive distributional Laplacian.** The negative of the
real part of a superharmonic function on the open set `Ω` is weakly subharmonic on `Ω`. -/
theorem IsSuperharmonicOn.weaklySubharmonicOn_neg_toReal (hs : IsSuperharmonicOn s Ω μ) :
    WeaklySubharmonicOn μ Ω fun x ↦ -(s x).toReal := by
  have hloc : LocallyIntegrableOn (fun x ↦ -(s x).toReal) Ω μ :=
    (hs.locallyIntegrableOn Ω.isOpen).neg
  refine weaklySubharmonicOn_iff.2 ⟨hloc, fun φ hφ ↦ ?_⟩
  have hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω →
      -(s x).toReal ≤ ⨍ y in ball x r, -(s y).toReal ∂μ := by
    filter_upwards [hs.ae_setAverage_toReal_le Ω.isOpen] with x hx hxΩ r hr hrΩ
    rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq]
    exact neg_le_neg (hx hxΩ r hr hrΩ)
  simpa only [smul_eq_mul] using integral_laplacian_smul_nonneg_of_le_setAverage_ball hloc hsub hφ

/-- **The Riesz measure of a superharmonic function.** For `s` superharmonic on `Ω` and every test
function `φ` on `Ω`, `∫ Δφ * (s x).toReal ∂μ = -∫ φ dν`, where `ν` is the Riesz measure
`rieszMeasure μ Ω (fun x ↦ -(s x).toReal)`, a regular measure on `Ω`. -/
theorem IsSuperharmonicOn.integral_laplacian_mul_toReal_eq (hs : IsSuperharmonicOn s Ω μ)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * (s x).toReal ∂μ =
      -∫ x, φ x ∂rieszMeasure μ Ω fun x ↦ -(s x).toReal := by
  rw [← hs.weaklySubharmonicOn_neg_toReal.integral_laplacian_mul_eq_integral_rieszMeasure,
    ← integral_neg]
  simp only [mul_neg, neg_neg]

/-- **Uniqueness of the Riesz measure of a superharmonic function.** A regular measure `ν` on `Ω`
with `∫ Δφ * (s x).toReal ∂μ = -∫ φ dν` for every test function `φ` on `Ω` is the Riesz measure of
the superharmonic function `s`. -/
theorem IsSuperharmonicOn.rieszMeasure_eq (hs : IsSuperharmonicOn s Ω μ) {ν : Measure Ω}
    [ν.Regular]
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x * (s x).toReal ∂μ = -∫ x, φ x ∂ν) :
    rieszMeasure μ Ω (fun x ↦ -(s x).toReal) = ν :=
  hs.weaklySubharmonicOn_neg_toReal.rieszMeasure_eq fun φ ↦ by
    rw [← neg_neg (∫ x, φ x ∂ν), ← hν φ, ← integral_neg]
    simp only [mul_neg]

/-- **The mass bound of the Riesz measure of a superharmonic function.** Let `s` be superharmonic
on `Ω`, let `ψ` be a nonnegative test function on `Ω` that is at least one on `K`, and let
`|Δψ| ≤ C`. Then the Riesz measure of `s` gives `K` mass at most
`C ∫_{tsupport ψ} |(s x).toReal| ∂μ`. -/
theorem IsSuperharmonicOn.measureReal_rieszMeasure_le (hs : IsSuperharmonicOn s Ω μ)
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, 0 ≤ ψ x) {K : Set E} (hK : ∀ x ∈ K, 1 ≤ ψ x) {C : ℝ}
    (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    (rieszMeasure μ Ω fun x ↦ -(s x).toReal).real (((↑) : Ω → E) ⁻¹' K) ≤
      C * ∫ x in tsupport ψ, |(s x).toReal| ∂μ := by
  simpa only [abs_neg] using
    hs.weaklySubharmonicOn_neg_toReal.measureReal_rieszMeasure_le hψ hK hC

end TauCeti
