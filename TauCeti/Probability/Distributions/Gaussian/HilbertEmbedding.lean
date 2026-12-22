/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Independence.Atomless

/-!
# Separable Hilbert spaces inside `Lᵖ`

Let `(Ω, P)` be an atomless standard Borel probability space, for instance the unit interval
with Lebesgue measure, and let `1 ≤ p < ∞`. Every countable family of independent standard
Gaussians can be realized in `Lᵖ(P)`
(`MeasureTheory.Measure.exists_hasLaw_iIndepFun_Lp_of_nullSingleton`), and its closed linear span
is isometric to `ℓ²` after scaling by the `Lᵖ` norm of a single Gaussian
(`TauCeti.Probability.exists_linearIsometry_lpTwo_gaussianReal` and its complex counterpart).
Hence `ℓ²(ι)` embeds isometrically into `Lᵖ(P)` for every countable `ι`, over `ℝ` and over `ℂ`.

A separable inner product space has a countable Hilbert basis after completion, so it is
isometric to a subspace of `ℓ²(ι)` for a countable `ι`
(`TauCeti.exists_countable_linearIsometry_lp_of_separableSpace`). Therefore every separable real
or complex inner product space, in particular `L²(0, 1)` and `ℓ²`, embeds linearly and
isometrically into `Lᵖ(P)`, for every finite exponent `p ≥ 1`, including `p > 2`.

## Main results

* `MeasureTheory.Measure.exists_linearIsometry_lpTwo_Lp_real_of_nullSingleton`,
  `MeasureTheory.Measure.exists_linearIsometry_lpTwo_Lp_complex_of_nullSingleton`: `ℓ²(ι)` embeds
  isometrically into `Lᵖ(P)` for countable `ι`.
* `MeasureTheory.Measure.exists_linearIsometry_Lp_real_of_nullSingleton`,
  `MeasureTheory.Measure.exists_linearIsometry_Lp_complex_of_nullSingleton`: every separable inner
  product space embeds isometrically into `Lᵖ(P)`.
* `MeasureTheory.Measure.exists_linearIsometry_Lp_two_Lp_real_of_nullSingleton`,
  `MeasureTheory.Measure.exists_linearIsometry_Lp_two_Lp_complex_of_nullSingleton`: in particular
  `L²(ν)` embeds isometrically into `Lᵖ(P)` for every separable measure `ν`, such as Lebesgue
  measure on the unit interval.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Proposition E.2.3.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] [NullSingletonClass P] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`ℓ²` inside real `Lᵖ` of an atomless space.** On an atomless standard Borel probability
space and for `1 ≤ p < ∞`, the real sequence space `ℓ²(ι)` over a countable index type embeds
linearly and isometrically into `Lᵖ(P)`, through a sequence of independent standard Gaussians. -/
theorem exists_linearIsometry_lpTwo_Lp_real_of_nullSingleton (ι : Type*) [Countable ι]
    (hp : p ≠ ∞) : Nonempty (lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ p P) := by
  classical
  obtain ⟨g, hind, hlaw⟩ := exists_hasLaw_iIndepFun_Lp_of_nullSingleton P ι (gaussianReal 0 1)
    (memLp_id_gaussianReal' p hp)
  obtain ⟨J, -⟩ := exists_linearIsometry_lpTwo_gaussianReal hp one_ne_zero g hind hlaw
  exact ⟨J⟩

/-- **`ℓ²` inside complex `Lᵖ` of an atomless space.** On an atomless standard Borel probability
space and for `1 ≤ p < ∞`, the complex sequence space `ℓ²(ι)` over a countable index type embeds
linearly and isometrically into `Lᵖ(P)`, through a sequence of independent standard proper
complex Gaussians. -/
theorem exists_linearIsometry_lpTwo_Lp_complex_of_nullSingleton (ι : Type*) [Countable ι]
    (hp : p ≠ ∞) : Nonempty (lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ p P) := by
  classical
  obtain ⟨g, hind, hlaw⟩ := exists_hasLaw_iIndepFun_Lp_of_nullSingleton P ι
    properComplexGaussianScalar (memLp_id_properComplexGaussianScalar p hp)
  obtain ⟨J, -⟩ := exists_linearIsometry_lpTwo_properComplexGaussianScalar hp g hind hlaw
  exact ⟨J⟩

/-- **Separable Hilbert spaces inside real `Lᵖ`.** On an atomless standard Borel probability
space, for instance the unit interval with Lebesgue measure, and for `1 ≤ p < ∞`, every separable
real inner product space, such as `L²(0, 1)` or `ℓ²`, embeds linearly and isometrically into
`Lᵖ(P)`. -/
theorem exists_linearIsometry_Lp_real_of_nullSingleton (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] (hp : p ≠ ∞) :
    Nonempty (H →ₗᵢ[ℝ] Lp ℝ p P) := by
  obtain ⟨ι, _, ⟨V⟩⟩ := exists_countable_linearIsometry_lp_of_separableSpace ℝ H
  obtain ⟨J⟩ := exists_linearIsometry_lpTwo_Lp_real_of_nullSingleton P ι hp
  exact ⟨J.comp V⟩

/-- **Separable Hilbert spaces inside complex `Lᵖ`.** On an atomless standard Borel probability
space, for instance the unit interval with Lebesgue measure, and for `1 ≤ p < ∞`, every separable
complex inner product space, such as `L²(0, 1)` or `ℓ²`, embeds linearly and isometrically into
`Lᵖ(P)`. -/
theorem exists_linearIsometry_Lp_complex_of_nullSingleton (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] (hp : p ≠ ∞) :
    Nonempty (H →ₗᵢ[ℂ] Lp ℂ p P) := by
  obtain ⟨ι, _, ⟨V⟩⟩ := exists_countable_linearIsometry_lp_of_separableSpace ℂ H
  obtain ⟨J⟩ := exists_linearIsometry_lpTwo_Lp_complex_of_nullSingleton P ι hp
  exact ⟨J.comp V⟩

/-- **Real `L²` inside real `Lᵖ`.** For a separable measure `ν`, for instance any s-finite
measure on a countably generated space such as Lebesgue measure on the unit interval, real
`L²(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every `1 ≤ p < ∞` and every atomless
standard Borel probability space `(Ω, P)`. -/
theorem exists_linearIsometry_Lp_two_Lp_real_of_nullSingleton {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsSeparable ν] (hp : p ≠ ∞) :
    Nonempty (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ p P) :=
  -- `L²(ν)` is second countable, hence separable, by Mathlib's `Lp.SecondCountableTopology`.
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exists_linearIsometry_Lp_real_of_nullSingleton P _ hp

/-- **Complex `L²` inside complex `Lᵖ`.** For a separable measure `ν`, for instance any s-finite
measure on a countably generated space such as Lebesgue measure on the unit interval, complex
`L²(ν)` embeds linearly and isometrically into `Lᵖ(P)` for every `1 ≤ p < ∞` and every atomless
standard Borel probability space `(Ω, P)`. -/
theorem exists_linearIsometry_Lp_two_Lp_complex_of_nullSingleton {β : Type*}
    [MeasurableSpace β] (ν : Measure β) [IsSeparable ν] (hp : p ≠ ∞) :
    Nonempty (Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ p P) :=
  -- `L²(ν)` is second countable, hence separable, by Mathlib's `Lp.SecondCountableTopology`.
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exists_linearIsometry_Lp_complex_of_nullSingleton P _ hp

end MeasureTheory.Measure
