/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import TauCeti.Analysis.Complex.AngularProfile
public import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import TauCeti.Probability.RandomSums.Symmetry

/-!
# Uniform moment convergence of angular projections

The angular profile of a complex number `z` is the continuous function
`u ↦ |(u * z).re|` on the unit circle. Its supremum norm is `‖z‖`, and the map from
complex numbers to profiles is a contraction. Thus an `Lᵖ` complex random variable
has an `Lᵖ` profile with values in the real Banach space `C(Circle, ℝ)`.

For identically distributed, pairwise independent complex random variables, their
averaged profiles converge in `Lᵖ` to the mean profile for `1 ≤ p < ∞`. For a
rotation-invariant law that mean is constant. In particular the supremum over all
angles of the averaged absolute projections converges in moment norm to their
common mean. This uniform angular convergence is useful when comparing random
complex sums on a sign cube.

The Banach-valued law of large numbers handles unbounded coefficients directly.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1 (comparison of real signs and complex phases).
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace TauCeti

open Complex (angularProfile norm_angularProfile lipschitzWith_angularProfile)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℂ} {p : ℝ≥0∞}

/-- Taking all absolute real projections preserves membership in every `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.angularProfile (hZ : MemLp Z p μ) :
    MemLp (fun ω ↦ angularProfile (Z ω)) p μ :=
  hZ.of_le (lipschitzWith_angularProfile.continuous.comp_aestronglyMeasurable
    hZ.aestronglyMeasurable) (.of_forall fun ω ↦ (norm_angularProfile (Z ω)).le)

/-- The expected angular profile of a circular random variable is the constant
mean absolute real part. -/
theorem SymmetricLaw.integral_angularProfile (hs : SymmetricLaw ℂ Z μ)
    (hZ : Integrable Z μ) :
    ∫ ω, angularProfile (Z ω) ∂μ = ContinuousMap.const Circle (∫ ω, |(Z ω).re| ∂μ) := by
  have hP : Integrable (fun ω ↦ angularProfile (Z ω)) μ := by
    exact memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 hZ).angularProfile
  ext u
  rw [ContinuousMap.integral_apply hP]
  simpa only [Function.comp_apply, smul_eq_mul, Complex.angularProfile_apply,
    ContinuousMap.const_apply] using
    ((symmetricLaw_iff.1 hs (u : ℂ) (Circle.norm_coe u)).comp
      (by fun_prop : Measurable fun z : ℂ ↦ |z.re|)).integral_eq

variable {X : ℕ → Ω → ℂ}

/-- Averaged absolute projection profiles of identically distributed pairwise independent
variables converge to their mean profile in `Lᵖ`, uniformly over the unit circle. -/
theorem tendsto_eLpNorm_angularProfile_average_sub_integral (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hX : MemLp (X 0) p μ) (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
      (n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, angularProfile (X j ω)) -
        ∫ ω, angularProfile (X 0 ω) ∂μ) p μ) atTop (𝓝 0) := by
  let : MeasurableSpace C(Circle, ℝ) := borel _
  let : BorelSpace C(Circle, ℝ) := ⟨rfl⟩
  exact strong_law_Lp hp hp' (fun j ω ↦ angularProfile (X j ω)) hX.angularProfile
    (fun i j hij ↦ (hi hij).comp lipschitzWith_angularProfile.continuous.measurable
      lipschitzWith_angularProfile.continuous.measurable)
    (fun j ↦ (hid j).comp lipschitzWith_angularProfile.continuous.measurable)

/-- For a circular law, averaged absolute projections converge in `Lᵖ` uniformly in the angle
to the common scalar mean. The supremum norm is taken before the moment norm. -/
theorem tendsto_eLpNorm_angularProfile_average_sub_const (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hX : MemLp (X 0) p μ) (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hs : SymmetricLaw ℂ (X 0) μ)
    [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
      (n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, angularProfile (X j ω)) -
        ContinuousMap.const Circle (∫ ω, |(X 0 ω).re| ∂μ)) p μ) atTop (𝓝 0) := by
  rw [← hs.integral_angularProfile (hX.integrable hp)]
  exact tendsto_eLpNorm_angularProfile_average_sub_integral hp hp' hX hi hid

/-- The moment norms of the largest averaged absolute projection of a circular sample
converge to the mean absolute real part, for every finite exponent at least one. -/
theorem tendsto_eLpNorm_angularProfile_average (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hX : MemLp (X 0) p μ) (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hs : SymmetricLaw ℂ (X 0) μ)
    [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
      (n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, angularProfile (X j ω))) p μ)
      atTop (𝓝 (ENNReal.ofReal (∫ ω, |(X 0 ω).re| ∂μ))) := by
  have h := tendsto_eLpNorm_angularProfile_average_sub_const hp hp' hX hi hid hs
  have hrev : Tendsto (fun n : ℕ ↦ eLpNorm
      ((fun _ : Ω ↦ ContinuousMap.const Circle (∫ ω, |(X 0 ω).re| ∂μ)) -
        fun ω ↦ (n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, angularProfile (X j ω))) p μ)
      atTop (𝓝 0) := by
    exact h.congr fun n ↦ eLpNorm_sub_comm
      (fun ω ↦ (n : ℝ)⁻¹ • (∑ j ∈ Finset.range n, angularProfile (X j ω)))
      (fun _ : Ω ↦ ContinuousMap.const Circle (∫ ω, |(X 0 ω).re| ∂μ)) p μ
  have hnorm := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub
    (Y := (0 : Ω → C(Circle, ℝ))) hrev
  have hc : ‖ContinuousMap.const Circle (∫ ω, |(X 0 ω).re| ∂μ)‖ =
      ∫ ω, |(X 0 ω).re| ∂μ := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp [abs_of_nonneg (integral_nonneg fun ω ↦ abs_nonneg ((X 0 ω).re))]
  simpa [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero μ),
    ← ofReal_norm, hc] using hnorm

end TauCeti
