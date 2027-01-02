/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.VonMisesFisher.Moments
import TauCeti.Probability.Distributions.VonMisesFisher.PDF
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Statistics.ExponentialFamily.MaximumLikelihood

/-!
# Maximum likelihood for the von Mises–Fisher law

For a finite sample of unit vectors in a real inner product space of finite dimension `d`,
`TauCeti.Probability.vmfLogLikelihood` uses densities relative to uniform sphere
probability. The sample enters only through its size `n` and resultant `S = ∑ i, x i`.
We maximize over unit directions `m` and concentrations `κ ≥ 0`.

* `TauCeti.Probability.vmfLogLikelihood_eq_sum_log_vonMisesFisherPDFReal` identifies the
  log-likelihood with the sum of the log densities for `κ ≥ 0`.
* For `n > 0`, `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff_integral_eq`
  characterizes maximizers by equality of the fitted mean and the sample mean `S / n`.
* For `0 < ‖S‖`, `TauCeti.Probability.isMaxOn_vmfLogLikelihood_iff`
  splits this criterion into the direction `m = S / ‖S‖` and the concentration equation
  `A_d(κ) = ‖S‖ / n`, where `A_d` is `TauCeti.Probability.vmfMeanResultantLength d`.
  The criterion includes aligned samples and does not assert that a maximizer exists.

When a unit direction exists, every natural parameter is of the form `κ • m` with `κ ≥ 0`.
The mean criterion then follows from the exponential-family likelihood equation
`TauCeti.isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq`.

## References

* A. Banerjee, I. S. Dhillon, J. Ghosh and S. Sra, *Clustering on the unit hypersphere
  using von Mises–Fisher distributions*, J. Mach. Learn. Res. 6 (2005), 1345–1382,
  equations (2.4)–(2.5) and Appendix A.1 for the first-order conditions.
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The von Mises–Fisher sample log-likelihood relative to uniform sphere probability
for `κ ≥ 0`. The same exponential-family formula extends it to negative `κ`. -/
def vmfLogLikelihood (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) (κ : ℝ) : ℝ :=
  ∑ i, (⟪κ • (m : E), (x i : E)⟫ -
    logPartition (uniformSphereMeasure E) Subtype.val (κ • (m : E)))

/-- The defining sum for the log-likelihood in terms of the log partition function. -/
theorem vmfLogLikelihood_def (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) (κ : ℝ) :
    vmfLogLikelihood x m κ = ∑ i, (⟪κ • (m : E), (x i : E)⟫ -
      logPartition (uniformSphereMeasure E) Subtype.val (κ • (m : E))) := (rfl)

/-- The log-likelihood at any real concentration, with the normalizing integral explicit. -/
theorem vmfLogLikelihood_eq_sum_sub_log_integral (x : ι → sphere (0 : E) 1)
    (m : sphere (0 : E) 1) (κ : ℝ) :
    vmfLogLikelihood x m κ = ∑ i, (κ * ⟪(m : E), (x i : E)⟫ -
      Real.log (∫ y, Real.exp (κ * ⟪(m : E), (y : E)⟫) ∂uniformSphereMeasure E)) := by
  simp only [vmfLogLikelihood_def, logPartition_def, real_inner_smul_left]

/-- At nonnegative concentration the log-likelihood is the sum of the logarithms of the
von Mises–Fisher densities relative to uniform sphere probability. -/
theorem vmfLogLikelihood_eq_sum_log_vonMisesFisherPDFReal (x : ι → sphere (0 : E) 1)
    (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfLogLikelihood x m κ = ∑ i, Real.log (vonMisesFisherPDFReal m κ (x i)) := by
  have := nontrivial_of_ne (m : E) 0 (ne_zero_of_mem_sphere one_ne_zero m)
  have hZ := integral_exp_inner_uniformSphereMeasure_pos (κ • (m : E))
  simp only [real_inner_smul_left] at hZ
  simp only [vmfLogLikelihood_eq_sum_sub_log_integral, vonMisesFisherPDFReal_eq_exp_div m hκ,
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- The empty sample has log-likelihood zero at every parameter. -/
@[simp]
theorem vmfLogLikelihood_of_isEmpty [IsEmpty ι] (x : ι → sphere (0 : E) 1)
    (m : sphere (0 : E) 1) (κ : ℝ) : vmfLogLikelihood x m κ = 0 := by
  simp [vmfLogLikelihood_def]

/-- At zero concentration every sample has log-likelihood zero. -/
@[simp]
theorem vmfLogLikelihood_zero (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) :
    vmfLogLikelihood x m 0 = 0 := by
  rw [vmfLogLikelihood_eq_sum_log_vonMisesFisherPDFReal x m le_rfl]
  simp

/-- The sample enters the log-likelihood only through its size and resultant. -/
theorem vmfLogLikelihood_eq_inner_sum_sub_card_mul_logPartition
    (x : ι → sphere (0 : E) 1) (m : sphere (0 : E) 1) (κ : ℝ) :
    vmfLogLikelihood x m κ = ⟪κ • (m : E), ∑ i, (x i : E)⟫ -
      Fintype.card ι * logPartition (uniformSphereMeasure E) Subtype.val (κ • (m : E)) := by
  simp [vmfLogLikelihood_def, Finset.sum_sub_distrib, inner_sum]

/-- For a nonempty sample, a feasible pair maximizes the log-likelihood if and only if
the fitted von Mises–Fisher mean is the sample mean. -/
theorem isMaxOn_vmfLogLikelihood_iff_integral_eq [Nonempty ι]
    (x : ι → sphere (0 : E) 1)
    (p : sphere (0 : E) 1 × ℝ) (hp : 0 ≤ p.2) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      ∫ y, (y : E) ∂vonMisesFisherMeasure p.1 p.2 = (Fintype.card ι : ℝ)⁻¹ • ∑ i, (x i : E) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hη : p.2 • (p.1 : E) ∈
      interior (naturalParameterSpace (uniformSphereMeasure E) Subtype.val) := by simp
  rw [isMaxOn_iff, vonMisesFisherMeasure_of_nonneg _ hp,
    vonMisesFisherNaturalMeasure_eq_exponentialFamilyMeasure]
  rw [← isMaxOn_logLikelihood_iff_integral_exponentialFamilyMeasure_eq hη,
    naturalParameterSpace_uniformSphereMeasure, isMaxOn_univ_iff]
  -- Scale the single-observation comparison at the sample mean by the sample size.
  conv_rhs =>
    enter [ζ]
    rw [← mul_le_mul_iff_right₀ hn]
  simp only [Set.mem_ofPred_eq, vmfLogLikelihood_eq_inner_sum_sub_card_mul_logPartition,
    real_inner_smul_right, mul_sub, mul_inv_cancel_left₀ hn.ne']
  -- The fallback direction p.1 also represents ζ = 0 at concentration zero.
  refine ⟨fun h ζ ↦ ?_, fun h q _ ↦ h (q.2 • (q.1 : E))⟩
  simpa only [norm_smul_sphereDirection] using h (sphereDirection p.1 ζ, ‖ζ‖) (norm_nonneg ζ)

/-- For a sample with nonzero resultant, a feasible pair maximizes the log-likelihood exactly when
its direction and mean resultant length agree with those of the sample. -/
theorem isMaxOn_vmfLogLikelihood_iff
    (x : ι → sphere (0 : E) 1) (hS : 0 < ‖∑ i, (x i : E)‖)
    (p : sphere (0 : E) 1 × ℝ) (hp : 0 ≤ p.2) :
    IsMaxOn (fun q : sphere (0 : E) 1 × ℝ ↦ vmfLogLikelihood x q.1 q.2) {q | 0 ≤ q.2} p ↔
      ((p.1 : E) = ‖∑ i, (x i : E)‖⁻¹ • ∑ i, (x i : E) ∧
        vmfMeanResultantLength (Module.finrank ℝ E) p.2 = ‖∑ i, (x i : E)‖ / Fintype.card ι) := by
  have : Nonempty ι := Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (norm_pos_iff.mp hS))
  have : Nontrivial E := nontrivial_of_ne (p.1 : E) 0 (ne_zero_of_mem_sphere one_ne_zero p.1)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA := vmfMeanResultantLength_nonneg (Module.finrank_pos (R := ℝ) (M := E)) hp
  rw [isMaxOn_vmfLogLikelihood_iff_integral_eq x p hp,
    integral_coe_vonMisesFisherMeasure _ hp]
  -- Compare n A_d(κ) • m with the resultant before separating direction and length.
  rw [eq_inv_smul_iff₀ hn.ne', smul_smul, smul_coe_sphere_eq_iff (mul_nonneg hn.le hA) _ hS,
    eq_div_iff hn.ne', mul_comm _ (Fintype.card ι : ℝ)]

end TauCeti.Probability
