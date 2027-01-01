/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.SherringtonKirkpatrick.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Integral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Tilted
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.SherringtonKirkpatrick.Concentration

/-!
# Bounds for the free energy of mixed `p`-spin models

Let `F_N = (1/N) E log Z_N` be the free energy of a mixed `p`-spin model on `N` sites with
covariance function `ξ` and independent external fields of law `κ`. Without the Gaussian energies
the spins are independent, and the free energy is `log 2 + E log cosh h`. This file proves that the
energies raise it by at most `ξ(1) / 2`, and that it depends on `κ` in a Lipschitz way.

## Main results

* `TauCeti.SherringtonKirkpatrick.le_freeEnergy` and
  `TauCeti.SherringtonKirkpatrick.freeEnergy_le`:
  `log 2 + E log cosh h ≤ F_N ≤ log 2 + E log cosh h + ξ(1) / 2`. The lower bound is for `N ≥ 1`
  and external fields with a finite first moment.
* `TauCeti.SherringtonKirkpatrick.edist_freeEnergy_le_wassersteinEDist_one`: the free energies for
  two laws of the external fields differ by at most the `1`-Wasserstein distance of the laws.
* `TauCeti.SherringtonKirkpatrick.tendsto_eLpNorm_log_partitionFunction_div_sub_iff`: if the
  external fields have a finite first moment, then `(1/N) log Z_N` tends to a number `F` in `L¹` if
  and only if `F_N` tends to `F`.

## Implementation notes

Both bounds are Jensen's inequality for the energies, given the external fields: log-sum-exp is
convex, and the logarithm is concave.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 1.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.SherringtonKirkpatrick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Without the Gaussian energies the spins are independent, and the partition function is the
product of the `2 cosh (h i)`. -/
theorem partitionFunction_zero_left (h : ι → ℝ) :
    partitionFunction (0, h) = ∏ i, 2 * Real.cosh (h i) := by
  have hc (y : ℝ) : 2 * Real.cosh y = ∑ b : Bool, Real.exp (y * if b then -1 else 1) := by
    simp only [Fintype.sum_bool, Real.cosh_eq, ite_true, Bool.false_eq_true, ite_false, mul_one,
      mul_neg]
    ring
  simp only [hc, Fintype.prod_sum, partitionFunction_def, exponent_def, PiLp.zero_apply, zero_add,
    Real.exp_sum, spin_def]

/-- Without the Gaussian energies, `log Z = ∑ i, log (2 cosh (h i))`. -/
theorem log_partitionFunction_zero_left (h : ι → ℝ) :
    Real.log (partitionFunction (0, h)) = ∑ i, Real.log (2 * Real.cosh (h i)) := by
  rw [partitionFunction_zero_left, Real.log_prod fun i _ ↦ by positivity]

section Energies

variable (ξ : Mixture) (h : ι → ℝ)

private theorem hasGaussianLaw_energy (x : ι → Bool) :
    HasGaussianLaw (fun H : EuclideanSpace ℝ (ι → Bool) ↦ H x)
      (multivariateGaussian 0 (energyCovariance ξ ι)) :=
  (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 (energyCovariance ξ ι))).map_fun
    (EuclideanSpace.proj x)

private theorem integral_energy (x : ι → Bool) :
    ∫ H : EuclideanSpace ℝ (ι → Bool), H x ∂multivariateGaussian 0 (energyCovariance ξ ι) = 0 := by
  simp [Probability.integral_eval_multivariateGaussian]

private theorem integrable_exponent (x : ι → Bool) :
    Integrable (fun H : EuclideanSpace ℝ (ι → Bool) ↦ exponent (H, h) x)
      (multivariateGaussian 0 (energyCovariance ξ ι)) := by
  simp only [exponent_def]
  exact (hasGaussianLaw_energy ξ x).memLp_two.integrable one_le_two |>.add (integrable_const _)

private theorem integral_exp_exponent_le (x : ι → Bool) :
    ∫ H, Real.exp (exponent (H, h) x) ∂multivariateGaussian 0 (energyCovariance ξ ι) ≤
      Real.exp (exponent (0, h) x) * Real.exp (Fintype.card ι * ξ.covarianceFunction 1 / 2) := by
  have hv : Var[fun H : EuclideanSpace ℝ (ι → Bool) ↦ H x;
      multivariateGaussian 0 (energyCovariance ξ ι)] ≤
      Fintype.card ι * ξ.covarianceFunction 1 := by
    rw [← covariance_self (by fun_prop),
      covariance_eval_multivariateGaussian (posSemidef_energyCovariance ξ), energyCovariance_apply]
    rcases isEmpty_or_nonempty ι with hι | hι <;> simp
  simp only [exponent_def, Real.exp_add, integral_mul_const, PiLp.zero_apply, Real.exp_zero,
    one_mul]
  rw [(hasGaussianLaw_energy ξ x).integral_exp, integral_energy, zero_add, mul_comm]
  gcongr

/-- **The mean over the energies, from below**: for fixed external fields, the energies do not lower
the mean of `log Z`. -/
theorem sum_log_two_mul_cosh_le_integral_log_partitionFunction :
    ∑ i, Real.log (2 * Real.cosh (h i)) ≤
      ∫ H, Real.log (partitionFunction (H, h)) ∂multivariateGaussian 0 (energyCovariance ξ ι) := by
  have hJ := Finset.univ.log_sum_exp_integral_le fun x _ ↦ integrable_exponent ξ h x
  have he (x : ι → Bool) : ∫ H, exponent (H, h) x ∂multivariateGaussian 0 (energyCovariance ξ ι) =
      exponent (0, h) x := by
    simp only [exponent_def]
    rw [integral_add ((hasGaussianLaw_energy ξ x).memLp_two.integrable one_le_two)
      (integrable_const _), integral_energy]
    simp
  simpa only [he, ← partitionFunction_def, log_partitionFunction_zero_left] using hJ

/-- **The mean over the energies, from above**: for fixed external fields, the energies raise the
mean of `log Z` by at most `N ξ(1) / 2`. -/
theorem integral_log_partitionFunction_le_sum_log_two_mul_cosh_add :
    ∫ H, Real.log (partitionFunction (H, h)) ∂multivariateGaussian 0 (energyCovariance ξ ι) ≤
      ∑ i, Real.log (2 * Real.cosh (h i)) + Fintype.card ι * ξ.covarianceFunction 1 / 2 := by
  have hexp (x : ι → Bool) : Integrable (fun H ↦ Real.exp (exponent (H, h) x))
      (multivariateGaussian 0 (energyCovariance ξ ι)) := by
    simp only [exponent_def, Real.exp_add]
    simpa using ((hasGaussianLaw_energy ξ x).integrable_exp_mul_gaussianReal 1).mul_const _
  have hJ := Finset.univ.integral_log_sum_exp_le (fun x _ ↦ integrable_exponent ξ h x)
    fun x _ ↦ hexp x
  simp only [← partitionFunction_def] at hJ
  have hsum : ∑ x, ∫ H, Real.exp (exponent (H, h) x)
      ∂multivariateGaussian 0 (energyCovariance ξ ι) ≤
      partitionFunction (0, h) * Real.exp (Fintype.card ι * ξ.covarianceFunction 1 / 2) := by
    rw [partitionFunction_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ ↦ integral_exp_exponent_le ξ h x
  refine hJ.trans ((Real.log_le_log (Finset.sum_pos (fun x _ ↦ integral_exp_pos (hexp x))
    Finset.univ_nonempty) hsum).trans_eq ?_)
  rw [Real.log_mul (partitionFunction_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
    log_partitionFunction_zero_left]

end Energies

section Disorder

variable (ξ : Mixture) {κ : Measure ℝ}

private theorem integrable_log_two_mul_cosh [IsFiniteMeasure κ] (hκ : Integrable id κ) :
    Integrable (fun x ↦ Real.log (2 * Real.cosh x)) κ := by
  refine ((integrable_const (Real.log 2)).add hκ.abs).mono'
    (Real.measurable_cosh.const_mul 2).log.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have h2 : (0 : ℝ) < 2 := two_pos
  have h1 := Real.one_le_cosh x
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.log_mul h2.ne' (by positivity)]
  simpa using Real.log_cosh_le_abs x

private theorem integral_log_two_mul_cosh [IsProbabilityMeasure κ] (hκ : Integrable id κ) :
    ∫ x, Real.log (2 * Real.cosh x) ∂κ = Real.log 2 + ∫ x, Real.log (Real.cosh x) ∂κ := by
  have h (x : ℝ) : Real.log (Real.cosh x) = Real.log (2 * Real.cosh x) - Real.log 2 := by
    rw [Real.log_mul two_ne_zero (by positivity), add_sub_cancel_left]
  simp only [h]
  rw [integral_sub (integrable_log_two_mul_cosh hκ) (integrable_const _)]
  simp

omit [DecidableEq ι] in
private theorem integral_sum_log_two_mul_cosh [IsProbabilityMeasure κ] (hκ : Integrable id κ) :
    Integrable (fun h : ι → ℝ ↦ ∑ i, Real.log (2 * Real.cosh (h i))) (Measure.pi fun _ ↦ κ) ∧
      ∫ h : ι → ℝ, ∑ i, Real.log (2 * Real.cosh (h i)) ∂Measure.pi (fun _ ↦ κ) =
        Fintype.card ι * (Real.log 2 + ∫ x, Real.log (Real.cosh x) ∂κ) := by
  have hi := integrable_log_two_mul_cosh hκ
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ ↦ κ) hi, ?_⟩
  rw [integral_finset_sum_comp_eval _ fun _ _ ↦ hi]
  simp only [integral_log_two_mul_cosh hκ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem integrable_log_partitionFunction [IsFiniteMeasure κ] (hκ : Integrable id κ) :
    Integrable (fun ω ↦ Real.log (partitionFunction ω)) (disorderLaw ξ κ ι) :=
  memLp_one_iff_integrable.1 (memLp_log_partitionFunction ξ (p := 1)
    (memLp_one_iff_integrable.2 hκ))

/-- The free energy as an iterated integral, first over the energies and then over the external
fields; the inner integral is integrable. -/
private theorem freeEnergy_eq_integral_integral [IsProbabilityMeasure κ] (hκ : Integrable id κ)
    (N : ℕ) :
    Integrable (fun h : Fin N → ℝ ↦ ∫ H, Real.log (partitionFunction (H, h))
      ∂multivariateGaussian 0 (energyCovariance ξ (Fin N))) (Measure.pi fun _ ↦ κ) ∧
    freeEnergy ξ κ N = (∫ h : Fin N → ℝ, ∫ H, Real.log (partitionFunction (H, h))
      ∂multivariateGaussian 0 (energyCovariance ξ (Fin N)) ∂Measure.pi fun _ ↦ κ) / N := by
  have hZ := integrable_log_partitionFunction (ι := Fin N) ξ hκ
  rw [disorderLaw_def] at hZ
  exact ⟨hZ.integral_prod_right, by rw [freeEnergy_def, disorderLaw_def, integral_prod_symm _ hZ]⟩

/-- If the external fields have no finite first moment, the free energy is `0`, by the convention
for integrals of functions that are not integrable. -/
theorem freeEnergy_eq_zero_of_not_integrable [IsFiniteMeasure κ] (hκ : ¬Integrable id κ) (N : ℕ) :
    freeEnergy ξ κ N = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [freeEnergy_def]
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  have h := memLp_log_partitionFunction_iff (ι := Fin N) ξ (κ := κ) (p := 1)
  simp only [ENNReal.coe_one, memLp_one_iff_integrable] at h
  rw [freeEnergy_def, integral_undef (mt h.1 hκ), zero_div]

/-- **Lower bound for the free energy**: `log 2 + E log cosh h ≤ F_N` for `N ≥ 1` and external
fields with a finite first moment. There is equality without the Gaussian energies. -/
theorem le_freeEnergy [IsProbabilityMeasure κ] (hκ : Integrable id κ) {N : ℕ} (hN : N ≠ 0) :
    Real.log 2 + ∫ x, Real.log (Real.cosh x) ∂κ ≤ freeEnergy ξ κ N := by
  obtain ⟨hi, he⟩ := integral_sum_log_two_mul_cosh (ι := Fin N) hκ
  obtain ⟨hZ, hF⟩ := freeEnergy_eq_integral_integral ξ hκ N
  rw [Fintype.card_fin] at he
  rw [hF, le_div_iff₀ (by positivity), mul_comm, ← he]
  exact integral_mono hi hZ fun h ↦
    sum_log_two_mul_cosh_le_integral_log_partitionFunction ξ h

/-- **Upper bound for the free energy**: `F_N ≤ log 2 + E log cosh h + ξ(1) / 2`. If the external
fields have no finite first moment, then `F_N` and `E log cosh h` are `0` by convention. -/
theorem freeEnergy_le (κ : Measure ℝ) [IsProbabilityMeasure κ] (N : ℕ) :
    freeEnergy ξ κ N ≤
      Real.log 2 + ∫ x, Real.log (Real.cosh x) ∂κ + ξ.covarianceFunction 1 / 2 := by
  have h0 : 0 ≤ Real.log 2 + ∫ x, Real.log (Real.cosh x) ∂κ + ξ.covarianceFunction 1 / 2 := by
    have := Real.log_nonneg one_le_two
    have : 0 ≤ ∫ x, Real.log (Real.cosh x) ∂κ :=
      integral_nonneg fun x ↦ Real.log_nonneg (Real.one_le_cosh x)
    have := ξ.covarianceFunction_nonneg zero_le_one
    positivity
  rcases eq_or_ne N 0 with rfl | hN
  · simpa [freeEnergy_def] using h0
  by_cases hκ : Integrable id κ; swap
  · rwa [freeEnergy_eq_zero_of_not_integrable ξ hκ]
  obtain ⟨hi, he⟩ := integral_sum_log_two_mul_cosh (ι := Fin N) hκ
  obtain ⟨hZ, hF⟩ := freeEnergy_eq_integral_integral ξ hκ N
  rw [hF, div_le_iff₀ (by positivity)]
  refine (integral_mono hZ (hi.add (integrable_const _)) fun h ↦
    integral_log_partitionFunction_le_sum_log_two_mul_cosh_add ξ h).trans_eq ?_
  rw [integral_add' hi (integrable_const _), he]
  simp only [Fintype.card_fin, integral_const, probReal_univ, one_smul]
  ring

/-- Changing the external fields changes the mean of `log Z` over the energies by at most
`∑ i, |h i - h' i|`. -/
private theorem abs_integral_log_partitionFunction_sub_le (h h' : ι → ℝ) :
    |∫ H, Real.log (partitionFunction (H, h)) ∂multivariateGaussian 0 (energyCovariance ξ ι) -
      ∫ H, Real.log (partitionFunction (H, h')) ∂multivariateGaussian 0 (energyCovariance ξ ι)| ≤
      ∑ i, |h i - h' i| := by
  have hi (h : ι → ℝ) : Integrable (fun H ↦ Real.log (partitionFunction (H, h)))
      (multivariateGaussian 0 (energyCovariance ξ ι)) := by
    simp only [partitionFunction_def]
    exact Finset.univ.integrable_log_sum_exp fun x _ ↦ integrable_exponent ξ h x
  rw [← integral_sub (hi h) (hi h')]
  have h := norm_integral_le_of_norm_le_const (μ := multivariateGaussian 0 (energyCovariance ξ ι))
    (.of_forall fun H ↦ (Real.norm_eq_abs _).trans_le (abs_log_partitionFunction_sub_le H h h'))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- For a coupling of the laws `κ` and `κ'` of the external fields, the free energies differ by at
most the mean of `|x - y|`. -/
private theorem abs_freeEnergy_sub_le {κ' : Measure ℝ} [IsProbabilityMeasure κ]
    [IsProbabilityMeasure κ'] {π : Measure (ℝ × ℝ)} (hπ : IsCoupling π κ κ')
    (hκ : Integrable id κ) (hκ' : Integrable id κ') {N : ℕ} (hN : N ≠ 0) :
    |freeEnergy ξ κ N - freeEnergy ξ κ' N| ≤ ∫ z, |z.1 - z.2| ∂π := by
  have := hπ.isProbabilityMeasure
  have hD : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) π :=
    ((hπ.integrable_comp_fst hκ).sub (hπ.integrable_comp_snd hκ')).abs
  obtain ⟨hZ, hF⟩ := freeEnergy_eq_integral_integral ξ hκ N
  obtain ⟨hZ', hF'⟩ := freeEnergy_eq_integral_integral ξ hκ' N
  rw [hF, hF', ← sub_div, abs_div, Nat.abs_cast]
  rw [div_le_iff₀ (by positivity), (IsCoupling.pi fun _ ↦ hπ).integral_sub_integral_eq hZ hZ']
  have hs : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ ∑ i, |z.1 i - z.2 i|)
      ((Measure.pi fun _ ↦ π).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact integrable_finsetSum _ fun i _ ↦ integrable_comp_eval (μ := fun _ ↦ π) hD
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hs (.of_forall fun z ↦ ?_)).trans_eq ?_
  · exact abs_integral_log_partitionFunction_sub_le ξ z.1 z.2
  rw [integral_map (by fun_prop) (by fun_prop), integral_finset_sum_comp_eval _ fun _ _ ↦ hD]
  simp [mul_comm]

/-- **The free energy is Lipschitz in the law of the external fields**: for two probability
measures, `|F_N(κ) - F_N(κ')|` is at most their `1`-Wasserstein distance. No moment is assumed: if
neither law has a finite first moment, both free energies are `0` by convention, and if only one
has, the distance is infinite. -/
theorem edist_freeEnergy_le_wassersteinEDist_one (κ κ' : Measure ℝ) [IsProbabilityMeasure κ]
    [IsProbabilityMeasure κ'] (N : ℕ) :
    edist (freeEnergy ξ κ N) (freeEnergy ξ κ' N) ≤ wassersteinEDist 1 κ κ' := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [freeEnergy_def]
  refine le_wassersteinEDist fun π hπ ↦ ?_
  have hcost : eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π = ∫⁻ z, ‖z.1 - z.2‖ₑ ∂π := by
    rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
    simp [eDist_eq_eNorm_sub]
  rw [hcost]
  by_cases hD : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2) π; swap
  · have : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂π = ∞ := by
      by_contra h
      exact hD ⟨by fun_prop, Ne.lt_top h⟩
    simp [this]
  have h1 : Integrable id κ ↔ Integrable (fun z : ℝ × ℝ ↦ z.1) π := by
    rw [← hπ.fst_eq]
    exact integrable_map_measure (by fun_prop) (by fun_prop)
  have h2 : Integrable id κ' ↔ Integrable (fun z : ℝ × ℝ ↦ z.2) π := by
    rw [← hπ.snd_eq]
    exact integrable_map_measure (by fun_prop) (by fun_prop)
  by_cases hκ : Integrable id κ
  · have hκ' : Integrable id κ' := h2.2 (((h1.1 hκ).sub hD).congr (.of_forall fun z ↦ by simp))
    rw [edist_dist, Real.dist_eq, ← ofReal_integral_norm_eq_lintegral_eNorm hD]
    exact ENNReal.ofReal_le_ofReal (abs_freeEnergy_sub_le ξ hπ hκ hκ' hN)
  · have hκ' : ¬Integrable id κ' := fun h ↦
      hκ (h1.2 (((h2.1 h).add hD).congr (.of_forall fun z ↦ by simp)))
    simp [freeEnergy_eq_zero_of_not_integrable, hκ, hκ']

/-- **Convergence of the free energy.** If the external fields have a finite first moment, then
`(1/N) log Z_N` tends to `F` in `L¹`, that is, `E |(1/N) log Z_N - F| → 0`, if and only if the free
energy `F_N` tends to `F`. -/
theorem tendsto_eLpNorm_log_partitionFunction_div_sub_iff [IsProbabilityMeasure κ]
    (hκ : Integrable id κ) {F : ℝ} :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ Real.log (partitionFunction ω) / N - F) 1
      (disorderLaw ξ κ (Fin N))) atTop (𝓝 0) ↔ Tendsto (freeEnergy ξ κ) atTop (𝓝 F) := by
  have hX (N : ℕ) : Integrable (fun ω ↦ Real.log (partitionFunction ω) / N)
      (disorderLaw ξ κ (Fin N)) := (integrable_log_partitionFunction ξ hκ).div_const _
  rw [tendsto_iff_edist_tendsto_0]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) fun N ↦ ?_, fun h ↦ ?_⟩
  · have e : freeEnergy ξ κ N - F =
        ∫ ω, (Real.log (partitionFunction ω) / N - F) ∂disorderLaw ξ κ (Fin N) := by
      rw [integral_sub (hX N) (integrable_const _), integral_div, freeEnergy_def]
      simp
    have hm : AEStronglyMeasurable (fun ω ↦ Real.log (partitionFunction ω) / N - F)
        (disorderLaw ξ κ (Fin N)) := ((hX N).sub (integrable_const F)).aestronglyMeasurable
    rw [eDist_eq_eNorm_sub, e, eLpNorm_one_eq_lintegral_eNorm hm]
    exact eNorm_integral_le_lintegral_eNorm _
  · have hlim := (tendsto_eLpNorm_log_partitionFunction_div_sub_freeEnergy ξ hκ).add h
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun N ↦ ?_
    have h := eLpNorm_add_le (f := fun ω ↦ Real.log (partitionFunction ω) / N - freeEnergy ξ κ N)
      (g := fun _ ↦ freeEnergy ξ κ N - F) (μ := disorderLaw ξ κ (Fin N)) le_rfl
    have hc (c : ℝ) : eLpNorm (fun _ ↦ c) 1 (disorderLaw ξ κ (Fin N)) = ‖c‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
      simp
    simpa [Pi.add_def, hc, eDist_eq_eNorm_sub] using h

end Disorder

end TauCeti.SherringtonKirkpatrick
