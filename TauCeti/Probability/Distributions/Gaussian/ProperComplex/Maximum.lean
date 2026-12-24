/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Exponential.Maximum
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Second moments of complex Gaussian maxima

For `N ≥ 1` standard circular complex Gaussian variables, the mean of the largest squared
modulus is at most `log N + 1`. Equivalently, the `L²` norm of the largest modulus is at most
`√(log N + 1)`. These estimates require only the marginal laws, allowing dependent variables.
They control the single Gaussian maximum in comparisons with maxima of Gaussian products.

The squared moduli have rate-one exponential laws, so the estimate is the exponential maximum
bound. It is sharper than the bound `√(2 log(2N))` used for comparison with real Gaussians.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {g : ι → Ω → ℂ}

/-- The expected largest squared modulus of `N ≥ 1` standard circular Gaussian variables
is at most `log N + 1`. Independence is not required. -/
theorem integral_sup'_norm_sq_le_log_card_add_one_properComplexGaussianScalar
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖ ^ 2) ∂P ≤
      log (Fintype.card ι) + 1 := by
  have hsq (i : ι) : HasLaw (fun ω ↦ ‖g i ω‖ ^ 2) (expMeasure 1) P := by
    simpa only [map_norm_sq_properComplexGaussianScalar, Function.comp_def] using
      (hasLaw_map (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable).comp (hg i)
  simpa only [div_one] using
    integral_sup'_le_log_card_add_one_div_of_hasLaw_expMeasure zero_lt_one hsq

/-- The `L²` norm of the largest modulus of `N ≥ 1` standard circular Gaussian variables
is at most `√(log N + 1)`, even for dependent variables. -/
theorem eLpNorm_sup'_norm_two_le_sqrt_log_card_add_one_properComplexGaussianScalar
    (hg : ∀ i, HasLaw (g i) properComplexGaussianScalar P) :
    eLpNorm (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖)) 2 P ≤
      ENNReal.ofReal (√(log (Fintype.card ι) + 1)) := by
  let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖)
  have hM : MemLp M 2 P := by
    have h := memLp_finset_sup' Finset.univ_nonempty fun i _ ↦
      ((hg i).memLp (memLp_id_properComplexGaussianScalar 2 (by simp))).norm
    apply (memLp_congr_ae _).mp h
    filter_upwards [] with ω
    exact Finset.sup'_apply Finset.univ_nonempty (fun i ω ↦ ‖g i ω‖) ω
  have hnonneg (ω : Ω) : 0 ≤ M ω := (norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖g i ω‖) (Finset.mem_univ (Classical.arbitrary ι)))
  have hsq (ω : Ω) : M ω ^ 2 =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖ ^ 2) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ‖g i ω‖)
    apply le_antisymm
    · dsimp only [M]
      rw [hi]
      exact Finset.le_sup' (fun j ↦ ‖g j ω‖ ^ 2) (Finset.mem_univ i)
    · exact Finset.sup'_le _ _ fun j _ ↦
        (sq_le_sq₀ (norm_nonneg _) (hnonneg ω)).2
          (Finset.le_sup' (fun i ↦ ‖g i ω‖) (Finset.mem_univ j))
  rw [hM.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hnonneg _),
    Real.rpow_two, inv_eq_one_div, ← sqrt_eq_rpow, hsq]
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt
    (integral_sup'_norm_sq_le_log_card_add_one_properComplexGaussianScalar hg))

end TauCeti.Probability
