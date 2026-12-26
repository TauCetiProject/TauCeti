/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Relations

/-!
# Maxima of products of independent circular Gaussians

For `N` independent pairs of standard circular Gaussians, the expected largest product modulus
is at least `log N / (2e)`. Independence is imposed on the pairs, and the law of each pair is
the product Gaussian law, so all `2N` scalar coordinates are independent. The result holds on
any probability realization. The underlying tail estimate bounds the probability that the
maximum is at most any real threshold.

The logarithmic growth of these products is the scalar obstruction to domination of diagonal
Gaussian products by a single Gaussian sum on finite supremum spaces.

Both estimates feed the tail bound
`TauCeti.Probability.exp_neg_two_mul_le_measureReal_norm_mul_gt_properComplexGaussianScalar`,
an exponential lower tail with rate `2` and constant `1`, into the general iid-maximum bounds
`ProbabilityTheory.iIndepFun.measureReal_setOf_max_le_le_exp_of_tail` and
`ProbabilityTheory.iIndepFun.log_card_div_mul_one_sub_exp_le_integral_max_of_tail`. The latter is
Markov's inequality at the threshold `log N / 2`, and gives `log N / 2 * (1 - e⁻¹)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {Z : ι → Ω → ℂ × ℂ}

/-- The law of a circular Gaussian product modulus exceeds each `s ≥ 0` with probability at
least `exp (-2s)`. -/
private theorem exp_neg_two_mul_le_measureReal_Ioi_map_norm_mul {s : ℝ} (hs : 0 ≤ s) :
    1 * Real.exp (-(2 * s)) ≤ ((properComplexGaussianScalar.prod properComplexGaussianScalar).map
      (fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖)).real (Ioi s) := by
  rw [one_mul, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  exact exp_neg_two_mul_le_measureReal_norm_mul_gt_properComplexGaussianScalar hs

/-- The maximum of `N` independent circular Gaussian product moduli is at most `t`
with probability at most `exp (-N exp (-2t))`. -/
theorem measureReal_sup'_norm_mul_le_le_exp_properComplexGaussianScalar (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) P) (t : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) ≤ t} ≤
      Real.exp (-(Fintype.card ι * Real.exp (-(2 * t)))) := by
  simpa only [one_mul, Function.comp_apply] using
    (hindep.comp (fun _ z ↦ ‖z.1 * z.2‖) (fun _ ↦ by fun_prop))
      |>.measureReal_setOf_max_le_le_exp_of_tail
      (fun i ↦ (hasLaw_map (X := fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖) (by fun_prop)).fun_comp (hlaw i))
      (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _)
      (fun _ ↦ exp_neg_two_mul_le_measureReal_Ioi_map_norm_mul) t

/-- The expected largest modulus of `N` independent products of standard circular Gaussians
is at least `log N / (2e)`. -/
theorem log_card_div_le_integral_sup'_norm_mul_properComplexGaussianScalar
    (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) P) :
    Real.log (Fintype.card ι) / (2 * Real.exp 1) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) ∂P := by
  have hi := ((memLp_id_properComplexGaussianScalar 1 (by simp)).integrable le_rfl).norm
  have hpair : Integrable (fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) := by
    simpa only [norm_mul, id_eq] using hi.mul_prod hi
  -- Since `e⁻¹ < 1 / 2`, the factor `1 - e⁻¹` is at least `e⁻¹`.
  have he : (Real.exp 1)⁻¹ ≤ 1 - Real.exp (-1) := by
    have h := Real.exp_neg_one_lt_half
    rw [Real.exp_neg] at h ⊢
    linarith
  calc _ = Real.log (Fintype.card ι) / 2 * (Real.exp 1)⁻¹ := by ring
    _ ≤ Real.log (Fintype.card ι) / 2 * (1 - Real.exp (-1)) := by gcongr
    _ ≤ _ := (hindep.comp (fun _ z ↦ ‖z.1 * z.2‖) (fun _ ↦ by fun_prop))
      |>.log_card_div_mul_one_sub_exp_le_integral_max_of_tail
        (fun i ↦ (hasLaw_map (X := fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖) (by fun_prop)).fun_comp (hlaw i))
        (fun _ ↦ .of_forall fun _ ↦ norm_nonneg _)
        ((integrable_map_measure (by fun_prop) (by fun_prop)).2 hpair) two_pos
        (fun _ ↦ exp_neg_two_mul_le_measureReal_Ioi_map_norm_mul)

end ProbabilityTheory.iIndepFun
