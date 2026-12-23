/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Tail
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Relations
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Maxima of products of independent circular Gaussians

For `N` independent pairs of standard circular Gaussians, the expected largest product modulus
is at least `log N / (2e)`. Independence is imposed on the pairs, and the law of each pair is
the product Gaussian law, so all `2N` scalar coordinates are independent. The result holds on
any probability realization. The underlying tail estimate bounds the probability that the
maximum is at most any nonnegative threshold.

The logarithmic growth of these products is the scalar obstruction to domination of diagonal
Gaussian products by a single Gaussian sum on finite supremum spaces.

The distribution estimate uses `TauCeti.Probability.measureReal_setOf_max_le_iid`.
The expectation bound then applies `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` at
the threshold `log N / 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {Z : ι → Ω → ℂ × ℂ}

/-- The maximum of `N` independent circular Gaussian product moduli is at most `t ≥ 0`
with probability at most `exp (-N exp (-2t))`. -/
theorem measureReal_sup'_norm_mul_le_le_exp (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) ≤ t} ≤
      Real.exp (-(Fintype.card ι * Real.exp (-(2 * t)))) := by
  let ν := (properComplexGaussianScalar.prod properComplexGaussianScalar).map
    (fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hmap : HasLaw (fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖) ν
      (properComplexGaussianScalar.prod properComplexGaussianScalar) := hasLaw_map (by fun_prop)
  have htail : Real.exp (-(2 * t)) ≤ ν.real (Ioi t) := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    exact exp_neg_two_mul_le_measureReal_norm_mul_gt ht
  have hcdf : cdf ν t ≤ 1 - Real.exp (-(2 * t)) := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
    linarith
  calc _ = cdf ν t ^ Fintype.card ι :=
        measureReal_setOf_max_le_iid
          (hindep.comp (fun _ z ↦ ‖z.1 * z.2‖) (fun _ ↦ by fun_prop))
          (fun i ↦ hmap.fun_comp (hlaw i)) t
    _ ≤ Real.exp (-Real.exp (-(2 * t))) ^ Fintype.card ι :=
      pow_le_pow_left₀ (cdf_nonneg ν t)
        (hcdf.trans (Real.one_sub_le_exp_neg _)) _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The expected largest modulus of `N` independent products of standard circular Gaussians
is at least `log N / (2e)`. -/
theorem log_card_div_le_integral_sup'_norm_mul (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) P) :
    Real.log (Fintype.card ι) / (2 * Real.exp 1) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖) ∂P := by
  have : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  let t := Real.log (Fintype.card ι) / 2
  let M := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
    (by norm_num)
  have hsmall : P.real {ω | M ω ≤ t} ≤ Real.exp (-1) := by
    have hc : (Fintype.card ι : ℝ) * Real.exp (-(2 * t)) = 1 := by
      dsimp [t]
      rw [show -(2 * (Real.log (Fintype.card ι) / 2)) =
        -Real.log (Fintype.card ι) by ring, Real.exp_neg, Real.exp_log hN,
        mul_inv_cancel₀ hN.ne']
    simpa only [hc] using measureReal_sup'_norm_mul_le_le_exp hindep hlaw ht
  have hge : (Real.exp 1)⁻¹ ≤ P.real {ω | t ≤ M ω} := by
    have h := measureReal_union_le (μ := P) {ω | M ω ≤ t} {ω | t ≤ M ω}
    rw [show {ω | M ω ≤ t} ∪ {ω | t ≤ M ω} = univ from
      eq_univ_of_forall fun ω ↦ le_total (M ω) t, probReal_univ] at h
    rw [Real.exp_neg] at hsmall
    have he : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
      simpa only [one_div, inv_inv, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    linarith
  have hi := ((memLp_id_properComplexGaussianScalar 1 (by simp)).integrable le_rfl).norm
  have hpair : Integrable (fun z : ℂ × ℂ ↦ ‖z.1 * z.2‖)
      (properComplexGaussianScalar.prod properComplexGaussianScalar) := by
    simpa only [norm_mul, id_eq] using hi.mul_prod hi
  have hint : Integrable M P := integrable_finset_sup' (s := Finset.univ)
    (f := fun i ω ↦ ‖(Z i ω).1 * (Z i ω).2‖) Finset.univ_nonempty
    (fun i _ ↦ (hlaw i).integrable_fun_comp hpair)
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω ↦
    (norm_nonneg ((Z (Classical.arbitrary ι) ω).1 * (Z (Classical.arbitrary ι) ω).2)).trans
      (Finset.le_sup' (fun i ↦ ‖(Z i ω).1 * (Z i ω).2‖)
        (Finset.mem_univ (Classical.arbitrary ι)))
  calc _ = t * (Real.exp 1)⁻¹ := by dsimp [t]; ring
    _ ≤ t * P.real {ω | t ≤ M ω} := mul_le_mul_of_nonneg_left hge ht
    _ ≤ ∫ ω, M ω ∂P := mul_meas_ge_le_integral_of_nonneg (.of_forall hM0) hint t

end TauCeti.Probability
