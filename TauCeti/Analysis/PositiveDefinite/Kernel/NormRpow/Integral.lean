/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Powers of distances are conditionally strictly negative definite on measures

Let `E` be a finite-dimensional real inner product space and `0 < α < 2`. For finite measures
`μ` and `ν` on `E` of equal total mass with finite moments of order `α`, the energies
`I(μ, ν) = ∫∫ ‖x - y‖ ^ α dμ dν` satisfy
`I(μ, μ) + I(ν, ν) ≤ 2 I(μ, ν)`,
with equality only when `μ = ν`. Equivalently, `-‖x - y‖ ^ α` is strictly positive definite on
the signed measures `μ - ν` of total mass zero whose parts have moments of order `α`. This is the
measure form of `Matrix.condNegSemidef_norm_sub_rpow`; it is the positive definiteness behind the
uniqueness of equilibrium measures for the Riesz kernels `‖x‖ ^ (-s) / s` with `-2 < s < 0`.

The proof writes the kernel as a superposition of Gaussian kernels. For `t ≥ 0`,
`∫₀^∞ u ^ (-(α + 1)) (1 - exp (-u² t²)) du = C_α t ^ α` with `C_α = Γ(1 - α/2) / α > 0`
(`TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow`). The Gaussian kernel
`exp (-c ‖x - y‖²)` is the characteristic function of the standard Gaussian measure at
`√(2c) • (x - y)`, so its double integral against `(μ - ν) ⊗ (μ - ν)` is
`∫ ‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖² dγ(ξ) ≥ 0` for the characteristic functions `φ_μ`, `φ_ν`
and the standard Gaussian `γ` (`TauCeti.integral_norm_charFun_sub_sq_stdGaussian`). The constant
terms cancel because the masses agree, and Fubini's theorem applies to each of the three energies
separately, since `‖x - y‖ ^ α` is dominated by `2 ^ (max α 1 - 1) (‖x‖ ^ α + ‖y‖ ^ α)`. The
resulting identity expresses the energy defect `2 I(μ, ν) - I(μ, μ) - I(ν, ν)` as `C_α⁻¹` times a
superposition, with positive weights, of these Gaussian energies. It vanishes only if the
characteristic functions agree, which forces `μ = ν`.

The superposition itself, with the Gaussian energies written as double integrals of the kernels
`exp (-u² ‖x - y‖²)`, and the integrability of `‖x - y‖ ^ α` use neither the inner product nor the
finite dimension: they are stated on second-countable seminormed groups.

## Main results

* `TauCeti.integrable_norm_sub_rpow_prod`: `‖x - y‖ ^ α` is integrable against `μ ⊗ ν` when `μ`
  and `ν` have moments of order `α`.
* `TauCeti.integrable_norm_sub_prod`: the case `α = 1`, for measures with first moments.
* `TauCeti.integrableOn_and_integral_rpow_mul_sub_integral_exp`: the power energy of a finite
  measure on `E × E` as a superposition of Gaussian kernel integrals.
* `TauCeti.integrableOn_and_integral_rpow_mul_gaussianEnergy`: the same for the energy defect
  `2 I(μ, ν) - I(μ, μ) - I(ν, ν)`, and `TauCeti.exists_pos_gaussianEnergy_eq_zero`: if the defect
  vanishes, so does one of the Gaussian energies.
* `TauCeti.two_mul_integral_norm_sub_rpow_sub_sub`: the energy defect as a superposition of
  Gaussian kernel energies.
* `TauCeti.integral_norm_sub_rpow_add_le` and `TauCeti.integral_norm_sub_rpow_add_eq_iff`:
  conditional strict negative definiteness of `‖x - y‖ ^ α`.

## References

* I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. 44
  (1938), 522–536.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Theorem 4.4.7 (the kernels `-‖x‖ ^ α`, `0 < α < 2`, through the complete monotonicity of
  the derivative of `r ↦ r ^ (α / 2)`) and Theorem 4.4.8, p. 158.
* The Gaussian superposition argument and its organisation follow
  `TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic`, which treats the logarithmic kernel on
  `ℝ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal

namespace TauCeti

section Superposition

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E} {α : ℝ}

/-- For `0 ≤ α` and finite measures `μ` and `ν` with moments of order `α`, the kernel
`‖x - y‖ ^ α` is integrable against `μ ⊗ ν`. -/
theorem integrable_norm_sub_rpow_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hα : 0 ≤ α)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α) (μ.prod ν) := by
  refine (((hμ.comp_fst ν).add (hν.comp_snd μ)).const_mul (2 ^ (max α 1 - 1))).mono'
    ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hα).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) α)]
  exact (rpow_le_rpow (norm_nonneg _) (norm_sub_le z.1 z.2) hα).trans
    (rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hα)

/-- For finite measures `μ` and `ν` with first moments, the distance `‖x - y‖` is integrable
against `μ ⊗ ν`. -/
theorem integrable_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x ↦ ‖x‖) μ) (hν : Integrable (fun x ↦ ‖x‖) ν) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) (μ.prod ν) := by
  simpa only [rpow_one] using integrable_norm_sub_rpow_prod zero_le_one
    (by simpa only [rpow_one] using hμ) (by simpa only [rpow_one] using hν)

/-! ### Gaussian superposition of the power kernel -/

/-- **Gaussian superposition of a power energy.** For `0 < α < 2` and a finite measure `ρ` on
`E × E` against which `‖x - y‖ ^ α` is integrable, the function
`u ↦ u ^ (-(α + 1)) (ρ(E × E) - ∫ exp (-u² ‖x - y‖²) dρ)` is integrable on `(0, ∞)`, with integral
`C_α ∫ ‖x - y‖ ^ α dρ`, where `C_α = Γ(1 - α/2) / α`. -/
theorem integrableOn_and_integral_rpow_mul_sub_integral_exp (hα0 : 0 < α) (hα2 : α < 2)
    {ρ : Measure (E × E)} [IsFiniteMeasure ρ]
    (hρ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α) ρ) :
    IntegrableOn (fun u ↦ u ^ (-(α + 1)) *
        (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ)) (Ioi 0) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) *
          (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ) =
        Real.Gamma (1 - α / 2) / α * ∫ z, ‖z.1 - z.2‖ ^ α ∂ρ := by
  set C := Real.Gamma (1 - α / 2) / α
  let F : (E × E) → ℝ → ℝ := fun z u ↦
    u ^ (-(α + 1)) * (1 - Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)))
  have hFnn (z : E × E) (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ F z u :=
    mul_nonneg (rpow_nonneg (le_of_lt hu) _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have hsq (z : E × E) (u : ℝ) : u ^ 2 * ‖z.1 - z.2‖ ^ 2 = (‖z.1 - z.2‖ * u) ^ (2 : ℝ) := by
    rw [rpow_two, mul_pow, mul_comm]
  have hsec (z : E × E) : IntegrableOn (F z) (Ioi 0) ∧
      ∫ u in Ioi 0, F z u = ‖z.1 - z.2‖ ^ α * C := by
    simp only [F, hsq]
    exact ⟨integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2,
      integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2⟩
  have hF : Integrable (Function.uncurry F) (ρ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).2
      ⟨Eventually.of_forall fun z ↦ (hsec z).1, ?_⟩
    refine (hρ.mul_const C).congr (Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [← (hsec z).2]
    exact (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      Real.norm_of_nonneg (hFnn z u hu)).symm
  have hinner : ∀ u ∈ Ioi (0 : ℝ), ∫ z, F z u ∂ρ = u ^ (-(α + 1)) *
      (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ) := by
    intro u _
    simp only [F]
    rw [integral_const_mul, integral_sub (integrable_const _)
      (integrable_exp_neg_mul_sq_norm_sub ρ (sq_nonneg u)), integral_const, smul_eq_mul, mul_one]
  have hR : IntegrableOn (fun u ↦ ∫ z, F z u ∂ρ) (Ioi 0) := hF.integral_prod_right
  constructor
  · exact hR.congr_fun hinner measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_integral_swap hF,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [F]; rw [(hsec z).2, mul_comm])

/-- **Gaussian superposition of the power energy defect.** Let `0 < α < 2`, let `μ` and `ν` be
finite measures of equal mass with moments of order `α`, and for `u > 0` let `G u` be the energy
`∫∫ k dμ dμ + ∫∫ k dν dν - 2 ∫∫ k dμ dν` of the Gaussian kernel `k(x, y) = exp (-u² ‖x - y‖²)`. Then
`u ↦ u ^ (-(α + 1)) G u` is integrable on `(0, ∞)`, with integral `C_α` times the defect
`2 ∫∫ ‖x - y‖ ^ α dμ dν - ∫∫ ‖x - y‖ ^ α dμ dμ - ∫∫ ‖x - y‖ ^ α dν dν`, where
`C_α = Γ(1 - α/2) / α`. -/
theorem integrableOn_and_integral_rpow_mul_gaussianEnergy [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) {G : ℝ → ℝ}
    (hG : ∀ u ∈ Ioi (0 : ℝ), G u = (∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
      (∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
        2 * ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν) :
    IntegrableOn (fun u ↦ u ^ (-(α + 1)) * G u) (Ioi 0) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) * G u =
        Real.Gamma (1 - α / 2) / α * (2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) -
          (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) - ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν) := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨i₁, e₁⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hμ hμ)
  obtain ⟨i₂, e₂⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hν hν)
  obtain ⟨i₃, e₃⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hμ hν)
  have hm : ν.real univ = μ.real univ := by simp [measureReal_def, hmass]
  have hpm (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (α.prod β).real univ = α.real univ * β.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hpm, hm] at e₂ e₃ i₂ i₃
  rw [hpm] at e₁ i₁
  set m := μ.real univ
  have hcongr : EqOn (fun u ↦ u ^ (-(α + 1)) * G u)
      ((fun u ↦ 2 * (u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν))) -
        (fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ)) -
        fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν)) (Ioi 0) := by
    intro u hu
    simp only [hG u hu, Pi.sub_apply]
    ring
  refine ⟨IntegrableOn.congr_fun (((i₃.const_mul 2).sub i₁).sub i₂) hcongr.symm measurableSet_Ioi,
    ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' ((i₃.const_mul 2).sub i₁) i₂,
    integral_sub' (i₃.const_mul 2) i₁, integral_const_mul, e₁, e₂, e₃]
  ring

/-- **A vanishing power energy defect forces a vanishing Gaussian energy.** Let `0 < α < 2`, let
`μ` and `ν` be finite measures of equal mass with moments of order `α`, and let `G u` be the
Gaussian kernel energies of `μ - ν`, as in
`TauCeti.integrableOn_and_integral_rpow_mul_gaussianEnergy`. If
`∫∫ ‖x - y‖ ^ α dμ dμ + ∫∫ ‖x - y‖ ^ α dν dν = 2 ∫∫ ‖x - y‖ ^ α dμ dν`, then `G u = 0` for some
`u > 0`. -/
theorem exists_pos_gaussianEnergy_eq_zero [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) {G : ℝ → ℝ}
    (hG : ∀ u ∈ Ioi (0 : ℝ), G u = (∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
      (∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
        2 * ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν)
    (h : (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν =
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) :
    ∃ u > 0, G u = 0 := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨hint, heq⟩ := integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν hG
  have h0 : ∫ u in Ioi 0, u ^ (-(α + 1)) * G u = 0 := by
    rw [heq, ← h]
    ring
  -- A function whose weighted integral is zero is not positive everywhere.
  have key {H : ℝ → ℝ} (hH : IntegrableOn (fun u ↦ u ^ (-(α + 1)) * H u) (Ioi 0))
      (hH0 : ∫ u in Ioi 0, u ^ (-(α + 1)) * H u = 0) : ∃ u ∈ Ioi (0 : ℝ), H u ≤ 0 := by
    by_contra! hpos
    have hw (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 < u ^ (-(α + 1)) * H u :=
      mul_pos (rpow_pos_of_pos hu _) (hpos u hu)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ (hw u hu).le) hH).1 hH0
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
      ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
    obtain ⟨u, hu0, hu⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
    exact (hw u hu).ne' hu0
  obtain ⟨u, hu, hGu⟩ := key hint h0
  obtain ⟨v, hv, hGv⟩ := key (H := fun u ↦ -G u) (by simpa only [mul_neg] using hint.fun_neg)
    (by simp only [mul_neg, integral_neg, h0, neg_zero])
  -- `G` is continuous, so it vanishes between a point where it is `≤ 0` and one where it is `≥ 0`.
  have hE (ρ : Measure (E × E)) [IsFiniteMeasure ρ] :
      Continuous fun u : ℝ ↦ ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ :=
    continuous_of_dominated (bound := fun _ ↦ 1)
      (fun u ↦ (integrable_exp_neg_mul_sq_norm_sub ρ (sq_nonneg u)).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      (integrable_const 1) (ae_of_all _ fun z ↦ by fun_prop)
  have hcont : ContinuousOn G (Ioi 0) :=
    (((hE (μ.prod μ)).add (hE (ν.prod ν))).sub
      ((hE (μ.prod ν)).const_mul 2)).continuousOn.congr hG
  obtain ⟨w, hw, hGw⟩ := isPreconnected_Ioi.intermediate_value hu hv hcont
    ⟨hGu, neg_nonpos.1 hGv⟩
  exact ⟨w, hw, hGw⟩

end Superposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {α : ℝ}

/-! ### Conditional strict negative definiteness -/

/-- **The power energy defect as a superposition of Gaussian kernel energies.** For `0 < α < 2`
and finite measures `μ` and `ν` on `E` of equal mass with moments of order `α`,
`2 ∫∫ ‖x - y‖ ^ α dμ dν - ∫∫ ‖x - y‖ ^ α dμ dμ - ∫∫ ‖x - y‖ ^ α dν dν` equals
`C_α⁻¹ ∫₀^∞ u ^ (-(α + 1)) ∫ ‖φ_μ(√(2u²) • ξ) - φ_ν(√(2u²) • ξ)‖² dγ(ξ) du`, where
`C_α = Γ(1 - α/2) / α` and `γ` is the standard Gaussian measure. -/
theorem two_mul_integral_norm_sub_rpow_sub_sub [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) - (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) -
        ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν =
      (Real.Gamma (1 - α / 2) / α)⁻¹ * ∫ u in Ioi 0, u ^ (-(α + 1)) *
        ∫ ξ, ‖charFun μ (√(2 * u ^ 2) • ξ) - charFun ν (√(2 * u ^ 2) • ξ)‖ ^ 2
          ∂stdGaussian E := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  rw [(integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν
    fun u _ ↦ integral_norm_charFun_sub_sq_stdGaussian (sq_nonneg u)).2,
    inv_mul_cancel_left₀ (gamma_one_sub_div_div_pos hα0 hα2).ne']

/-- **Conditional negative definiteness of `‖x - y‖ ^ α`.** For `0 < α < 2` and finite measures
`μ` and `ν` on `E` of equal mass with moments of order `α`,
`∫∫ ‖x - y‖ ^ α dμ dμ + ∫∫ ‖x - y‖ ^ α dν dν ≤ 2 ∫∫ ‖x - y‖ ^ α dμ dν`. -/
theorem integral_norm_sub_rpow_add_le [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν ≤
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν := by
  have hnonneg : 0 ≤ 2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) - (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) -
      ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν := by
    rw [two_mul_integral_norm_sub_rpow_sub_sub hmass hα0 hα2 hμ hν]
    exact mul_nonneg (inv_nonneg.2 (gamma_one_sub_div_div_pos hα0 hα2).le)
      (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (rpow_nonneg (le_of_lt hu) _) (integral_nonneg fun ξ ↦ sq_nonneg _))
  linarith

/-- **Conditional strict negative definiteness of `‖x - y‖ ^ α`.** For `0 < α < 2` and finite
measures `μ` and `ν` on `E` of equal mass with moments of order `α`,
`∫∫ ‖x - y‖ ^ α dμ dμ + ∫∫ ‖x - y‖ ^ α dν dν = 2 ∫∫ ‖x - y‖ ^ α dμ dν` only when `μ = ν`. -/
theorem integral_norm_sub_rpow_add_eq_iff [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν =
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν ↔ μ = ν := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨u, hu, hDu⟩ := exists_pos_gaussianEnergy_eq_zero hmass hα0 hα2 hμ hν
    (fun u _ ↦ integral_norm_charFun_sub_sq_stdGaussian (sq_nonneg u)) heq
  -- At that `u`, the characteristic functions agree at `r • ξ` for almost every, hence (by
  -- continuity and the full support of the standard Gaussian) every, `ξ`.
  set r := √(2 * u ^ 2)
  have hr : r ≠ 0 := by positivity
  have hcont : Continuous fun ξ : E ↦ charFun μ (r • ξ) - charFun ν (r • ξ) :=
    (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r)).sub
      (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r))
  have hint : Integrable (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) (stdGaussian E) :=
    (integrable_norm_charFun_sub_sq μ ν _).comp_measurable (measurable_const_smul r)
  have hae' : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg _) hint).1 hDu
  have hall : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq (stdGaussian E) (hcont.norm.pow 2) continuous_const).1 hae'
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun hall (r⁻¹ • t)
  simpa [smul_inv_smul₀ hr, sub_eq_zero] using ht

end TauCeti
