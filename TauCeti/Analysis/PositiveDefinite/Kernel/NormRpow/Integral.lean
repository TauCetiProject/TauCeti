/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Prod.Swap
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
and the standard Gaussian `γ`. The constant terms cancel because the masses agree, and Fubini's
theorem applies to each of the three energies separately, since `‖x - y‖ ^ α` is dominated by
`2 ^ α (‖x‖ ^ α + ‖y‖ ^ α)`. The resulting identity expresses the energy defect
`2 I(μ, ν) - I(μ, μ) - I(ν, ν)` as `C_α⁻¹` times a superposition, with positive weights, of these
Gaussian energies. It vanishes only if the characteristic functions agree, which forces `μ = ν`.

## Main results

* `TauCeti.integrable_norm_sub_rpow_prod`: `‖x - y‖ ^ α` is integrable against `μ ⊗ ν` when `μ`
  and `ν` have moments of order `α`.
* `TauCeti.integral_exp_neg_mul_sq_norm_sub_prod`: the Gaussian kernel integrated against
  `μ ⊗ ν` as a Gaussian average of `φ_μ · conj φ_ν`.
* `TauCeti.integral_norm_charFun_sub_sq_stdGaussian`: the Gaussian kernel energy of `μ - ν` as a
  Gaussian average of `‖φ_μ - φ_ν‖²`.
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

section Moment

variable {E : Type*} [NormedAddCommGroup E] {α : ℝ}

/-- For `0 ≤ α`, `‖x - y‖ ^ α ≤ 2 ^ α (‖x‖ ^ α + ‖y‖ ^ α)`. -/
private theorem norm_sub_rpow_le (hα : 0 ≤ α) (x y : E) :
    ‖x - y‖ ^ α ≤ 2 ^ α * (‖x‖ ^ α + ‖y‖ ^ α) := by
  have key : ∀ a b : ℝ, 0 ≤ b → b ≤ a → (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
    intro a b hb hba
    calc (a + b) ^ α ≤ (2 * a) ^ α := rpow_le_rpow (by linarith) (by linarith) hα
      _ = 2 ^ α * a ^ α := mul_rpow zero_le_two (hb.trans hba)
      _ ≤ 2 ^ α * (a ^ α + b ^ α) := by
        gcongr
        exact le_add_of_nonneg_right (rpow_nonneg hb α)
  refine (rpow_le_rpow (norm_nonneg _) (norm_sub_le x y) hα).trans ?_
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact key _ _ (norm_nonneg y) h
  · rw [add_comm ‖x‖, add_comm (‖x‖ ^ α)]
    exact key _ _ (norm_nonneg x) h

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}

/-- For `0 ≤ α` and finite measures `μ` and `ν` with moments of order `α`, the kernel
`‖x - y‖ ^ α` is integrable against `μ ⊗ ν`. -/
theorem integrable_norm_sub_rpow_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hα : 0 ≤ α)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α) (μ.prod ν) := by
  refine (((hμ.comp_fst ν).add (hν.comp_snd μ)).const_mul (2 ^ α)).mono'
    ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hα).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) α)]
  exact norm_sub_rpow_le hα z.1 z.2

end Moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {α : ℝ}

/-! ### Gaussian kernel energies -/

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c ≥ 0`, integrated against `μ ⊗ ν` is the average
of `φ_μ · conj φ_ν` at `√(2c) • ξ` against the standard Gaussian measure, since the kernel is the
characteristic function of the standard Gaussian at `√(2c) • (x - y)`. -/
theorem integral_exp_neg_mul_sq_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) :
    ((∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ ξ, charFun μ (√(2 * c) • ξ) * conj (charFun ν (√(2 * c) • ξ)) ∂stdGaussian E := by
  set r := √(2 * c)
  let e : (E × E) → E → ℂ := fun z ξ ↦
    cexp (inner ℝ z.1 (r • ξ) * I) * cexp (inner ℝ z.2 (-(r • ξ)) * I)
  have hpt (z : E × E) :
      (Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) : ℂ) = ∫ ξ, e z ξ ∂stdGaussian E := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← charFun_stdGaussian_sqrt_smul hc (z.1 - z.2),
      charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [e, ← Complex.exp_add]
    congr 1
    rw [inner_smul_right, inner_sub_right, inner_neg_right, inner_smul_right, inner_smul_right,
      real_inner_comm ξ z.1, real_inner_comm ξ z.2]
    push_cast
    ring
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod (stdGaussian E)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p ↦ ?_)
    simp [e, Function.uncurry, Complex.norm_exp]
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [e]
  rw [integral_prod_mul (fun x : E ↦ cexp (inner ℝ x (r • ξ) * I))
    (fun y : E ↦ cexp (inner ℝ y (-(r • ξ)) * I)), ← charFun_apply, ← charFun_apply, charFun_neg]

/-- **Gaussian kernel energy of a difference of measures.** For finite measures `μ` and `ν` on
`E` and `c ≥ 0`, the double integral of `exp (-c ‖x - y‖²)` against `(μ - ν) ⊗ (μ - ν)` is the
average of `‖φ_μ(√(2c) • ξ) - φ_ν(√(2c) • ξ)‖²` against the standard Gaussian measure. In
particular it is nonnegative. -/
theorem integral_norm_charFun_sub_sq_stdGaussian [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) :
    ∫ ξ, ‖charFun μ (√(2 * c) • ξ) - charFun ν (√(2 * c) • ξ)‖ ^ 2 ∂stdGaussian E =
      (∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := by
  set r := √(2 * c)
  have hswap : ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod μ =
      ∫ z, Real.exp (-(c * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν :=
    integral_prod_swap_comp_sub (f := fun t ↦ Real.exp (-(c * ‖t‖ ^ 2)))
      (fun t ↦ by simp only [norm_neg]) μ ν
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hpt (ξ : E) : ((‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2 : ℝ) : ℂ) =
      charFun μ (r • ξ) * conj (charFun μ (r • ξ)) + charFun ν (r • ξ) * conj (charFun ν (r • ξ)) -
        (charFun μ (r • ξ) * conj (charFun ν (r • ξ)) +
          charFun ν (r • ξ) * conj (charFun μ (r • ξ))) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  simp_rw [hpt]
  have h (α β : Measure E) : Integrable (fun ξ ↦ charFun α (r • ξ) * conj (charFun β (r • ξ)))
      (stdGaussian E) := by
    have := TauCeti.integrable_charFun_mul_conj_charFun α β ((stdGaussian E).map (r • ·))
    exact (integrable_map_measure this.aestronglyMeasurable
      (measurable_const_smul r).aemeasurable).1 this
  rw [integral_sub, integral_add (h μ μ) (h ν ν), integral_add (h μ ν) (h ν μ),
    ← integral_exp_neg_mul_sq_norm_sub_prod hc, ← integral_exp_neg_mul_sq_norm_sub_prod hc,
    ← integral_exp_neg_mul_sq_norm_sub_prod hc, ← integral_exp_neg_mul_sq_norm_sub_prod hc, hswap]
  · push_cast
    ring
  · exact (h μ μ).add (h ν ν)
  · exact (h μ ν).add (h ν μ)

/-! ### Gaussian superposition of the power kernel -/

/-- The Gaussian kernel `exp (-c ‖x - y‖²)`, `c ≥ 0`, is bounded by `1`, hence integrable against
a finite measure. -/
private theorem integrable_exp_neg_mul_sq_norm_sub (ρ : Measure (E × E)) [IsFiniteMeasure ρ]
    {c : ℝ} (hc : 0 ≤ c) : Integrable (fun z : E × E ↦ Real.exp (-(c * ‖z.1 - z.2‖ ^ 2))) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The subordination formula
`∫₀^∞ u ^ (-(α + 1)) (1 - exp (-u² t²)) du = t ^ α Γ(1 - α/2) / α` for `t ≥ 0` and
`0 < α < 2`, with integrability. -/
private theorem integrableOn_and_integral_rpow_mul_one_sub_exp (hα0 : 0 < α) (hα2 : α < 2)
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(α + 1)) * (1 - Real.exp (-(u ^ 2 * t ^ 2)))) (Ioi 0) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) * (1 - Real.exp (-(u ^ 2 * t ^ 2))) =
        t ^ α * (Real.Gamma (1 - α / 2) / α) := by
  have hsq (u : ℝ) : u ^ 2 * t ^ 2 = (t * u) ^ (2 : ℝ) := by
    rw [rpow_two, mul_pow, mul_comm]
  simp_rw [hsq]
  rcases ht.eq_or_lt with rfl | ht
  · simp [zero_rpow hα0.ne']
  have hC : 0 < Real.Gamma (1 - α / 2) / α := div_pos (Real.Gamma_pos_of_pos (by linarith)) hα0
  have h := integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow ht hα0 hα2
  exact ⟨Integrable.of_integral_ne_zero (h ▸ (mul_pos (rpow_pos_of_pos ht α) hC).ne'), h⟩

/-- The Gaussian superposition of the power energy of a finite measure `ρ` on `E × E`, with its
integrability. -/
private theorem integrableOn_and_integral_rpow_mul_sub_integral_exp (hα0 : 0 < α) (hα2 : α < 2)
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
  have hsec (z : E × E) := integrableOn_and_integral_rpow_mul_one_sub_exp hα0 hα2
    (norm_nonneg (z.1 - z.2))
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

/-- The Gaussian kernel energy of `μ - ν` at width `u²`, as a function of `u`. -/
private abbrev gaussianEnergy (μ ν : Measure E) (u : ℝ) : ℝ :=
  ∫ ξ, ‖charFun μ (√(2 * u ^ 2) • ξ) - charFun ν (√(2 * u ^ 2) • ξ)‖ ^ 2 ∂stdGaussian E

/-- The Gaussian superposition of the power energy defect: the weighted Gaussian kernel energies
of `μ - ν` are nonnegative and integrable on `(0, ∞)` and integrate to `C_α` times the defect. -/
private theorem integrableOn_and_integral_rpow_mul_gaussianEnergy [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    IntegrableOn (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u) (Ioi 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ (-(α + 1)) * gaussianEnergy μ ν u) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) * gaussianEnergy μ ν u =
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
  have hcongr : EqOn (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u)
      ((fun u ↦ 2 * (u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν))) -
        (fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ)) -
        fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν)) (Ioi 0) := by
    intro u _
    simp only [gaussianEnergy, Pi.sub_apply]
    rw [integral_norm_charFun_sub_sq_stdGaussian (sq_nonneg u)]
    ring
  have hint := ((i₃.const_mul 2).sub i₁).sub i₂
  refine ⟨IntegrableOn.congr_fun hint hcongr.symm measurableSet_Ioi,
    fun u hu ↦ mul_nonneg (rpow_nonneg (le_of_lt hu) _) (integral_nonneg fun ξ ↦ sq_nonneg _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' ((i₃.const_mul 2).sub i₁) i₂,
    integral_sub' (i₃.const_mul 2) i₁, integral_const_mul, e₁, e₂, e₃]
  ring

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
  have hC : 0 < Real.Gamma (1 - α / 2) / α := div_pos (Real.Gamma_pos_of_pos (by linarith)) hα0
  rw [(integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν).2.2,
    inv_mul_cancel_left₀ hC.ne']

/-- **Conditional negative definiteness of `‖x - y‖ ^ α`.** For `0 < α < 2` and finite measures
`μ` and `ν` on `E` of equal mass with moments of order `α`,
`∫∫ ‖x - y‖ ^ α dμ dμ + ∫∫ ‖x - y‖ ^ α dν dν ≤ 2 ∫∫ ‖x - y‖ ^ α dμ dν`. -/
theorem integral_norm_sub_rpow_add_le [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν ≤
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν := by
  have hC : 0 < Real.Gamma (1 - α / 2) / α := div_pos (Real.Gamma_pos_of_pos (by linarith)) hα0
  obtain ⟨-, hnn, h⟩ := integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν
  have hnonneg := setIntegral_nonneg (μ := volume) measurableSet_Ioi hnn
  rw [h, mul_nonneg_iff_of_pos_left hC] at hnonneg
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
  obtain ⟨hDint, hDnn, h⟩ := integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν
  have hzero : ∫ u in Ioi 0, u ^ (-(α + 1)) * gaussianEnergy μ ν u = 0 := by
    rw [h, ← heq]
    ring
  -- The weighted Gaussian energies vanish almost everywhere on `(0, ∞)`, so at some `u > 0`.
  have hae : (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hDnn)) hDint).1 hzero
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
  obtain ⟨u, hu0, hu⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hu : (0 : ℝ) < u := hu
  have hDu : gaussianEnergy μ ν u = 0 := by
    simpa [(rpow_pos_of_pos hu _).ne'] using hu0
  -- At that `u`, the characteristic functions agree at `r • ξ` for almost every, hence (by
  -- continuity and the full support of the standard Gaussian) every, `ξ`.
  set r := √(2 * u ^ 2)
  have hr : r ≠ 0 := by positivity
  have hcont : Continuous fun ξ : E ↦ charFun μ (r • ξ) - charFun ν (r • ξ) :=
    (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r)).sub
      (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r))
  have hint : Integrable (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) (stdGaussian E) := by
    have := TauCeti.integrable_norm_charFun_sub_sq μ ν ((stdGaussian E).map (r • ·))
    exact (integrable_map_measure this.aestronglyMeasurable
      (measurable_const_smul r).aemeasurable).1 this
  have hae' : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg _) hint).1 hDu
  have hall : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq (stdGaussian E) (hcont.norm.pow 2) continuous_const).1 hae'
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun hall (r⁻¹ • t)
  simpa [smul_inv_smul₀ hr, sub_eq_zero] using ht

end TauCeti
