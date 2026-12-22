/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# The characteristic functional of the finite Poisson law

For an intensity `μ` that is finite and diffuse on a window `W`, and a complex function `h`
integrable on `W`, the product `∏_{u ∈ x} h(u)` over the points of a Poisson configuration is
integrable and

`∫ ∏_{u ∈ x} h(u) d(poissonConfigLaw μ W)(x) = exp (∫_W (h - 1) dμ)`.

With `h = exp (i ⟨t, g⟩)` this is the characteristic function of the sum `∑_{u ∈ x} g(u)`; with
`h ≥ 0` it is the probability generating functional of the Poisson law. The proof expands the
Poisson law into its tuple pieces: a tuple drawn from `(μ|W)ⁿ` has distinct entries almost
surely, so the product over its configuration is the product over the tuple, whose integral is
`(∫_W h dμ)ⁿ`, and the exponential series sums the pieces.

## Main results

* `TauCeti.prod_ae_eq_poissonConfigLaw`, `TauCeti.sum_ae_eq_poissonConfigLaw`: functions that
  agree `μ|W`-almost everywhere have almost surely equal products and sums over Poisson
  configurations.
* `TauCeti.integrable_prod_poissonConfigLaw`: the product of an integrable function over the
  points of a configuration is integrable.
* `TauCeti.integral_prod_poissonConfigLaw`: the characteristic functional formula.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {W : Set S}

/-- Functions that agree at `μ|W`-almost every point have almost surely equal products over the
points of a configuration of the Poisson law. -/
@[to_additive /-- Functions that agree at `μ|W`-almost every point have almost surely equal sums
over the points of a configuration of the Poisson law. -/]
theorem prod_ae_eq_poissonConfigLaw {M : Type*} [CommMonoid M] {h h' : S → M}
    (hh : h =ᵐ[μ.restrict W] h') :
    (fun x : Finset S ↦ ∏ u ∈ x, h u) =ᵐ[poissonConfigLaw μ W] fun x ↦ ∏ u ∈ x, h' u :=
  (ae_forall_mem_poissonConfigLaw μ W hh).mono fun _ hx ↦ prod_congr rfl hx

variable [MeasurableEq S] [NullSingletonClass (μ.restrict W)]

/-- On a window where the intensity is diffuse, the product of a function integrable on the window
over the points of a configuration is integrable for the Poisson law. On a window of infinite
mass the Poisson law is zero. -/
theorem integrable_prod_poissonConfigLaw {h : S → ℂ} (hi : IntegrableOn h W μ) :
    Integrable (fun x : Finset S ↦ ∏ u ∈ x, h u) (poissonConfigLaw μ W) := by
  by_cases hW : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  obtain ⟨h', hm, hae⟩ : ∃ h' : S → ℂ, Measurable h' ∧ h =ᵐ[μ.restrict W] h' :=
    ⟨_, hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hi.aestronglyMeasurable.ae_eq_mk⟩
  refine Integrable.congr ⟨(measurable_prod_config hm).aestronglyMeasurable, ?_⟩
    (prod_ae_eq_poissonConfigLaw hae).symm
  -- The product of the norms has finite integral by the normalisation of the Poisson density.
  have hρW : ∫⁻ u in W, (‖h' u‖₊ : ℝ≥0∞) ∂μ ≠ ∞ := ((hi.congr_fun_ae hae).hasFiniteIntegral).ne
  have h1 := lintegral_poissonConfigDensity_eq_one μ hW hm.nnNorm.aemeasurable hρW
  simp only [poissonConfigDensity_def] at h1
  rw [lintegral_const_mul' _ _ (by finiteness)] at h1
  have hc : ENNReal.ofReal (Real.exp (μ W).toReal) *
      ENNReal.expNeg (∫⁻ u in W, (‖h' u‖₊ : ℝ≥0∞) ∂μ) ≠ 0 :=
    mul_ne_zero (by simpa using Real.exp_pos _) (by simpa using hρW)
  have hprod (x : Finset S) : ‖∏ u ∈ x, h' u‖ₑ = ∏ u ∈ x, (‖h' u‖₊ : ℝ≥0∞) := by
    simp [eNorm_eq_nnNorm, nnNorm_prod]
  simp only [HasFiniteIntegral, hprod]
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.mul_top hc] at h1
  exact ENNReal.top_ne_one h1

/-- The characteristic functional formula for a measurable function. -/
private theorem integral_prod_poissonConfigLaw_of_measurable (hW : μ W ≠ ∞) {h : S → ℂ}
    (hm : Measurable h) (hi : IntegrableOn h W μ) :
    ∫ x, ∏ u ∈ x, h u ∂poissonConfigLaw μ W = Complex.exp (∫ u in W, (h u - 1) ∂μ) := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hint := integrable_prod_poissonConfigLaw hi
  rw [poissonConfigLaw_def] at hint ⊢
  rw [integral_sum_measure hint]
  -- Each tuple piece contributes `(∫_W h dμ)ⁿ`, since the tuple entries are distinct a.s.
  have hpiece (n : ℕ) : ∫ x, ∏ u ∈ x, h u ∂(Measure.pi fun _ : Fin n ↦ μ.restrict W).map
      toConfig = (∫ u in W, h u ∂μ) ^ n := by
    rw [integral_map (measurable_toConfig n).aemeasurable
      (measurable_prod_config hm).aestronglyMeasurable]
    calc _ = ∫ x : Fin n → S, ∏ i, h (x i) ∂Measure.pi fun _ ↦ μ.restrict W := by
          refine integral_congr_ae ((Probability.ae_injective_pi _).mono fun x hx ↦ ?_)
          classical
          dsimp only
          rw [toConfig_def, prod_image fun i _ j _ hij ↦ hx hij]
      _ = _ := by simp [integral_fintype_prod_eq_prod fun _ ↦ h]
  simp_rw [integral_smul_measure, hpiece]
  -- The exponential series.
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = μ W := ⟨(μ W).toNNReal, ENNReal.coe_toNNReal hW⟩
  have hcoef (n : ℕ) : ((ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial).toReal =
      Real.exp (-r) / n.factorial := by
    rw [ENNReal.toReal_div, ← hr, ENNReal.expNeg_coe]
    simp [(Real.exp_pos _).le]
  have hsub : ∫ u in W, (h u - 1) ∂μ = -r + ∫ u in W, h u ∂μ := by
    rw [integral_sub hi (integrableOn_const hW), sub_eq_neg_add]
    simp [Measure.real, ← hr]
  have hexp : Complex.exp (∫ u in W, h u ∂μ) =
      ∑' n : ℕ, (∫ u in W, h u ∂μ) ^ n / n.factorial := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hsub, Complex.exp_add, hexp, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hcoef, Complex.real_smul]
  push_cast
  ring

/-- **The characteristic functional of the Poisson law.** On a window `W` of finite intensity on
which `μ` has no atoms, for `h` integrable on `W`,
`∫ ∏_{u ∈ x} h(u) d(poissonConfigLaw μ W)(x) = exp (∫_W (h - 1) dμ)`. -/
theorem integral_prod_poissonConfigLaw (hW : μ W ≠ ∞) {h : S → ℂ} (hi : IntegrableOn h W μ) :
    ∫ x, ∏ u ∈ x, h u ∂poissonConfigLaw μ W = Complex.exp (∫ u in W, (h u - 1) ∂μ) := by
  obtain ⟨h', hm, hae⟩ : ∃ h' : S → ℂ, Measurable h' ∧ h =ᵐ[μ.restrict W] h' :=
    ⟨_, hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hi.aestronglyMeasurable.ae_eq_mk⟩
  rw [integral_congr_ae (prod_ae_eq_poissonConfigLaw hae),
    integral_prod_poissonConfigLaw_of_measurable hW hm (hi.congr_fun_ae hae)]
  congr 1
  exact integral_congr_ae (hae.mono fun _ hu ↦ by simp only [hu])

end TauCeti
