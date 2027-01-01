/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Integrals.Frullani.Exp
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Group.Convolution.NullSingletonClass
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# The logarithmic kernel is conditionally strictly positive definite

For finite measures `μ` and `ν` on `ℝ` with no atoms whose pair logarithms `log |x - y|` are
integrable against `μ ⊗ μ` and `ν ⊗ ν`, the pair logarithm is also integrable against `μ ⊗ ν`.
If moreover `μ` and `ν` have the same total mass, the logarithmic energies satisfy
`∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν ≤ 2 ∫∫ log |x - y| dμ dν`,
with equality only when `μ = ν`. Equivalently, `-log |x - y|` is strictly positive definite on
the atomless signed measures `μ - ν` of total mass zero, with `μ` and `ν` finite, whose parts
have integrable pair logarithms. Hence `μ ↦ ∫∫ log |x - y| dμ dμ` is strictly concave on the
convex set of atomless finite measures of a fixed mass with integrable pair logarithm. This is
the strict convexity behind the uniqueness of the minimizer of a weighted logarithmic energy.

The proof writes the kernel as a superposition of Gaussian kernels. By Frullani's integral
`Real.integral_Ioi_inv_mul_exp_neg_mul_sub`,
`∫₀^∞ s⁻¹ (exp (-a s) - exp (-b s)) ds = log (b / a)` for `a, b > 0`, so
`-2 log |x - y| = ∫₀^∞ s⁻¹ (exp (-s (x - y)²) - exp (-s)) ds` off the diagonal. The Gaussian kernel
`exp (-s (x - y)²)` is the characteristic function of `gaussianReal 0 (2 s)` at `x - y`, so its
double integral against `μ - ν` is `∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s)` for the characteristic
functions `φ_μ` and `φ_ν`. The mass terms `exp (-s)` cancel because the masses agree, and
Fubini's theorem applies to each of the three logarithmic energies separately. The resulting
identity expresses the energy defect as `1/2 ∫₀^∞ s⁻¹ ∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s) ds`.
It vanishes only if the characteristic functions agree, which forces `μ = ν`.

The mixed-integrability and energy-defect arguments are developed for pair logarithms
`log ‖x - y‖` on any finite-dimensional real inner product space. The real-line results are
obtained by specializing with `Real.norm_eq_abs` and `sq_abs`.

The mixed integrability needs no hypothesis of its own. The positive part of `log |x - y|` is at
most `log (1 + |x|) + log (1 + |y|)`, and a Fubini section of the integrable `μ ⊗ μ` pair
logarithm gives the logarithmic moment of `μ`. The negative part is at most
`log (1 + (x - y)⁻²) / 2`. Frullani's integral with exponents `(x - y)²` and `(x - y)² + 1` gives
`log (1 + (x - y)⁻²) = ∫₀^∞ s⁻¹ (1 - exp (-s)) exp (-s (x - y)²) ds`, and superposing the Gaussian
kernel inequality `2 G_s(μ, ν) ≤ G_s(μ, μ) + G_s(ν, ν)` with Tonelli's theorem bounds the `μ ⊗ ν`
integral of this term by its `μ ⊗ μ` and `ν ⊗ ν` integrals.

## Main results

* `MeasureTheory.integrable_log_norm_sub_prod`: mixed integrability of the pair logarithm on a
  finite-dimensional real inner product space.
* `MeasureTheory.two_mul_integral_log_norm_sub_sub_sub`: the finite-dimensional energy defect as
  a superposition of standard-Gaussian characteristic-function defects.
* `MeasureTheory.integral_log_norm_sub_add_le`: conditional positive definiteness for pair
  logarithms of norms.
* `MeasureTheory.integral_norm_charFun_sub_sq_gaussianReal`: the Gaussian kernel energy of
  `μ - ν` as a Gaussian average of `‖φ_μ - φ_ν‖²`.
* `MeasureTheory.integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub`: the Gaussian superposition
  formula for the logarithmic energy of a finite measure on `ℝ × ℝ`.
* `MeasureTheory.integrable_log_abs_sub_prod`: integrability of the pair logarithm against
  `μ ⊗ ν` from its integrability against `μ ⊗ μ` and `ν ⊗ ν`.
* `MeasureTheory.two_mul_integral_log_abs_sub_sub_sub`: the energy defect as a superposition of
  Gaussian kernel energies.
* `MeasureTheory.integral_log_abs_sub_add_le` and
  `MeasureTheory.integral_log_abs_sub_add_eq_iff`: conditional strict positive definiteness.
* `MeasureTheory.strictConcaveOn_integral_log_abs_sub_prod`: strict concavity of
  `μ ↦ ∫∫ log |x - y| dμ dμ` at fixed mass.
* `MeasureTheory.integral_log_abs_sub_prod_le_conv`: convolution with a probability measure only
  raises `∫∫ log |x - y|`, since `‖φ_ρ‖ ≤ 1` lowers each Gaussian kernel energy.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  proof of Lemma 2.6.2, which uses the same Gaussian representation of the logarithm.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal NNReal

namespace MeasureTheory

section RealLine

variable {μ ν : Measure ℝ}

/-- The pushforward of the standard Gaussian measure on `ℝ` under `t ↦ √(2s) t` is
`gaussianReal 0 (2 s)`: the case `c = √(2s)` of
`TauCeti.Probability.map_const_mul_stdGaussian_real`. -/
private theorem map_sqrt_smul_stdGaussian (s : ℝ≥0) :
    (stdGaussian ℝ).map (fun t : ℝ ↦ √(2 * (s : ℝ)) • t) = gaussianReal 0 (2 * s) := by
  simp_rw [smul_eq_mul, TauCeti.Probability.map_const_mul_stdGaussian_real]
  congr 1
  ext
  push_cast
  exact Real.sq_sqrt (by positivity)

/-- The Gaussian kernel `exp (-s (x - y)²)` integrated against `μ ⊗ ν` is the Gaussian average
of `φ_μ · conj φ_ν`, since the kernel is the characteristic function of `gaussianReal 0 (2 s)` at
`x - y`. This is `TauCeti.integral_exp_neg_mul_sq_norm_sub_prod` on `ℝ`. -/
theorem integral_exp_neg_mul_sq_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ≥0) :
    ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ t, charFun μ t * conj (charFun ν t) ∂gaussianReal 0 (2 * s) := by
  rw [← map_sqrt_smul_stdGaussian, integral_map (by fun_prop)
    (TauCeti.integrable_charFun_mul_conj_charFun μ ν _).aestronglyMeasurable]
  refine Eq.trans ?_ (TauCeti.integral_exp_neg_mul_sq_norm_sub_prod (E := ℝ) s.coe_nonneg)
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Gaussian kernel energy of a difference of measures.** For finite measures `μ` and `ν` on
`ℝ`, the double integral of `exp (-s (x - y)²)` against `(μ - ν) ⊗ (μ - ν)` is the average of
`‖φ_μ - φ_ν‖²` against `gaussianReal 0 (2 s)`. In particular it is nonnegative. This is
`TauCeti.integral_norm_charFun_sub_sq_stdGaussian` on `ℝ`. -/
theorem integral_norm_charFun_sub_sq_gaussianReal [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s) =
      (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν := by
  rw [← map_sqrt_smul_stdGaussian, integral_map (by fun_prop)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν _).aestronglyMeasurable]
  refine (TauCeti.integral_norm_charFun_sub_sq_stdGaussian (E := ℝ) s.coe_nonneg).trans ?_
  simp only [Real.norm_eq_abs, sq_abs]

end RealLine

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian superposition of the logarithmic energy, with its integrability. -/
private theorem integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub
    {α : Measure (E × E)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) α) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
        -2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂α := by
  let F : (E × E) → ℝ → ℝ := fun z s ↦
    s⁻¹ * (Real.exp (-(‖z.1 - z.2‖ ^ 2 * s)) - Real.exp (-(1 * s)))
  have hsec (z : E × E) (hz : z.1 ≠ z.2) : 0 < ‖z.1 - z.2‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  have hlog_eq (z : E × E) :
      Real.log (1 / ‖z.1 - z.2‖ ^ 2) = -2 * Real.log ‖z.1 - z.2‖ := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hF : Integrable (Function.uncurry F) (α.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
    · filter_upwards [hdiag] with z hz
      exact Real.integrableOn_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos
    · refine ((hlog.norm.const_mul 2)).congr ?_
      filter_upwards [hdiag] with z hz
      simp only [Function.uncurry, F, Real.norm_eq_abs]
      rw [Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos, hlog_eq z,
        abs_mul, abs_neg, abs_two]
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ z, F z s ∂α = s⁻¹ *
      ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s)) := by
    intro s hs
    have hs : 0 < s := hs
    have hexp : Integrable (fun z : E × E ↦ Real.exp (-(‖z.1 - z.2‖ ^ 2 * s))) α := by
      simpa only [mul_comm] using TauCeti.integrable_exp_neg_mul_sq_norm_sub α hs.le
    simp only [F]
    rw [integral_const_mul, integral_sub hexp (integrable_const _), integral_const, smul_eq_mul,
      one_mul]
    simp_rw [mul_comm _ s]
  constructor
  · have hR : IntegrableOn (fun s ↦ ∫ z, F z s ∂α) (Ioi 0) := hF.integral_prod_right
    exact hR.congr_fun hinner measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_integral_swap hF,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdiag] with z hz
    simp only [F]
    rw [Real.integral_Ioi_inv_mul_exp_neg_mul_sub (hsec z hz) one_pos, hlog_eq z]

end FiniteDimensional

section RealLine

/-- Let `α` be a finite measure on `ℝ × ℝ` under which collisions are null and the pair
logarithm is integrable. Then `s ↦ s⁻¹ (∫ exp (-s (x - y)²) dα - α(ℝ × ℝ) exp (-s))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_inv_mul_integral_exp_neg_mul_sq_sub {α : Measure (ℝ × ℝ)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) :=
  by simpa only [Real.norm_eq_abs, sq_abs] using
    (integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub hdiag
      (by simpa only [Real.norm_eq_abs, sq_abs] using hlog)).1

/-- **Gaussian superposition of the logarithmic energy.** Let `α` be a finite measure on
`ℝ × ℝ` under which collisions are null and the pair logarithm is integrable. Then
`∫₀^∞ s⁻¹ (∫ exp (-s (x - y)²) dα - α(ℝ × ℝ) exp (-s)) ds = -2 ∫ log |x - y| dα`. -/
theorem integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub {α : Measure (ℝ × ℝ)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α) :
    ∫ s in Ioi 0, s⁻¹ *
        ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
      -2 * ∫ z, Real.log |z.1 - z.2| ∂α :=
  by simpa only [Real.norm_eq_abs, sq_abs] using
    (integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub hdiag
      (by simpa only [Real.norm_eq_abs, sq_abs] using hlog)).2

end RealLine

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The singular term `log (1 + t⁻²)` is nonnegative. -/
private theorem log_one_add_inv_sq_nonneg (t : ℝ) : 0 ≤ Real.log (1 + (t ^ 2)⁻¹) :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pair logarithm is controlled by logarithmic moments of the two points and by the
singular term `log (1 + ‖x - y‖⁻²) / 2`, all three of which are nonnegative. -/
private theorem abs_log_norm_sub_le (x y : E) :
    |Real.log ‖x - y‖| ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) +
      Real.log (1 + (‖x - y‖ ^ 2)⁻¹) / 2 := by
  have hA : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
  have hB : 0 ≤ Real.log (1 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  have hC := log_one_add_inv_sq_nonneg ‖x - y‖
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, norm_zero, Real.log_zero, abs_zero, zero_pow, inv_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    positivity
  have ht : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos ht
  rw [abs_le]
  constructor
  · have he : -Real.log ‖x - y‖ = Real.log ((‖x - y‖ ^ 2)⁻¹) / 2 := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    have hle : Real.log ((‖x - y‖ ^ 2)⁻¹) ≤ Real.log (1 + (‖x - y‖ ^ 2)⁻¹) :=
      Real.log_le_log (inv_pos.mpr hu) (by linarith)
    linarith
  · have hle : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
      have h := TauCeti.one_add_norm_add_le x (-y)
      simp only [norm_neg, ← sub_eq_add_neg] at h
      linarith
    have hlog := Real.log_le_log ht hle
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    linarith

/-- **Logarithmic moments from the logarithmic energy.** A finite measure whose pair logarithm
is integrable against its square integrates `log (1 + ‖x‖)`. -/
theorem integrable_log_one_add_norm_of_integrable_log_norm_sub_prod (μ : Measure E)
    [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ)) :
    Integrable (fun x ↦ Real.log (1 + ‖x‖)) μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact integrable_zero_measure
  have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨x₀, hx₀⟩ := hμ.prod_right_ae.exists
  refine ((integrable_const (Real.log (1 + ‖x₀‖) + Real.log 2)).add hx₀.norm).mono'
    (Real.measurable_log.comp
      (measurable_const.add continuous_norm.measurable)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have h₀ : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hw := TauCeti.one_add_norm_add_le x₀ (y - x₀)
  rw [add_sub_cancel, norm_sub_rev] at hw
  have hlog := Real.log_le_log (by linarith) hw
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have h₂ := Real.log_one_add_le_abs_log_add_log_two ‖x₀ - y‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₀)]
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

/-- The singular term `log (1 + ‖x - y‖⁻²)` is integrable against a finite measure on `E × E`
under which the pair logarithm is integrable, since it is at most `log 2 + 2 |log ‖x - y‖|`. -/
private theorem integrable_log_one_add_inv_sq_norm_sub {α : Measure (E × E)} [IsFiniteMeasure α]
    (hlog : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) α) :
    Integrable (fun z : E × E ↦ Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) α := by
  refine ((integrable_const (Real.log 2)).add (hlog.norm.const_mul 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z ↦ ?_)
  have h₀ := log_one_add_inv_sq_nonneg ‖z.1 - z.2‖
  have h := Real.log_one_add_le_abs_log_add_log_two ((‖z.1 - z.2‖ ^ 2)⁻¹)
  rw [Real.log_inv, abs_neg, Real.log_pow, abs_mul] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  push_cast at h
  rw [abs_two] at h
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

/-- Gaussian superposition of the singular logarithm on a finite-dimensional inner product
space. -/
private theorem lintegral_ofReal_log_one_add_inv_sq_norm_sub {α : Measure (E × E)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂α =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α := by
  have hpt (z : E × E) (hz : z.1 ≠ z.2) :
      ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) =
        ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
          ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) := by
    set u := ‖z.1 - z.2‖ ^ 2
    have hu : 0 < u := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
    have hcongr : EqOn (fun s ↦ ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
          ENNReal.ofReal (Real.exp (-(s * u))))
        (fun s ↦ ENNReal.ofReal (s⁻¹ * (Real.exp (-(u * s)) - Real.exp (-((u + 1) * s)))))
        (Ioi 0) := by
      intro s hs
      have hs : 0 < s := hs
      have h₁ : 0 ≤ s⁻¹ * (1 - Real.exp (-s)) :=
        mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
      dsimp only
      rw [← ENNReal.ofReal_mul h₁, show -((u + 1) * s) = -(s * u) + -s by ring, Real.exp_add,
        show -(u * s) = -(s * u) by ring]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (Real.integrableOn_inv_mul_exp_neg_mul_sub hu
        (by linarith)), Real.integral_Ioi_inv_mul_exp_neg_mul_sub hu (by linarith),
      add_div, div_self hu.ne', one_div]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      have hs : 0 < s := hs
      exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  rw [lintegral_congr_ae (hdiag.mono fun z hz ↦ hpt z hz), lintegral_lintegral_swap
    (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr fun s ↦ ?_
  exact lintegral_const_mul _ (by fun_prop)

/-- The positive definiteness of the Gaussian kernels, superposed, bounds the mixed singular
logarithm by the two self-interactions. -/
private theorem two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    2 * ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod ν ≤
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod μ +
        ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂ν.prod ν := by
  have hexp (α : Measure (E × E)) [IsFiniteMeasure α] (s : ℝ) (hs : 0 ≤ s) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α =
        ENNReal.ofReal (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) :=
    (ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_exp_neg_mul_sq_norm_sub α hs)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  rw [← lintegral_add_measure,
    lintegral_ofReal_log_one_add_inv_sq_norm_sub (Measure.ae_fst_ne_snd_prod μ ν),
    lintegral_ofReal_log_one_add_inv_sq_norm_sub
      (ae_add_measure_iff.2 ⟨Measure.ae_fst_ne_snd_prod μ μ, Measure.ae_fst_ne_snd_prod ν ν⟩),
    ← lintegral_const_mul' 2 _ (by simp)]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun s hs ↦ ?_))
  have hs : 0 < s := hs
  rw [mul_left_comm]
  gcongr
  have hG := TauCeti.integral_norm_charFun_sub_sq_stdGaussian (μ := μ) (ν := ν) hs.le
  have hD : 0 ≤ ∫ ξ, ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2
      ∂stdGaussian E := integral_nonneg fun ξ ↦ sq_nonneg _
  rw [lintegral_add_measure, hexp _ s hs.le, hexp _ s hs.le, hexp _ s hs.le,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Mixed logarithmic integrability.** Let `μ` and `ν` be finite measures with null
singletons whose pair logarithms are integrable against `μ ⊗ μ` and `ν ⊗ ν`. Then the pair
logarithm is integrable against `μ ⊗ ν`. -/
theorem integrable_log_norm_sub_prod (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  set L : E × E → ℝ := fun z ↦ Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹) with hL
  have hL0 (z : E × E) : 0 ≤ L z := log_one_add_inv_sq_nonneg ‖z.1 - z.2‖
  have hself (ρ : Measure E) [IsFiniteMeasure ρ]
      (hρ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ρ.prod ρ)) :
      ∫⁻ z, ENNReal.ofReal (L z) ∂ρ.prod ρ < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)).1
      (integrable_log_one_add_inv_sq_norm_sub hρ).2
  have hcross : ∫⁻ z, ENNReal.ofReal (L z) ∂μ.prod ν < ∞ := by
    have h2 := two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le μ ν
    rw [two_mul] at h2
    exact (le_add_right le_rfl).trans_lt
      (h2.trans_lt (ENNReal.add_lt_top.2 ⟨hself μ hμ, hself ν hν⟩))
  have hLint : Integrable L (μ.prod ν) :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)).2 hcross⟩
  refine (((integrable_log_one_add_norm_of_integrable_log_norm_sub_prod μ hμ).comp_fst ν).add
    (((integrable_log_one_add_norm_of_integrable_log_norm_sub_prod ν hν).comp_snd μ).add
      (hLint.div_const 2))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have := abs_log_norm_sub_le z.1 z.2
  simp only [Pi.add_apply, hL]
  linarith

end FiniteDimensional

section RealLine

variable {μ ν : Measure ℝ}

/-- **Logarithmic moments from the logarithmic energy.** A finite measure `μ` on `ℝ` whose pair
logarithm `log |x - y|` is integrable against `μ ⊗ μ` integrates `log (1 + |x|)`. -/
theorem integrable_log_one_add_abs_of_integrable_log_abs_sub_prod [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)) :
    Integrable (fun x ↦ Real.log (1 + |x|)) μ := by
  simpa only [Real.norm_eq_abs] using
    integrable_log_one_add_norm_of_integrable_log_norm_sub_prod μ
      (by simpa only [Real.norm_eq_abs] using hμ)

/-- **Gaussian superposition of the singular logarithm.** Let `α` be an s-finite measure on
`ℝ × ℝ` under which collisions are null. Then
`∫ log (1 + (x - y)⁻²) dα = ∫₀^∞ s⁻¹ (1 - exp (-s)) ∫ exp (-s (x - y)²) dα ds`, as lower
integrals. -/
theorem lintegral_ofReal_log_one_add_inv_sq_sub {α : Measure (ℝ × ℝ)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + ((z.1 - z.2) ^ 2)⁻¹)) ∂α =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * (z.1 - z.2) ^ 2))) ∂α := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (lintegral_ofReal_log_one_add_inv_sq_norm_sub (E := ℝ) hdiag)

/-- **Mixed logarithmic integrability.** Let `μ` and `ν` be finite measures on `ℝ` with null
singletons whose pair logarithms `log |x - y|` are integrable against `μ ⊗ μ` and `ν ⊗ ν`. Then
the pair logarithm is integrable against `μ ⊗ ν`. -/
theorem integrable_log_abs_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν)) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν) := by
  simpa only [Real.norm_eq_abs] using integrable_log_norm_sub_prod μ ν
    (by simpa only [Real.norm_eq_abs] using hμ) (by simpa only [Real.norm_eq_abs] using hν)

end RealLine

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}

/-- The Gaussian superposition of the logarithmic energy defect: the weighted Gaussian kernel
energies of `μ - ν` are nonnegative and integrable on `(0, ∞)` and integrate to twice the
defect. -/
private theorem integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq_stdGaussian
    [IsFiniteMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    IntegrableOn (fun s ↦ s⁻¹ * ∫ ξ,
        ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E) (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 ≤ s⁻¹ * ∫ ξ,
        ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E) ∧
      ∫ s in Ioi 0, s⁻¹ * ∫ ξ,
          ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E =
        2 * (2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) -
          (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) - ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν) := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨i₁, e₁⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub
    (Measure.ae_fst_ne_snd_prod μ μ) hμ
  obtain ⟨i₂, e₂⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub
    (Measure.ae_fst_ne_snd_prod ν ν) hν
  obtain ⟨i₃, e₃⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_norm_sub
    (Measure.ae_fst_ne_snd_prod μ ν) (integrable_log_norm_sub_prod μ ν hμ hν)
  have hm : ν.real univ = μ.real univ := by simp [measureReal_def, hmass]
  have hpm (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (α.prod β).real univ = α.real univ * β.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hpm, hm] at e₂ e₃ i₂ i₃
  rw [hpm] at e₁ i₁
  have hcongr : EqOn (fun s ↦ s⁻¹ * ∫ ξ,
      ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E)
      ((fun s ↦ s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) -
          μ.real univ * μ.real univ * Real.exp (-s))) +
        (fun s ↦ s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s))) -
        fun s ↦ 2 * (s⁻¹ * ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s)))) (Ioi 0) := by
    intro s hs
    have hs : 0 < s := hs
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [TauCeti.integral_norm_charFun_sub_sq_stdGaussian hs.le]
    ring
  have hint := (i₁.add i₂).sub (i₃.const_mul 2)
  refine ⟨hint.congr_fun hcongr.symm measurableSet_Ioi,
    fun s hs ↦ mul_nonneg (inv_nonneg.2 (le_of_lt hs)) (integral_nonneg fun ξ ↦ sq_nonneg _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' (i₁.add i₂) (i₃.const_mul 2),
    integral_add' i₁ i₂, integral_const_mul, e₁, e₂, e₃]
  ring

/-- **The logarithmic energy defect as a superposition of Gaussian kernel energies.** For finite
measures of equal mass with null singletons and integrable self pair logarithms, the mixed pair
logarithm minus the two self pair logarithms is a Gaussian superposition of characteristic
function defects. -/
theorem two_mul_integral_log_norm_sub_sub_sub [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) - (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) -
        ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν =
      1 / 2 * ∫ s in Ioi 0, s⁻¹ * ∫ ξ,
        ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E := by
  rw [(integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq_stdGaussian
    hmass hμ hν).2.2]
  ring

/-- **Conditional positive definiteness of the logarithmic kernel on norms.** For finite measures
of equal mass with null singletons and integrable self pair logarithms, the sum of the self pair
logarithms is at most twice the mixed pair logarithm. -/
theorem integral_log_norm_sub_add_le [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν ≤
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := by
  have h := two_mul_integral_log_norm_sub_sub_sub hmass hμ hν
  have hnonneg : 0 ≤ ∫ s in Ioi 0, s⁻¹ * ∫ ξ,
      ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian E :=
    setIntegral_nonneg measurableSet_Ioi
      (integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq_stdGaussian
        hmass hμ hν).2.1
  linarith

end FiniteDimensional

section RealLine

variable {μ ν : Measure ℝ}

private theorem integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq
    [IsFiniteMeasure μ] [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν)) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal)) (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 ≤ s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal)) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) =
        2 * (2 * (∫ z, Real.log |z.1 - z.2| ∂μ.prod ν) - (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) -
          ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν) := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hμ' : Integrable (fun z : ℝ × ℝ ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ) := by
    simpa only [Real.norm_eq_abs] using hμ
  have hν' : Integrable (fun z : ℝ × ℝ ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν) := by
    simpa only [Real.norm_eq_abs] using hν
  have h := integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq_stdGaussian
    hmass hμ' hν'
  have hgauss (s : ℝ) (hs : 0 < s) :
      (∫ ξ, ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian ℝ) =
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) := by
    rw [← map_sqrt_smul_stdGaussian s.toNNReal, integral_map (by fun_prop)
      (TauCeti.integrable_norm_charFun_sub_sq μ ν _).aestronglyMeasurable]
    simp only [Real.coe_toNNReal s hs.le]
  refine ⟨h.1.congr_fun (fun s hs ↦ by dsimp only; rw [hgauss s hs]) measurableSet_Ioi,
    fun s hs ↦ by rw [← hgauss s hs]; exact h.2.1 s hs, ?_⟩
  calc
    _ = ∫ s in Ioi 0, s⁻¹ * ∫ ξ,
        ‖charFun μ (√(2 * s) • ξ) - charFun ν (√(2 * s) • ξ)‖ ^ 2 ∂stdGaussian ℝ :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hgauss s hs]
    _ = _ := by simpa only [Real.norm_eq_abs] using h.2.2

/-- **The logarithmic energy defect as a superposition of Gaussian kernel energies.** For finite
measures `μ` and `ν` on `ℝ` of equal mass, with null singletons and pair logarithms integrable
against `μ ⊗ μ` and `ν ⊗ ν`,
`2 ∫∫ log |x - y| dμ dν - ∫∫ log |x - y| dμ dμ - ∫∫ log |x - y| dν dν` equals
`1/2 ∫₀^∞ s⁻¹ ∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s) ds`. -/
theorem two_mul_integral_log_abs_sub_sub_sub [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν)) :
    2 * (∫ z, Real.log |z.1 - z.2| ∂μ.prod ν) - (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) -
        ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν =
      1 / 2 * ∫ s in Ioi 0, s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) := by
  rw [(integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν).2.2]
  ring

/-- **Conditional positive definiteness of the logarithmic kernel.** For finite measures `μ` and
`ν` on `ℝ` of equal mass, with null singletons and pair logarithms integrable against `μ ⊗ μ`
and `ν ⊗ ν`, `∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν ≤ 2 ∫∫ log |x - y| dμ dν`. -/
theorem integral_log_abs_sub_add_le [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν)) :
    (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) + ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν ≤
      2 * ∫ z, Real.log |z.1 - z.2| ∂μ.prod ν := by
  have h := two_mul_integral_log_abs_sub_sub_sub hmass hμ hν
  have hnonneg : 0 ≤ ∫ s in Ioi 0, s⁻¹ *
      ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) :=
    setIntegral_nonneg measurableSet_Ioi
      (integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν).2.1
  linarith

/-- **Conditional strict positive definiteness of the logarithmic kernel.** For finite measures
`μ` and `ν` on `ℝ` of equal mass, with null singletons and pair logarithms integrable against
`μ ⊗ μ` and `ν ⊗ ν`, `∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν = 2 ∫∫ log |x - y| dμ dν`
only when `μ = ν`. -/
theorem integral_log_abs_sub_add_eq_iff [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν)) :
    (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) + ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν =
      2 * ∫ z, Real.log |z.1 - z.2| ∂μ.prod ν ↔ μ = ν := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  set D : ℝ → ℝ := fun s ↦ ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal)
    with hD
  have h := two_mul_integral_log_abs_sub_sub_sub hmass hμ hν
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hzero : ∫ s in Ioi 0, s⁻¹ * D s = 0 := by simp only [hD]; linarith
  obtain ⟨hDint, hDnn, -⟩ :=
    integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν
  have hae : (fun s ↦ s⁻¹ * D s) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hDnn)) hDint).1 hzero
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
  obtain ⟨s, hs0, hs⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hs : (0 : ℝ) < s := hs
  have hDs : D s = 0 := by
    simpa [(inv_pos.2 hs).ne'] using hs0
  have hv : 2 * s.toNNReal ≠ 0 := by simp [hs]
  have hae' := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ sq_nonneg _)
    (TauCeti.integrable_norm_charFun_sub_sq μ ν _)).1 hDs
  have hvol : charFun μ =ᵐ[volume] charFun ν := by
    refine (gaussianReal_absolutelyContinuous' 0 hv).ae_le (hae'.mono fun t ht ↦ ?_)
    simpa [sub_eq_zero] using ht
  exact Measure.ext_of_charFun ((Continuous.ae_eq_iff_eq volume continuous_charFun
    continuous_charFun).1 hvol)

/-- **Strict concavity of the logarithmic self-energy.** Fix a mass `m`. The finite measures on
`ℝ` of total mass `m` with null singletons and pair logarithm integrable against their square
form a convex set, on which `μ ↦ ∫∫ log |x - y| dμ dμ` is strictly concave. Equivalently, the
logarithmic energy `-∫∫ log |x - y| dμ dμ` is strictly convex there; this is what makes the
minimizer of a weighted logarithmic energy unique. -/
theorem strictConcaveOn_integral_log_abs_sub_prod (m : ℝ≥0∞) :
    StrictConcaveOn ℝ≥0
      {μ : Measure ℝ | IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ univ = m ∧
        Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ)}
      fun μ ↦ ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ := by
  refine ⟨?_, ?_⟩
  · rintro μ ⟨hfin, hnull, hm, hμ⟩ ν ⟨hfin', hnull', hm', hν⟩ a b - - hab
    refine ⟨inferInstance, ⟨fun x ↦ ?_⟩, ?_, integrable_log_abs_sub_smul_add_smul_prod hμ hν
      (integrable_log_abs_sub_prod hμ hν) a b⟩
    · simp [measure_singleton]
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, hm, hm']
      rw [← add_smul, hab, one_smul]
  · rintro μ ⟨hfin, hnull, hm, hμ⟩ ν ⟨hfin', hnull', hm', hν⟩ hne a b ha hb hab
    have hmass : μ univ = ν univ := hm.trans hm'.symm
    have hlt := lt_of_le_of_ne (integral_log_abs_sub_add_le hmass hμ hν)
      fun h ↦ hne ((integral_log_abs_sub_add_eq_iff hmass hμ hν).1 h)
    have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
    have hpos : (0 : ℝ) < a * b := mul_pos (NNReal.coe_pos.2 ha) (NNReal.coe_pos.2 hb)
    simp only [integral_log_abs_sub_smul_add_smul_prod hμ hν (integrable_log_abs_sub_prod hμ hν),
      NNReal.smul_def, smul_eq_mul]
    set A := ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ
    set B := ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν
    set C := ∫ z, Real.log |z.1 - z.2| ∂μ.prod ν
    have key : (a : ℝ) ^ 2 * A + 2 * a * b * C + b ^ 2 * B - (a * A + b * B) =
        a * b * (2 * C - (A + B)) := by
      linear_combination (a * A + b * B) * hab'
    nlinarith [mul_pos hpos (sub_pos.2 hlt)]


/-- **Smoothing raises the pair logarithm.** Let `μ` be a finite measure on `ℝ` with null
singletons and `ρ` a probability measure, with pair logarithms integrable against `μ ⊗ μ` and
`(μ ∗ ρ) ⊗ (μ ∗ ρ)`. Then
`∫∫ log |x - y| dμ dμ ≤ ∫∫ log |x - y| d(μ ∗ ρ) d(μ ∗ ρ)`: convolution can only lower the
logarithmic self-energy. In the Gaussian superposition each Gaussian kernel energy
`∫ ‖φ_μ‖² d gaussianReal 0 (2 s)` drops when `φ_μ` is multiplied by `φ_ρ`, since `‖φ_ρ‖ ≤ 1`. -/
theorem integral_log_abs_sub_prod_le_conv [IsFiniteMeasure μ] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] [NullSingletonClass μ]
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hμρ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) ((μ ∗ ρ).prod (μ ∗ ρ))) :
    ∫ z, Real.log |z.1 - z.2| ∂μ.prod μ ≤ ∫ z, Real.log |z.1 - z.2| ∂(μ ∗ ρ).prod (μ ∗ ρ) := by
  have hG (α : Measure ℝ) [IsFiniteMeasure α] (s : ℝ≥0) :
      ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α.prod α =
        ∫ t, ‖charFun α t‖ ^ 2 ∂gaussianReal 0 (2 * s) := by
    simpa using (integral_norm_charFun_sub_sq_gaussianReal (μ := α) (ν := 0) s).symm
  have hle (s : ℝ≥0) : ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂(μ ∗ ρ).prod (μ ∗ ρ) ≤
      ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod μ := by
    rw [hG, hG]
    have hint (α : Measure ℝ) :
        Integrable (fun t ↦ ‖charFun α t‖ ^ 2) (gaussianReal 0 (2 * s)) := by
      simpa using TauCeti.integrable_norm_charFun_sub_sq α 0 (gaussianReal 0 (2 * s))
    refine integral_mono (hint _) (hint _) fun t ↦ ?_
    rw [charFun_conv, norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t))
  have hmass : ((μ ∗ ρ).prod (μ ∗ ρ)).real univ = (μ.prod μ).real univ := by
    have : (μ ∗ ρ) univ = μ univ := by rw [Measure.conv_apply_univ, measure_univ (μ := ρ), mul_one]
    simp only [measureReal_def, ← univ_prod_univ, Measure.prod_prod, this]
  have h₁ := integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub
    (Measure.ae_fst_ne_snd_prod μ μ) hμ
  have h₂ := integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub
    (Measure.ae_fst_ne_snd_prod (μ ∗ ρ) (μ ∗ ρ)) hμρ
  have hmono := setIntegral_mono_on
    (integrableOn_inv_mul_integral_exp_neg_mul_sq_sub (Measure.ae_fst_ne_snd_prod (μ ∗ ρ) _) hμρ)
    (integrableOn_inv_mul_integral_exp_neg_mul_sq_sub (Measure.ae_fst_ne_snd_prod μ μ) hμ)
    measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [hmass]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hle ⟨s, hs.le⟩) _)
        (inv_nonneg.2 hs.le)
  rw [h₁, h₂] at hmono
  linarith

end RealLine

end MeasureTheory
