/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The logarithmic kernel is conditionally strictly positive definite

For finite measures `μ` and `ν` on `ℝ` with the same total mass, no atoms and integrable pair
logarithms, the logarithmic energies satisfy
`∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν ≤ 2 ∫∫ log |x - y| dμ dν`,
with equality only when `μ = ν`. Equivalently, `-log |x - y|` is strictly positive definite on
signed measures of total mass zero. This is the strict convexity behind the uniqueness of the
minimizer of a weighted logarithmic energy.

The proof writes the kernel as a superposition of Gaussian kernels. By Frullani's integral,
`∫₀^∞ s⁻¹ (exp (-a s) - exp (-b s)) ds = log (b / a)` for `a, b > 0`, so
`-2 log |x - y| = ∫₀^∞ s⁻¹ (exp (-s (x - y)²) - exp (-s)) ds` off the diagonal. The Gaussian kernel
`exp (-s (x - y)²)` is the characteristic function of `gaussianReal 0 (2 s)` at `x - y`, so its
double integral against `μ - ν` is `∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s)` for the characteristic
functions `φ_μ` and `φ_ν`. The mass terms `exp (-s)` cancel because the masses agree, and
Fubini's theorem applies to each of the three logarithmic energies separately. The resulting
identity expresses the energy defect as `1/2 ∫₀^∞ s⁻¹ ∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s) ds`.
It vanishes only if the characteristic functions agree, which forces `μ = ν`.

## Main results

* `Real.integral_Ioi_inv_mul_exp_neg_mul_sub`: Frullani's integral for the exponential.
* `MeasureTheory.integral_norm_charFun_sub_sq_gaussianReal`: the Gaussian kernel energy of
  `μ - ν` as a Gaussian average of `‖φ_μ - φ_ν‖²`.
* `MeasureTheory.integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub`: the Gaussian superposition
  formula for the logarithmic energy of a finite measure on `ℝ × ℝ`.
* `MeasureTheory.two_mul_integral_log_abs_sub_sub_sub`: the energy defect as a superposition of
  Gaussian kernel energies.
* `MeasureTheory.integral_log_abs_sub_add_le` and
  `MeasureTheory.integral_log_abs_sub_add_eq_iff`: conditional strict positive definiteness.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  proof of Lemma 2.6.2, which uses the same Gaussian representation of the logarithm.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal NNReal

namespace Real

/-- The Frullani integrand of the exponential is integrable on `(0, ∞)`: it is bounded by
`|b - a| exp (-min a b · s)`. -/
theorem integrableOn_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s ↦ s⁻¹ * (exp (-(a * s)) - exp (-(b * s)))) (Ioi 0) := by
  wlog hab : a ≤ b generalizing a b
  · exact ((this hb ha (le_of_not_ge hab)).neg).congr_fun
      (fun s _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 ha).const_mul (b - a)) ?_ ?_
  · exact (ContinuousOn.mul (continuousOn_inv₀.mono fun s hs ↦ ne_of_gt hs)
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
    have hs : 0 < s := hs
    have h₁ : exp (-(b * s)) ≤ exp (-(a * s)) := exp_le_exp.2 (by nlinarith)
    have he : exp (-(b * s)) = exp (-(a * s)) * exp (-((b - a) * s)) := by
      rw [← exp_add]; ring_nf
    have h₂ : exp (-(a * s)) - exp (-(b * s)) ≤ s * ((b - a) * exp (-a * s)) := by
      have := add_one_le_exp (-((b - a) * s))
      rw [he, neg_mul]
      nlinarith [exp_pos (-(a * s))]
    rw [norm_mul, norm_inv, norm_of_nonneg hs.le, norm_of_nonneg (sub_nonneg.2 h₁),
      inv_mul_le_iff₀ hs]
    exact h₂

/-- **Frullani's integral** for the exponential:
`∫₀^∞ s⁻¹ (exp (-a s) - exp (-b s)) ds = log (b / a)` for `a, b > 0`. -/
theorem integral_Ioi_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi 0, s⁻¹ * (exp (-(a * s)) - exp (-(b * s))) = log (b / a) := by
  have hc : Continuous fun x : ℝ ↦ exp (-x) := by fun_prop
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ exp (-x)) (L := 1) (R := 0)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) ha hb
    ((hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds) tendsto_exp_neg_atTop_nhds_zero
    (by simpa only [smul_eq_mul] using integrableOn_inv_mul_exp_neg_mul_sub ha hb)
  simpa only [smul_eq_mul, sub_zero, mul_one] using h

/-- The Frullani integrand of the exponential has constant sign, so its absolute integral is the
absolute value `|log (b / a)|` of its integral. -/
theorem integral_Ioi_abs_inv_mul_exp_neg_mul_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi 0, |s⁻¹ * (exp (-(a * s)) - exp (-(b * s)))| = |log (b / a)| := by
  rcases le_total a b with hab | hab
  · have hlog : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha).2 hab)
    rw [abs_of_nonneg hlog, ← integral_Ioi_inv_mul_exp_neg_mul_sub ha hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ abs_of_nonneg ?_
    have hs : 0 < s := hs
    exact mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 (exp_le_exp.2 (by nlinarith)))
  · have hlog : log (b / a) ≤ 0 := log_nonpos (div_nonneg hb.le ha.le) ((div_le_one ha).2 hab)
    rw [abs_of_nonpos hlog, ← integral_Ioi_inv_mul_exp_neg_mul_sub ha hb, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ abs_of_nonpos ?_
    have hs : 0 < s := hs
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.le)
      (sub_nonpos.2 (exp_le_exp.2 (by nlinarith)))

end Real

namespace MeasureTheory

variable {μ ν : Measure ℝ}

/-- The characteristic function of a measure that is not finite is the junk value `0`, since
`x ↦ exp (⟪x, t⟫ * I)` has norm `1` and is therefore not integrable. -/
theorem charFun_eq_zero_of_not_isFiniteMeasure {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {ρ : Measure E} (h : ¬IsFiniteMeasure ρ)
    (t : E) : charFun ρ t = 0 := by
  rw [charFun_apply]
  refine integral_undef fun hi ↦ h ?_
  have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) ρ :=
    hi.norm.congr (Eventually.of_forall fun x ↦ by simp [Complex.norm_exp])
  exact (integrable_const_iff.1 h1).resolve_left one_ne_zero

/-- The product of a characteristic function with the conjugate of another is integrable
against any finite measure. -/
theorem integrable_charFun_mul_conj_charFun (μ ν : Measure ℝ) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] : Integrable (fun t ↦ charFun μ t * conj (charFun ν t)) ρ := by
  by_cases hμ : IsFiniteMeasure μ
  · by_cases hν : IsFiniteMeasure ν
    · refine (integrable_const (μ.real univ * ν.real univ)).mono'
        (continuous_charFun.mul (continuous_conj.comp continuous_charFun)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_charFun_le t) (norm_charFun_le t) (norm_nonneg _)
        measureReal_nonneg
    · simp [charFun_eq_zero_of_not_isFiniteMeasure hν]
  · simp [charFun_eq_zero_of_not_isFiniteMeasure hμ]

/-- The Gaussian kernel `exp (-s (x - y)²)` integrated against `μ ⊗ ν` is the Gaussian average
of `φ_μ · conj φ_ν`, since the kernel is the characteristic function of `gaussianReal 0 (2 s)` at
`x - y`. -/
theorem integral_exp_neg_mul_sq_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ℝ≥0) :
    ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ t, charFun μ t * conj (charFun ν t) ∂gaussianReal 0 (2 * s) := by
  let e : (ℝ × ℝ) → ℝ → ℂ := fun z t ↦ cexp (t * z.1 * I) * cexp ((-t : ℝ) * z.2 * I)
  have hpt (z : ℝ × ℝ) : (Real.exp (-(s * (z.1 - z.2) ^ 2)) : ℂ) =
      ∫ t, e z t ∂gaussianReal 0 (2 * s) := by
    have hc := charFun_gaussianReal (μ := 0) (v := 2 * s) (z.1 - z.2)
    rw [charFun_apply_real] at hc
    rw [show (fun t ↦ e z t) = fun t : ℝ ↦ cexp (↑(z.1 - z.2) * t * I) from
        funext fun t ↦ by simp only [e]; rw [← Complex.exp_add]; push_cast; ring_nf, hc,
      Complex.ofReal_exp]
    push_cast
    ring_nf
  have hint : Integrable (Function.uncurry e) ((μ.prod ν).prod (gaussianReal 0 (2 * s))) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p ↦ ?_)
    simp [e, Function.uncurry, Complex.norm_exp]
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [e]
  rw [integral_prod_mul (fun x : ℝ ↦ cexp (t * x * I)) (fun y : ℝ ↦ cexp ((-t : ℝ) * y * I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_neg]

/-- **Gaussian kernel energy of a difference of measures.** For finite measures `μ` and `ν` on
`ℝ`, the double integral of `exp (-s (x - y)²)` against `(μ - ν) ⊗ (μ - ν)` is the average of
`‖φ_μ - φ_ν‖²` against `gaussianReal 0 (2 s)`. In particular it is nonnegative. -/
theorem integral_norm_charFun_sub_sq_gaussianReal [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s) =
      (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν := by
  have hswap : ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂ν.prod μ =
      ∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub z.1 z.2, neg_sq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hpt (t : ℝ) : ((‖charFun μ t - charFun ν t‖ ^ 2 : ℝ) : ℂ) =
      charFun μ t * conj (charFun μ t) + charFun ν t * conj (charFun ν t) -
        (charFun μ t * conj (charFun ν t) + charFun ν t * conj (charFun μ t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
    ring
  simp_rw [hpt]
  have h (α β : Measure ℝ) := integrable_charFun_mul_conj_charFun α β (gaussianReal 0 (2 * s))
  rw [integral_sub, integral_add (h μ μ) (h ν ν), integral_add (h μ ν) (h ν μ),
    ← integral_exp_neg_mul_sq_sub_prod, ← integral_exp_neg_mul_sq_sub_prod,
    ← integral_exp_neg_mul_sq_sub_prod, ← integral_exp_neg_mul_sq_sub_prod, hswap]
  · push_cast
    ring
  · exact (h μ μ).add (h ν ν)
  · exact (h μ ν).add (h ν μ)

/-- The Gaussian superposition of the logarithmic energy, with its integrability. -/
private theorem integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub
    {α : Measure (ℝ × ℝ)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
        -2 * ∫ z, Real.log |z.1 - z.2| ∂α := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun z s ↦
    s⁻¹ * (Real.exp (-((z.1 - z.2) ^ 2 * s)) - Real.exp (-(1 * s)))
  have hsec (z : ℝ × ℝ) (hz : z.1 ≠ z.2) : 0 < (z.1 - z.2) ^ 2 :=
    pow_pos (abs_pos.2 (sub_ne_zero.2 hz)) 2 |>.trans_eq (sq_abs _)
  have hlog_eq (z : ℝ × ℝ) :
      Real.log (1 / (z.1 - z.2) ^ 2) = -2 * Real.log |z.1 - z.2| := by
    rw [one_div, Real.log_inv, ← sq_abs, Real.log_pow]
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
      ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s)) := by
    intro s hs
    have hs : 0 < s := hs
    have hexp : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-((z.1 - z.2) ^ 2 * s))) α := by
      refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      positivity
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

/-- Let `α` be a finite measure on `ℝ × ℝ` under which collisions are null and the pair
logarithm is integrable. Then `s ↦ s⁻¹ (∫ exp (-s (x - y)²) dα - α(ℝ × ℝ) exp (-s))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_inv_mul_integral_exp_neg_mul_sq_sub {α : Measure (ℝ × ℝ)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) :=
  (integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub hdiag hlog).1

/-- **Gaussian superposition of the logarithmic energy.** Let `α` be a finite measure on
`ℝ × ℝ` under which collisions are null and the pair logarithm is integrable. Then
`∫₀^∞ s⁻¹ (∫ exp (-s (x - y)²) dα - α(ℝ × ℝ) exp (-s)) ds = -2 ∫ log |x - y| dα`. -/
theorem integral_Ioi_inv_mul_integral_exp_neg_mul_sq_sub {α : Measure (ℝ × ℝ)}
    [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) α) :
    ∫ s in Ioi 0, s⁻¹ *
        ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
      -2 * ∫ z, Real.log |z.1 - z.2| ∂α :=
  (integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub hdiag hlog).2

/-- Collisions are null under `ν ⊗ μ` when `μ` has null singletons. -/
theorem Measure.ae_prod_fst_ne_snd {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {μ : Measure X} (ν : Measure X) [NullSingletonClass μ] :
    ∀ᵐ z ∂ν.prod μ, z.1 ≠ z.2 := by
  rw [ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_)
    (Measure.prod_graph_eq_zero (μ := ν) (ν := μ) measurable_id)
  exact (not_not.1 hz).symm

/-- The Gaussian superposition of the logarithmic energy defect: the weighted Gaussian kernel
energies of `μ - ν` are integrable on `(0, ∞)` and integrate to twice the defect. -/
private theorem integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) :
    IntegrableOn (fun s ↦ s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal)) (Ioi 0) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) =
        2 * (2 * (∫ z, Real.log |z.1 - z.2| ∂μ.prod ν) - (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) -
          ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν) := by
  obtain ⟨i₁, e₁⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub
    (Measure.ae_prod_fst_ne_snd μ) hμ
  obtain ⟨i₂, e₂⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub
    (Measure.ae_prod_fst_ne_snd ν) hν
  obtain ⟨i₃, e₃⟩ := integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub
    (Measure.ae_prod_fst_ne_snd μ) hμν
  have hm : ν.real univ = μ.real univ := by simp [measureReal_def, hmass]
  have hpm (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (α.prod β).real univ = α.real univ * β.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hpm, hm] at e₂ e₃ i₂ i₃
  rw [hpm] at e₁ i₁
  have hcongr : EqOn (fun s ↦ s⁻¹ *
      ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal))
      ((fun s ↦ s⁻¹ * ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod μ) -
          μ.real univ * μ.real univ * Real.exp (-s))) +
        (fun s ↦ s⁻¹ * ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂ν.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s))) -
        fun s ↦ 2 * (s⁻¹ * ((∫ z, Real.exp (-(s * (z.1 - z.2) ^ 2)) ∂μ.prod ν) -
          μ.real univ * μ.real univ * Real.exp (-s)))) (Ioi 0) := by
    intro s hs
    have hs : 0 < s := hs
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_norm_charFun_sub_sq_gaussianReal, Real.coe_toNNReal s hs.le]
    ring
  have hint := (i₁.add i₂).sub (i₃.const_mul 2)
  refine ⟨hint.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' (i₁.add i₂) (i₃.const_mul 2),
    integral_add' i₁ i₂, integral_const_mul, e₁, e₂, e₃]
  ring

/-- **The logarithmic energy defect as a superposition of Gaussian kernel energies.** For finite
measures `μ` and `ν` on `ℝ` of equal mass, with null singletons and integrable pair logarithms,
`2 ∫∫ log |x - y| dμ dν - ∫∫ log |x - y| dμ dμ - ∫∫ log |x - y| dν dν` equals
`1/2 ∫₀^∞ s⁻¹ ∫ ‖φ_μ - φ_ν‖² d gaussianReal 0 (2 s) ds`. -/
theorem two_mul_integral_log_abs_sub_sub_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) :
    2 * (∫ z, Real.log |z.1 - z.2| ∂μ.prod ν) - (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) -
        ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν =
      1 / 2 * ∫ s in Ioi 0, s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) := by
  rw [(integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν hμν).2]
  ring

/-- **Conditional positive definiteness of the logarithmic kernel.** For finite measures `μ` and
`ν` on `ℝ` of equal mass, with null singletons and integrable pair logarithms,
`∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν ≤ 2 ∫∫ log |x - y| dμ dν`. -/
theorem integral_log_abs_sub_add_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) :
    (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) + ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν ≤
      2 * ∫ z, Real.log |z.1 - z.2| ∂μ.prod ν := by
  have h := two_mul_integral_log_abs_sub_sub_sub hmass hμ hν hμν
  have hnonneg : 0 ≤ ∫ s in Ioi 0, s⁻¹ *
      ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal) :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (inv_nonneg.2 (le_of_lt hs)) (integral_nonneg fun t ↦ sq_nonneg _)
  linarith

/-- **Conditional strict positive definiteness of the logarithmic kernel.** For finite measures
`μ` and `ν` on `ℝ` of equal mass, with null singletons and integrable pair logarithms,
`∫∫ log |x - y| dμ dμ + ∫∫ log |x - y| dν dν = 2 ∫∫ log |x - y| dμ dν` only when `μ = ν`. -/
theorem integral_log_abs_sub_add_eq_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) :
    (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) + ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν =
      2 * ∫ z, Real.log |z.1 - z.2| ∂μ.prod ν ↔ μ = ν := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  set D : ℝ → ℝ := fun s ↦ ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂gaussianReal 0 (2 * s.toNNReal)
    with hD
  have h := two_mul_integral_log_abs_sub_sub_sub hmass hμ hν hμν
  have hzero : ∫ s in Ioi 0, s⁻¹ * D s = 0 := by simp only [hD]; linarith
  have hD_nonneg (s : ℝ) : 0 ≤ D s := integral_nonneg fun t ↦ sq_nonneg _
  have hDint : IntegrableOn (fun s ↦ s⁻¹ * D s) (Ioi 0) :=
    (integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq hmass hμ hν hμν).1
  have hae : (fun s ↦ s⁻¹ * D s) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs ↦ mul_nonneg (inv_nonneg.2 (le_of_lt hs)) (hD_nonneg s)))
      hDint).1 hzero
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
  obtain ⟨s, hs0, hs⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hs : (0 : ℝ) < s := hs
  have hDs : D s = 0 := by
    simpa [(inv_pos.2 hs).ne'] using hs0
  have hv : 2 * s.toNNReal ≠ 0 := by simp [hs]
  have hint : Integrable (fun t ↦ ‖charFun μ t - charFun ν t‖ ^ 2)
      (gaussianReal 0 (2 * s.toNNReal)) := by
    refine (integrable_const ((μ.real univ + ν.real univ) ^ 2)).mono'
      (((continuous_charFun.sub continuous_charFun).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (norm_charFun_le t) (norm_charFun_le t))) 2
  have hae' := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun t ↦ sq_nonneg _)
    hint).1 hDs
  have hvol : charFun μ =ᵐ[volume] charFun ν := by
    refine (gaussianReal_absolutelyContinuous' 0 hv).ae_le (hae'.mono fun t ht ↦ ?_)
    simpa [sub_eq_zero] using ht
  exact Measure.ext_of_charFun ((Continuous.ae_eq_iff_eq volume continuous_charFun
    continuous_charFun).1 hvol)

end MeasureTheory
