/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Tilted

/-!
# Products of Gaussian measures on `ℝ^ι`

A product of nondegenerate Gaussian laws on `ℝ` with arbitrary means and variances is Lebesgue
measure on `ℝ^ι` weighted by the product of their densities. This is the likelihood of independent
Gaussian observations, as used by the normal–normal conjugate update.

In particular the standard Gaussian `γ^ι = Measure.pi (fun _ : ι => gaussianReal 0 1)` is
Lebesgue measure on `ℝ^ι` weighted by the joint density `x ↦ ∏ i, gaussianPDFReal 0 1 (x i)`. That
identification is what lets a weight-in-the-measure statement about `γ^ι` be read as a
weight-in-the-function statement about `volume^ι`, via `TauCeti.weightL2Isometry`.

Like `TauCeti.Probability.gaussianPDFReal_zero_one`, these are statements about the Gaussian
distribution alone (no orthogonal family and no statistical model appears), so they live here
rather than with the multi-index Hermite basis or the Bayesian updates that consume them.

## Main statements

* `TauCeti.Probability.prod_gaussianPDFReal_zero_one`: the joint density in closed form,
  `(2π)^(-d/2) · e^{-∑ᵢ xᵢ²/2}`, where `d` is the number of coordinates.
* `TauCeti.Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF`: a product of
  nondegenerate Gaussian laws with arbitrary means and variances is `volume^ι` weighted by the
  product of their densities.
* `TauCeti.Probability.pi_gaussianReal_eq_withDensity`: `γ^ι = volume^ι` weighted by the joint
  density.
* `TauCeti.Probability.pi_volume_absolutelyContinuous_pi_gaussianReal`: the joint density never
  vanishes, so
  `volume^ι`-null sets are exactly `γ^ι`-null sets in the direction one needs to move an
  almost-everywhere statement from `γ^ι` to `volume^ι`.
* `TauCeti.Probability.withDensity_exp_sum_mul_sub_pi_gaussianReal`: an exponential weight shifts
  the means of a product of Gaussian laws.
* `TauCeti.Probability.pi_gaussianReal_map_add_const`: a translate of a product of Gaussian laws is
  the product of the translated laws.
* `TauCeti.Probability.map_add_right_pi_gaussianReal_eq_withDensity`: the density of a translate of
  a product of Gaussian laws with respect to that product.
* `TauCeti.Probability.pi_gaussianReal_le_smul_pi_gaussianReal_zero`: a product of Gaussian laws of
  variances `v i` is dominated by a multiple of the centred product with variances `2 * v i`.
* `TauCeti.Probability.exp_mul_exp_le_mul_prod_gaussianPDFReal` bounds a Gaussian weight with
  exponential growth by a multiple of a product Gaussian density.
* `ProbabilityTheory.isGaussian_pi`: a finite product of Gaussian measures is Gaussian. In
  particular `γ^ι` is Gaussian, so the Gaussian moment and integrability API applies to it.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A finite product of Gaussian measures on second-countable real normed Borel spaces
is Gaussian. -/
instance isGaussian_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    (μ : (i : ι) → Measure (E i)) [∀ i, IsGaussian (μ i)] : IsGaussian (Measure.pi μ) := by
  classical
  refine isGaussian_of_charFunDual_eq fun L ↦ ?_
  -- A linear form on the product is the sum of its restrictions to the factors.
  have hL : ⇑L = ∑ i, fun x : (i : ι) → E i ↦ L.comp (.single ℝ E i) (x i) := by
    funext x
    simpa only [Finset.sum_apply] using
      (ContinuousLinearMap.sum_comp_single (L := L) (v := x)).symm
  have hmean : (Measure.pi μ)[L] = ∑ i, (μ i)[L.comp (.single ℝ E i)] := by
    simp only [hL, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_comp_eval (IsGaussian.integrable_dual _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_comp_eval (by fun_prop)
  have hvar : Var[L; Measure.pi μ] = ∑ i, Var[L.comp (.single ℝ E i); μ i] := by
    rw [hL]
    exact variance_sum_pi fun i ↦ IsGaussian.memLp_dual (μ i) _ 2 (by simp)
  rw [charFunDual_pi, integral_complex_ofReal, hmean, hvar]
  simp_rw [IsGaussian.charFunDual_eq, ← Complex.exp_sum, integral_complex_ofReal]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]

end ProbabilityTheory

namespace TauCeti.Probability

/-- **A finite product of nondegenerate Gaussian laws on `ℝ` is `volume^ι` weighted by the product
of their densities.** Each factor is `volume` weighted by its density
(`ProbabilityTheory.gaussianReal_of_var_ne_zero`), and coordinatewise densities multiply
(`TauCeti.pi_withDensity`). -/
theorem pi_gaussianReal_eq_withDensity_prod_gaussianPDF {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i ↦ gaussianReal (μ i) (v i))
      = (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ∏ i, gaussianPDF (μ i) (v i) (x i) := by
  have (i : ι) : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (μ i) (v i))) := by
    rw [← gaussianReal_of_var_ne_zero _ (hv i)]
    infer_instance
  simp_rw [gaussianReal_of_var_ne_zero _ (hv _)]
  exact pi_withDensity _ fun i ↦ measurable_gaussianPDF (μ i) (v i)

/-- Completing the square: the density `exp (-c ∑ x k ^ 2)` times `exp (L ∑ |x k|)` is at most a
constant times the density of the centred product Gaussian law of variance `1 / c`. -/
theorem exp_mul_exp_le_mul_prod_gaussianPDFReal {ι : Type*} [Fintype ι] {c : ℝ≥0}
    (hc : c ≠ 0) (L : ℝ) (x : ι → ℝ) :
    Real.exp (-c * ∑ k, x k ^ 2) * Real.exp (L * ∑ k, |x k|) ≤
      (Real.exp (L ^ 2 / (2 * c)) * √(2 * Real.pi * (c⁻¹ : ℝ≥0))) ^ Fintype.card ι *
        ∏ k, gaussianPDFReal 0 c⁻¹ (x k) := by
  rw [← Real.exp_add, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  gcongr with k
  rw [gaussianPDFReal, mul_assoc, mul_inv_cancel_left₀ (by positivity), sub_zero, NNReal.coe_inv]
  have he : -(x k) ^ 2 / (2 * (c : ℝ)⁻¹) = -(c / 2 : ℝ) * x k ^ 2 := by field_simp
  rw [he]
  simpa only [neg_mul, sub_neg_eq_add, neg_sq, sq_abs] using
    exp_neg_mul_sq_sub_mul_le (b := (c : ℝ)) (by positivity) (-L) |x k|

/-- **Domination of a shifted Gaussian law.** If zero-variance coordinates have zero mean,
the product with means `m i` and variances `v i` is at most `∏ i, √2 exp (m i ^ 2 / (2 v i))`
times the centred product with variances `2 v i`. -/
theorem pi_gaussianReal_le_smul_pi_gaussianReal_zero {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {v : ι → ℝ≥0} (hv : ∀ i, v i = 0 → m i = 0) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)) ≤
      (∏ i, ENNReal.ofReal (√2 * Real.exp (m i ^ 2 / (2 * v i)))) •
        Measure.pi fun i ↦ gaussianReal 0 (2 * v i) := by
  simp_rw [ENNReal.ofReal]
  rw [← ENNReal.ofNNReal_finsetProd, Measure.coe_nnreal_smul, ← Measure.pi_smul]
  refine Measure.pi_mono fun i ↦ ?_
  rw [← Measure.coe_nnreal_smul, ENNReal.ofNNReal_toNNReal]
  by_cases hvi : v i = 0
  · rw [hv i hvi, hvi, mul_zero, NNReal.coe_zero, mul_zero, div_zero, Real.exp_zero, mul_one]
    intro s
    rw [_root_.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left (by positivity) (by simp)
  rw [gaussianReal_of_var_ne_zero _ hvi,
    gaussianReal_of_var_ne_zero _ (mul_ne_zero two_ne_zero hvi),
    ← withDensity_smul _ (by fun_prop)]
  refine withDensity_mono (.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsqrt : √(2 * Real.pi * (2 * v i : ℝ≥0)) = √2 * √(2 * Real.pi * v i) := by
    rw [← Real.sqrt_mul zero_le_two]
    push_cast
    ring_nf
  have hexp : -(x - m i) ^ 2 / (2 * v i) ≤
      m i ^ 2 / (2 * v i) + -(x - 0) ^ 2 / (2 * (2 * v i : ℝ≥0)) := by
    push_cast
    field_simp
    linarith [add_sq_le (a := x - m i) (b := m i)]
  calc gaussianPDFReal (m i) (v i) x
      ≤ (√(2 * Real.pi * v i))⁻¹ *
        Real.exp (m i ^ 2 / (2 * v i) + -(x - 0) ^ 2 / (2 * (2 * v i : ℝ≥0))) := by
        rw [gaussianPDFReal]
        gcongr
    _ = _ := by
        rw [gaussianPDFReal, hsqrt, Real.exp_add]
        field_simp

variable (ι : Type*) [Fintype ι]

/-- The joint standard Gaussian density on `ℝ^ι` is everywhere positive. -/
theorem prod_gaussianPDFReal_pos (x : ι → ℝ) : 0 < ∏ i, gaussianPDFReal 0 1 (x i) :=
  Finset.prod_pos fun i _ => gaussianPDFReal_pos 0 1 (x i) one_ne_zero

/-- **The joint standard Gaussian density on `ℝ^ι` in closed form**: the normalisation
`(2π)^(-d/2)` in the dimension `d`, times the exponential of minus half the sum of the squared
coordinates. -/
theorem prod_gaussianPDFReal_zero_one (x : ι → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (x i)
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-(∑ i, x i ^ 2) / 2) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hconst : (√(2 * π))⁻¹ ^ Fintype.card ι = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.inv_sqrt_pow_eq_rpow hπ.le _
  have hexp : ∑ i, -(x i ^ 2 / 2) = -(∑ i, x i ^ 2) / 2 := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => gaussianPDFReal_zero_one (x i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, hconst, hexp]

/-- Completing the square in the exponent shifts the joint standard Gaussian density to
mean `a` and multiplies its unnormalised mass by `exp ((∑ i, a i ^ 2) / 2)`. -/
theorem exp_neg_sum_sq_div_two_add_sum_mul_eq (a z : ι → ℝ) :
    exp (-(∑ i, z i ^ 2) / 2 + ∑ i, z i * a i) =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * exp ((∑ i, a i ^ 2) / 2) *
        ∏ i, gaussianPDFReal (a i) 1 (z i) := by
  have hd := prod_gaussianPDFReal_zero_one ι (fun i ↦ z i - a i)
  simp only [gaussianPDFReal_sub, zero_add] at hd
  -- Cancel the Gaussian normalisation before comparing the two quadratic exponents.
  rw [hd, mul_mul_mul_comm, ← Real.rpow_add (by positivity)]
  simp only [neg_div, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [← exp_add]
  congr 1
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The joint standard Gaussian density on `ℝ^ι` is measurable. -/
theorem measurable_prod_gaussianPDFReal :
    Measurable fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i) :=
  Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

/-- **The standard Gaussian on `ℝ^ι` is `volume^ι` weighted by the joint density**, written as
the real product `∏ i, gaussianPDFReal 0 1 (x i)`. -/
theorem pi_gaussianReal_eq_withDensity :
    (Measure.pi fun _ : ι => (gaussianReal 0 1 : Measure ℝ))
      = (Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity
        fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  rw [pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ => one_ne_zero]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun x =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)).symm)

/-- **`volume^ι` is absolutely continuous with respect to `γ^ι`.** The joint density is everywhere
positive, so weighting by it kills no set of positive measure. This is what moves an
almost-everywhere identification of a `L²(γ^ι)` representative to one holding `volume^ι`-almost
everywhere, where the `√`-density envelope lives. -/
theorem pi_volume_absolutelyContinuous_pi_gaussianReal :
    (Measure.pi fun _ : ι => (volume : Measure ℝ))
      ≪ Measure.pi fun _ : ι => (gaussianReal 0 1 : Measure ℝ) := by
  rw [pi_gaussianReal_eq_withDensity]
  exact absolutelyContinuous_withDensity_ofReal (measurable_prod_gaussianPDFReal ι).aemeasurable
    (.of_forall (prod_gaussianPDFReal_pos ι))

/-- **Exponential weights shift the means of a product of Gaussian laws.** The product of the laws
`N(m i, v i)`, weighted by `exp (∑ i, (t i * x i - (m i * t i + v i * t i ^ 2 / 2)))`, is the
product of the laws `N(m i + v i * t i, v i)`. Variances `v i = 0` are allowed. -/
theorem withDensity_exp_sum_mul_sub_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → ℝ≥0) (t : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)).withDensity
        (fun x ↦ ENNReal.ofReal (exp (∑ i, (t i * x i - (m i * t i + v i * t i ^ 2 / 2))))) =
      Measure.pi fun i ↦ gaussianReal (m i + v i * t i) (v i) := by
  have (i : ι) : SigmaFinite ((gaussianReal (m i) (v i)).withDensity fun x ↦
      ENNReal.ofReal (exp (t i * x - (m i * t i + v i * t i ^ 2 / 2)))) := by
    rw [withDensity_exp_mul_sub_gaussianReal]
    infer_instance
  simp_rw [← withDensity_exp_mul_sub_gaussianReal]
  rw [pi_withDensity _ fun i ↦ by fun_prop]
  simp_rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le]

/-- Translating a product of the Gaussian laws `N(m i, v i)` by the vector `a` gives the product of
the laws `N(m i + a i, v i)`. -/
theorem pi_gaussianReal_map_add_const {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0)
    (a : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (· + a) =
      Measure.pi fun i ↦ gaussianReal (m i + a i) (v i) := by
  simp_rw [← gaussianReal_map_add_const]
  have hadd : (· + a) = fun (x : ι → ℝ) i ↦ x i + a i := rfl
  rw [hadd, Measure.pi_map_pi (f := fun i x ↦ x + a i) fun i ↦ by fun_prop]

/-- **Density of a translated product of Gaussian laws.** The image of the product of the laws
`N(m i, v i)` under the translation by `a` has the density
`exp (∑ i, (a i / v i * (x i - m i) - a i ^ 2 / (2 * v i)))` with respect to that product, provided
that `a i = 0` whenever `v i = 0`. This holds in particular if all variances are positive. For
the standard Gaussian law of a Euclidean space, see
`map_add_right_stdGaussian_eq_withDensity`. -/
theorem map_add_right_pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (v : ι → ℝ≥0) {a : ι → ℝ} (ha : ∀ i, v i = 0 → a i = 0) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (· + a) =
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)).withDensity fun x ↦
        ENNReal.ofReal (exp (∑ i, (a i / v i * (x i - m i) - a i ^ 2 / (2 * v i)))) := by
  have hva (i : ι) : (v i : ℝ) * (a i / v i) = a i := by
    rcases eq_or_ne (v i) 0 with hv | hv
    · simp [hv, ha i hv]
    · field_simp
  have hterm (x : ι → ℝ) (i : ι) : a i / v i * (x i - m i) - a i ^ 2 / (2 * v i) =
      a i / v i * x i - (m i * (a i / v i) + v i * (a i / v i) ^ 2 / 2) := by
    rcases eq_or_ne (v i) 0 with hv | hv
    · simp [hv]
    · have : (v i : ℝ) ≠ 0 := by exact_mod_cast hv
      field_simp
      ring
  simp_rw [hterm, withDensity_exp_sum_mul_sub_pi_gaussianReal m v fun i ↦ a i / v i, hva,
    pi_gaussianReal_map_add_const]

end TauCeti.Probability
