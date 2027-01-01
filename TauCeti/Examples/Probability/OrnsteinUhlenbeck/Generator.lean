/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
public import TauCeti.Probability.OrnsteinUhlenbeck.Hermite

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.HasLaw
import TauCeti.Probability.OrnsteinUhlenbeck.Variance

/-!
# The Ornstein–Uhlenbeck generator: examples

Let `γ` be the standard Gaussian law, `P_t` the Ornstein–Uhlenbeck semigroup and
`L f = Δ f - ⟪x, ∇ f⟫` its generator. The identities `L P_t f = P_t L f` and
`P_t H_α = e^(-|α| t) H_α` hold for `t ≥ 0`. The first one, the backward equation
`∂_t P_t f = P_t L f` and the Dirichlet form `∫ f · L g dγ = -∫ ⟪∇ f, ∇ g⟫ dγ` are proved for
functions whose derivatives grow at most polynomially. The following examples show what goes wrong
at negative times, and without a growth condition in the last two identities.

* For `t < 0` the square of a coordinate violates `L P_t f = P_t L f`, and the Hermite polynomial
  `(x i)² - 1` is not an eigenfunction of `P_t`.
* The Dirichlet form fails for `f = 1` and the function `g` of one coordinate with
  `g' (y) = √(2π) e^(y² / 2) arctan y`: the left side is `π` and the right side is `0`.
* The backward equation fails for the bounded smooth function `sin (e^((x i)²))`: from time
  `(log 2) / 2` on, `L f` is not integrable against the kernels, so `P_t (L f)` is the junk value
  `0`, while `P_t f` is not constant in `t`.

The normalisation of the Hermite polynomials also matters: `4 (x i)² - 2`, the polynomial of
degree two that is orthogonal for the weight `e^(-x²)`, is not an eigenfunction of `L`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set Topology
open scoped Gradient NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-! ### Negative times and the normalisation of the Hermite polynomials -/

/-- The generator on a quadratic polynomial in one coordinate. -/
private theorem ouGenerator_mul_sq_add (a c : ℝ) (i : ι) (x : EuclideanSpace ℝ ι) :
    ouGenerator (fun y ↦ a * y i ^ 2 + c) x = 2 * a - 2 * a * x i ^ 2 := by
  rw [ouGenerator_comp_eval (h := fun y ↦ a * y ^ 2 + c) (h' := fun y ↦ 2 * a * y) (h'' := 2 * a)
    (.of_forall fun y ↦ by simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_pow 2 y).const_mul a).add_const c)
    (by simpa using (hasDerivAt_id (x i)).const_mul (2 * a))]
  ring

/-- **The time must be nonnegative in `L P_t = P_t L`.** For the square of a coordinate and `t < 0`,
the two sides differ by `2 (e^(-2t) - 1) ≠ 0` at every point. -/
example {t : ℝ} (ht : t < 0) (i : ι) (x : EuclideanSpace ℝ ι) :
    ouGenerator (ouSemigroup t fun y ↦ y i ^ 2) x -
        ouSemigroup t (ouGenerator fun y ↦ y i ^ 2) x = 2 * (exp (-2 * t) - 1) ∧
      0 < 2 * (exp (-2 * t) - 1) := by
  have hL := funext (ouGenerator_mul_sq_add 1 0 i)
  have hP : ouSemigroup t (fun y : EuclideanSpace ℝ ι ↦ y i ^ 2) =
      fun y ↦ exp (-2 * t) * y i ^ 2 + 0 := by
    ext y
    simp [ouSemigroup_of_nonpos ht.le, mul_pow, Real.exp_neg_sq]
  simp only [one_mul, add_zero, mul_one] at hL
  refine ⟨?_, by linarith [one_lt_exp_iff.2 (show 0 < -2 * t by linarith)]⟩
  rw [hP, ouGenerator_mul_sq_add, hL, ouSemigroup_of_nonpos ht.le]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.exp_neg_sq]
  ring

/-- **The time must be nonnegative in `P_t H_α = e^(-|α| t) H_α`.** For `t < 0` the identity fails
for the Hermite polynomial `(x i)² - 1`, at the origin. -/
example [DecidableEq ι] {t : ℝ} (ht : t < 0) (i : ι) :
    ouSemigroup t (hermiteProd (Pi.single i 2)) 0 ≠
      exp (-(∑ j, ((Pi.single i 2 : ι → ℕ) j : ℝ)) * t) * hermiteProd (Pi.single i 2) 0 := by
  have h0 : hermiteProd (Pi.single i 2) (0 : EuclideanSpace ℝ ι) = -1 := by
    rw [hermiteProd_def, Finset.prod_eq_single i]
    · simp [Polynomial.hermite_succ]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hsum : ∑ j, ((Pi.single i 2 : ι → ℕ) j : ℝ) = 2 := by
    rw [← Nat.cast_sum, Finset.sum_pi_single']
    simp
  rw [ouSemigroup_of_nonpos ht.le, smul_zero, h0, hsum]
  have := one_lt_exp_iff.2 (show 0 < -2 * t by linarith)
  intro h
  linarith

/-- **The Hermite polynomials must be normalised for the weight `e^(-x² / 2)`.** The polynomial
`4 (x i)² - 2`, which belongs to the weight `e^(-x²)`, is not an eigenfunction of the generator. -/
example (i : ι) (c : ℝ) :
    ouGenerator (fun x : EuclideanSpace ℝ ι ↦ 4 * x i ^ 2 - 2) ≠
      fun x ↦ c * (4 * x i ^ 2 - 2) := by
  classical
  intro h
  simp_rw [sub_eq_add_neg _ (2 : ℝ), funext (ouGenerator_mul_sq_add 4 (-2) i)] at h
  have h0 := congrFun h 0
  have h1 := congrFun h (EuclideanSpace.single i 1)
  norm_num at h0 h1
  linarith

/-! ### The Dirichlet form without a growth condition -/

/-- **The growth condition is needed in the Dirichlet form.** There is a `C²` function `g` with
`∫ 1 · L g dγ = π`, although the gradient of the constant `1` vanishes. -/
theorem exists_integral_one_mul_ouGenerator_eq_pi [Nonempty ι] :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 g ∧
    ∫ x, 1 * ouGenerator g x ∂stdGaussian (EuclideanSpace ℝ ι) = π ∧
    -∫ x, ⟪∇ (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) x, ∇ g x⟫
      ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  let i : ι := Classical.arbitrary ι
  let k' : ℝ → ℝ := fun y ↦ √(2 * π) * exp (y ^ 2 / 2) * arctan y
  let k : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, k' s
  have hk'c : ContDiff ℝ 1 k' := by
    exact (contDiff_const.mul (by fun_prop)).mul contDiff_arctan
  have hk (y : ℝ) : HasDerivAt k (k' y) y := hk'c.continuous.integral_hasStrictDerivAt 0 y
    |>.hasDerivAt
  have hk' (y : ℝ) : HasDerivAt k'
      (y * k' y + √(2 * π) * exp (y ^ 2 / 2) * (1 + y ^ 2)⁻¹) y := by
    have h := (((((hasDerivAt_pow 2 y).div_const 2).exp).const_mul √(2 * π))).mul
      (hasDerivAt_arctan' y)
    convert h using 1
    simp only [k']
    push_cast
    ring
  have hkc : ContDiff ℝ 2 k := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from (one_add_one_eq_two).symm, contDiff_succ_iff_deriv]
    exact ⟨fun y ↦ (hk y).differentiableAt, by simp, by
      rwa [show deriv k = k' from funext fun y ↦ (hk y).deriv]⟩
  have hproj : ContDiff ℝ 2 fun x : EuclideanSpace ℝ ι ↦ x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ⟨fun x ↦ k (x i), hkc.comp hproj, ?_, by simp [gradient]⟩
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ ι ↦ x i) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((measurePreserving_eval (fun _ ↦ gaussianReal 0 1) i).comp
      measurePreserving_ofLp_stdGaussian).hasLaw
  have hL (x : EuclideanSpace ℝ ι) : 1 * ouGenerator (fun x ↦ k (x i)) x =
      ((fun y : ℝ ↦ √(2 * π) * exp (y ^ 2 / 2) * (1 + y ^ 2)⁻¹) ∘ fun x ↦ x i) x := by
    rw [ouGenerator_comp_eval (.of_forall hk) (hk' (x i)), one_mul, Function.comp_apply]
    ring
  simp_rw [hL]
  rw [hlaw.integral_comp (by fun_prop), integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans integral_univ_inv_one_add_sq
  have hs : √(2 * π) ≠ 0 := by positivity
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [exp_neg]
  field_simp

/-! ### The backward equation without a growth condition -/

/-- The one-dimensional generator applied to `sin (e^(y²))`. -/
private noncomputable def oscillation (y : ℝ) : ℝ :=
  2 * (1 + y ^ 2) * exp (y ^ 2) * cos (exp (y ^ 2)) -
    4 * y ^ 2 * exp (y ^ 2) ^ 2 * sin (exp (y ^ 2))

private theorem ouGenerator_sin_exp_sq (i : ι) (x : EuclideanSpace ℝ ι) :
    ouGenerator (fun y ↦ sin (exp (y i ^ 2))) x = oscillation (x i) := by
  have hE (y : ℝ) : HasDerivAt (fun y : ℝ ↦ exp (y ^ 2)) (exp (y ^ 2) * (2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).exp
  have h' (y : ℝ) := (hE y).sin
  have h'' (y : ℝ) := (hE y).cos.mul ((hE y).mul ((hasDerivAt_id' y).const_mul 2))
  rw [ouGenerator_comp_eval (.of_forall h') (h'' (x i)), oscillation]
  simp only [Pi.mul_apply]
  ring

/-- The product of `|L f|` with the weight `e^(-y²)` dominates the derivative of
`2 y⁵ / 5 - y sin (2 e^(y²)) / 2 - 3 y / 2`. -/
private theorem le_abs_exp_neg_sq_mul_oscillation (y : ℝ) :
    2 * y ^ 4 - (sin (2 * exp (y ^ 2)) +
      y * (cos (2 * exp (y ^ 2)) * (2 * (exp (y ^ 2) * (2 * y))))) / 2 - 3 / 2 ≤
        |exp (-y ^ 2) * oscillation y| := by
  set u := exp (y ^ 2) with hu
  have hu1 : 1 + y ^ 2 ≤ u := by linarith [add_one_le_exp (y ^ 2)]
  have hval : exp (-y ^ 2) * oscillation y =
      2 * (1 + y ^ 2) * cos u - 4 * y ^ 2 * u * sin u := by
    rw [oscillation, ← hu, exp_neg, ← hu]
    have : u ≠ 0 := (exp_pos _).ne'
    field_simp
  -- Multiply by `-sin u`, which has absolute value at most one.
  have habs : -sin u * (exp (-y ^ 2) * oscillation y) ≤ |exp (-y ^ 2) * oscillation y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one u)
  refine le_trans ?_ habs
  rw [hval]
  have h1 : sin (2 * u) ≤ 1 := sin_le_one _
  have h2 : -1 ≤ sin (2 * u) := neg_one_le_sin _
  have h3 : sin (2 * u) = 2 * sin u * cos u := sin_two_mul u
  have h4 : cos (2 * u) = 1 - 2 * sin u ^ 2 := by rw [cos_two_mul, cos_sq']; ring
  have h5 : y ^ 2 * (1 + y ^ 2) ≤ y ^ 2 * u := mul_le_mul_of_nonneg_left hu1 (sq_nonneg y)
  have h6 : (1 + y ^ 2) * sin (2 * u) ≤ 1 + y ^ 2 :=
    mul_le_of_le_one_right (by positivity) h1
  have h7 : -sin u * (2 * (1 + y ^ 2) * cos u - 4 * y ^ 2 * u * sin u) =
      2 * (y ^ 2 * u) - 2 * (y ^ 2 * u) * cos (2 * u) - (1 + y ^ 2) * sin (2 * u) := by
    rw [h3, h4]
    ring
  rw [h7]
  nlinarith [sq_nonneg y]

/-- The product of `L f` with the weight `e^(-y²)` is not integrable on `(0, ∞)`, since its absolute
value dominates the derivative of a function that tends to infinity. -/
private theorem not_integrableOn_exp_neg_sq_mul_oscillation :
    ¬IntegrableOn (fun y ↦ exp (-y ^ 2) * oscillation y) (Ioi 0) := by
  intro hint
  let G : ℝ → ℝ := fun y ↦ 2 / 5 * y ^ 5 - y * sin (2 * exp (y ^ 2)) / 2 - 3 / 2 * y
  let G' : ℝ → ℝ := fun y ↦ 2 * y ^ 4 - (sin (2 * exp (y ^ 2)) +
    y * (cos (2 * exp (y ^ 2)) * (2 * (exp (y ^ 2) * (2 * y))))) / 2 - 3 / 2
  have hG (y : ℝ) : HasDerivAt G (G' y) y := by
    have hE : HasDerivAt (fun y : ℝ ↦ exp (y ^ 2)) (exp (y ^ 2) * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).exp
    have h := (((hasDerivAt_pow 5 y).const_mul (2 / 5 : ℝ)).sub
      (((hasDerivAt_id' y).mul (hE.const_mul 2).sin).div_const 2)).sub
      ((hasDerivAt_id' y).const_mul (3 / 2 : ℝ))
    convert h using 1
    simp only [G']
    push_cast
    ring
  have hbound (b : ℝ) (hb : 0 ≤ b) :
      G b - G 0 ≤ ∫ y in Ioi 0, |exp (-y ^ 2) * oscillation y| := by
    refine (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
      (fun y _ ↦ (hG y).continuousAt.continuousWithinAt) (fun y _ ↦ (hG y).hasDerivWithinAt)
      ((integrableOn_Icc_iff_integrableOn_Ioc).2
        (IntegrableOn.mono_set hint.abs Ioc_subset_Ioi_self))
      fun y _ ↦ le_abs_exp_neg_sq_mul_oscillation y).trans ?_
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hint.abs (.of_forall fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ hy ↦ Ioc_subset_Ioi_self hy)
  -- `G b ≥ b - C` for large `b`, which contradicts the bound.
  set I := ∫ y in Ioi 0, |exp (-y ^ 2) * oscillation y|
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  have h := hbound (I + 3) (by linarith)
  have hs : (I + 3) * sin (2 * exp ((I + 3) ^ 2)) ≤ I + 3 :=
    mul_le_of_le_one_right (by linarith) (sin_le_one _)
  have h5 : 81 * (I + 3) ≤ (I + 3) ^ 5 := by
    have : (3 : ℝ) ^ 4 ≤ (I + 3) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  simp only [G] at h
  norm_num at h
  linarith

/-- A Gaussian law of variance at least `1 / 2` does not integrate `L (sin (e^(y²)))`. -/
private theorem not_integrable_oscillation (m : ℝ) {v : ℝ≥0} (hv : 1 / 2 ≤ (v : ℝ)) :
    ¬Integrable oscillation (gaussianReal m v) := by
  -- By symmetry the mean may be taken nonnegative.
  wlog hm : 0 ≤ m generalizing m
  · intro h
    refine this (-m) (by linarith) ?_
    rw [← gaussianReal_map_neg, integrable_map_measure (by unfold oscillation; fun_prop)
      (by fun_prop)]
    exact h.congr (.of_forall fun y ↦ by simp [oscillation])
  intro h
  have hv0 : v ≠ 0 := fun h0 ↦ by norm_num [h0] at hv
  rw [gaussianReal_of_var_ne_zero m hv0, gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  refine not_integrableOn_exp_neg_sq_mul_oscillation ?_
  -- On `[0, ∞)` the density is at least a positive multiple of `e^(-y²)`.
  set c := (√(2 * π * v))⁻¹ * exp (-m ^ 2 / (2 * v))
  have hc : 0 < c := by positivity
  refine (h.integrableOn.norm.const_mul c⁻¹).mono' (by unfold oscillation; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hdens : c * exp (-y ^ 2) ≤ gaussianPDFReal m v y := by
    rw [gaussianPDFReal, mul_assoc, ← exp_add]
    gcongr
    rw [← sub_nonneg]
    have : -(y - m) ^ 2 / (2 * v) - (-m ^ 2 / (2 * v) + -y ^ 2) =
        (2 * (m * y) + y ^ 2 * (2 * v - 1)) / (2 * v) := by
      field_simp
      ring
    rw [this]
    have := mul_nonneg hm (le_of_lt hy)
    have := mul_nonneg (sq_nonneg y) (show (0 : ℝ) ≤ 2 * v - 1 by linarith)
    positivity
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m v y),
    Real.norm_of_nonneg (gaussianPDFReal_nonneg m v y), ← mul_assoc]
  gcongr
  rwa [inv_mul_eq_div, le_div_iff₀' hc]

/-- From time `(log 2) / 2` on, `P_t (L f)` is the junk value `0` for `f = sin (e^((x i)²))`. -/
private theorem ouSemigroup_ouGenerator_sin_exp_sq {t : ℝ} (ht : log 2 / 2 ≤ t) (i : ι)
    (x : EuclideanSpace ℝ ι) :
    ouSemigroup t (ouGenerator fun y ↦ sin (exp (y i ^ 2))) x = 0 := by
  have hexp : exp (-2 * t) ≤ 1 / 2 := by
    rw [← log_le_log_iff (exp_pos _) (by norm_num), log_exp, one_div, log_inv]
    linarith
  rw [ouSemigroup_def, funext (ouGenerator_sin_exp_sq i)]
  refine integral_undef fun hint ↦ not_integrable_oscillation (exp (-t) * x i)
    (v := (1 - exp (-2 * t)).toNNReal) (by rw [coe_toNNReal _ (by linarith)]; linarith) ?_
  exact ((hasLaw_eval_ouKernel t x i).integrable_comp_iff
    (by unfold oscillation; fun_prop)).1 hint

/-- **The growth condition is needed in the backward equation.** The bounded smooth function
`sin (e^((x i)²))` violates it: its image under the generator is not integrable against the
kernels at times `t ≥ (log 2) / 2`. -/
theorem not_forall_hasDerivWithinAt_ouSemigroup_sin_exp_sq (i : ι) :
    ¬∀ (x : EuclideanSpace ℝ ι) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun s ↦ ouSemigroup s (fun y ↦ sin (exp (y i ^ 2))) x)
        (ouSemigroup t (ouGenerator fun y ↦ sin (exp (y i ^ 2))) x) (Ici 0) t := by
  classical
  intro h
  set f : EuclideanSpace ℝ ι → ℝ := fun y ↦ sin (exp (y i ^ 2)) with hf
  have hfc : Continuous f := by fun_prop
  have hfm : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    .of_bound hfc.aestronglyMeasurable 1 (.of_forall fun y ↦ abs_sin_le_one _)
  set T := log 2 / 2
  have hT0 : 0 < T := by positivity
  -- From time `T` on the right side of the backward equation vanishes, so `P_s f` does not depend
  -- on `s ≥ T`, and `P_T (P_T f) = P_T f`.
  have hconst : ouSemigroup T (ouSemigroup T f) = ouSemigroup T f := by
    ext x
    rw [ouSemigroup_ouSemigroup hT0.le hT0.le
      (.of_bound hfc.aestronglyMeasurable 1 (.of_forall fun y ↦ abs_sin_le_one _))]
    refine constant_of_has_deriv_right_zero (f := fun s ↦ ouSemigroup s f x) (a := T) (b := T + T)
      (fun s hs ↦ ((h x s (hT0.le.trans hs.1)).continuousWithinAt).mono
        fun r hr ↦ hT0.le.trans hr.1) (fun s hs ↦ ?_) (T + T) ⟨by linarith, le_rfl⟩
    have hs0 : 0 ≤ s := hT0.le.trans hs.1
    have := h x s hs0
    rw [ouSemigroup_ouGenerator_sin_exp_sq hs.1] at this
    exact this.mono (Ici_subset_Ici.2 hs0)
  -- By the decay of variance, `P_T f` and then `f` have variance zero, so `f` is constant.
  have hvar := variance_ouSemigroup_le hT0.le (memLp_ouSemigroup hT0.le one_le_two hfm)
  rw [hconst] at hvar
  have hlt : exp (-2 * T) < 1 := exp_lt_one_iff.2 (by linarith)
  have hv0 : variance f (stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
    (variance_ouSemigroup_eq_zero_iff hT0.le hfm).1 (by
      nlinarith [variance_nonneg (ouSemigroup T f) (stdGaussian (EuclideanSpace ℝ ι))])
  have hfconst := (Continuous.ae_eq_iff_eq (stdGaussian (EuclideanSpace ℝ ι)) hfc
    continuous_const).1 (ae_eq_integral_of_variance_eq_zero hfm hv0)
  -- But `f` takes different values where `e^((x i)²)` is `π` and `3π / 2`.
  have hval {a : ℝ} (ha : 1 ≤ a) : f (EuclideanSpace.single i √(log a)) = sin a := by
    simp [hf, sq_sqrt (log_nonneg ha), exp_log (zero_lt_one.trans_le ha)]
  have hπ := (congrFun hfconst (EuclideanSpace.single i √(log π))).trans
    (congrFun hfconst (EuclideanSpace.single i √(log (π / 2 + π)))).symm
  rw [hval (by linarith [pi_gt_three]), hval (by linarith [pi_gt_three]), sin_add_pi] at hπ
  simp at hπ

end TauCeti.Probability
