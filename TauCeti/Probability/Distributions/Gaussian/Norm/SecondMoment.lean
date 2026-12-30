/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Group.Seminorm
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.Normed.Operator.Rotation.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Norm.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Moments.ExpSquare
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Moments of a Gaussian seminorm in terms of its second moment

Let `μ` be a centred Gaussian measure on a separable real Banach space and let `p` be a continuous
seminorm, with second moment `v = ∫ p ^ 2 ∂μ`. Among all such pairs with a given `v`, the even
moments and the exponential square moments of `p` are largest for the absolute value of a centred
real Gaussian variable of variance `v`:

`∫ p ^ (2k) ∂μ ≤ (2k - 1)‼ v ^ k` and `∫ exp (δ p ^ 2) ∂μ ≤ (1 - 2 δ v) ^ (-1/2)`

for `0 ≤ δ` with `2 δ v < 1`. The constants depend neither on the dimension nor on the seminorm.

## Main results

* `ProbabilityTheory.IsGaussian.integral_seminorm_pow_add_two_le`: the recursion
  `∫ p ^ (m + 2) ∂μ ≤ (m + 1) * (∫ p ^ 2 ∂μ) * ∫ p ^ m ∂μ`.
* `ProbabilityTheory.IsGaussian.integral_seminorm_pow_two_mul_le`,
  `ProbabilityTheory.IsGaussian.eLpNorm_seminorm_two_mul_pow_le`: the sharp bound for the even
  moments, for integrals and for `eLpNorm`.
* `ProbabilityTheory.IsGaussian.integrable_exp_mul_seminorm_sq`,
  `ProbabilityTheory.IsGaussian.integral_exp_mul_seminorm_sq_le`: the sharp exponential square
  bound.

## Implementation notes

For independent `x` and `y` with law `μ`, consider
`Ψ θ = 𝔼 [p x ^ m * p (cos θ • x + sin θ • y) ^ 2]`, which interpolates between `∫ p ^ (m + 2) ∂μ`
at `θ = 0` and `(∫ p ^ m ∂μ) * ∫ p ^ 2 ∂μ` at `θ = π / 2`. The law of `(x, y)` is invariant under
rotations, so an increment of the angle can be moved to the first factor, and it is invariant under
`y ↦ -y`, so the integrand can be symmetrized. The convexity of `p` and the estimate
`|p (a + b) ^ 2 - p (a - b) ^ 2| ≤ 4 * p a * p b` then bound the slopes of `-Ψ` from `θ` to nearby
points on its right by a quantity tending to `2 m cos θ sin θ (∫ p ^ m ∂μ) (∫ p ^ 2 ∂μ)`. This is
the derivative at `θ` of the comparison function `m sin θ ^ 2 (∫ p ^ m ∂μ) (∫ p ^ 2 ∂μ)`, so `Ψ`
decreases over `[0, π / 2]` by at most `m (∫ p ^ m ∂μ) (∫ p ^ 2 ∂μ)`, which is the recursion.
Neither `p` nor `Ψ` need be differentiable. The exponential bound follows by comparing the
exponential series term by term with that of a real Gaussian variable of variance `v`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24, proves an exponential square bound with a constant
  that is not optimal.
-/

public section

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Pointwise estimates for seminorms -/

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)

/-- The increment of the powers of a seminorm between the two rotations by the angles `±h`. -/
private theorem abs_seminorm_sub_pow_sub_add_pow_le (m : ℕ) (x y : V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    |p (cos h • x - sin h • y) ^ (m + 1) - p (cos h • x + sin h • y) ^ (m + 1)| ≤
      2 * (m + 1) * h * (p y * (p x + h * p y) ^ m) := by
  have hs0 : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [two_le_pi])
  have hs : sin h ≤ h := sin_le h0
  have hc0 : 0 ≤ cos h := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hsum : p (cos h • x) + p (sin h • y) ≤ p x + h * p y := by
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hc0, Real.norm_of_nonneg hs0]
    gcongr
    exact mul_le_of_le_one_left (apply_nonneg p x) (cos_le_one h)
  have hdiff : |p (cos h • x - sin h • y) - p (cos h • x + sin h • y)| ≤ 2 * h * p y := by
    refine (abs_sub_map_le_sub p _ _).trans ?_
    rw [show cos h • x - sin h • y - (cos h • x + sin h • y) = (-(2 * sin h)) • y by module,
      map_smul_eq_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hmax : max |p (cos h • x - sin h • y)| |p (cos h • x + sin h • y)| ≤ p x + h * p y := by
    rw [abs_of_nonneg (apply_nonneg p _), abs_of_nonneg (apply_nonneg p _)]
    exact max_le ((map_sub_le_add p _ _).trans hsum) ((map_add_le_add p _ _).trans hsum)
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  rw [Nat.add_sub_cancel]
  push_cast
  calc _ ≤ 2 * h * p y * (m + 1) * (p x + h * p y) ^ m := by gcongr
    _ = _ := by ring

/-- The pointwise estimate behind the bound for the slopes of `rotMoment`: moving the angle by `h`
in the first factor of the symmetrized integrand decreases it by at most a quadratic term in `h`
and a linear term. -/
private theorem seminorm_rotation_increment_le (m : ℕ) (x y : V) {c s h : ℝ} (hc : 0 ≤ c)
    (hs : 0 ≤ s) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    p x ^ (m + 1) * (p (c • x + s • y) ^ 2 + p (c • x - s • y) ^ 2) -
        (p (cos h • x - sin h • y) ^ (m + 1) * p (c • x + s • y) ^ 2 +
          p (cos h • x + sin h • y) ^ (m + 1) * p (c • x - s • y) ^ 2) ≤
      (m + 1) * h ^ 2 / 2 * (p x ^ (m + 1) * (p (c • x + s • y) ^ 2 + p (c • x - s • y) ^ 2)) +
        4 * (m + 1) * h * c * s * ((p x + h * p y) ^ m * p x * p y ^ 2) := by
  have hcos : 0 ≤ cos h := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hg := TauCeti.abs_map_add_sq_sub_map_sub_sq_le p (c • x) (s • y)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hs] at hg
  have hf := abs_seminorm_sub_pow_sub_add_pow_le p m x y h0 h1
  have hprod := mul_le_mul hf hg (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hprod
  have hsum : 2 * ((1 - (m + 1) * h ^ 2 / 2) * p x ^ (m + 1)) ≤
      p (cos h • x - sin h • y) ^ (m + 1) + p (cos h • x + sin h • y) ^ (m + 1) := by
    have hmid := p.two_mul_pow_le_pow_sub_add_pow_add (m + 1) (cos h • x) (sin h • y)
    rw [map_smul_eq_mul, Real.norm_of_nonneg hcos, mul_pow] at hmid
    refine le_trans ?_ hmid
    gcongr
    -- Bernoulli's inequality for `cos h ≥ 1 - h ^ 2 / 2`.
    have hsq : h ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    calc 1 - (m + 1) * h ^ 2 / 2 = 1 + (m + 1 : ℕ) * (-(h ^ 2 / 2)) := by push_cast; ring
      _ ≤ (1 + -(h ^ 2 / 2)) ^ (m + 1) := one_add_mul_le_pow (by linarith) (m + 1)
      _ ≤ cos h ^ (m + 1) := pow_le_pow_left₀ (by linarith)
          (by linarith [one_sub_sq_div_two_le_cos (x := h)]) (m + 1)
  have hmul := mul_le_mul_of_nonneg_right hsum
    (add_nonneg (sq_nonneg (p (c • x + s • y))) (sq_nonneg (p (c • x - s • y))))
  linarith [neg_le_of_abs_le hprod]

private theorem abs_pow_mul_sq_le (m : ℕ) (x y : V) {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |p (a • x + b • y) ^ (m + 1) * p (c • x + d • y) ^ 2| ≤ (p x + p y) ^ (m + 3) := by
  rw [abs_of_nonneg (by positivity), show m + 3 = m + 1 + 2 by ring, pow_add _ (m + 1)]
  gcongr
  · exact p.apply_smul_add_smul_le ha hb x y
  · exact p.apply_smul_add_smul_le hc hd x y

private theorem abs_errMoment_integrand_le (m : ℕ) (z : V × V) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    |(p z.1 + h * p z.2) ^ m * p z.1 * p z.2 ^ 2| ≤ (p z.1 + p z.2) ^ (m + 3) := by
  have hx := apply_nonneg p z.1
  have hy := apply_nonneg p z.2
  rw [abs_of_nonneg (by positivity)]
  calc (p z.1 + h * p z.2) ^ m * p z.1 * p z.2 ^ 2
      ≤ (p z.1 + p z.2) ^ m * (p z.1 + p z.2) * (p z.1 + p z.2) ^ 2 := by
        gcongr
        · exact mul_le_of_le_one_left hy h1
        · exact le_add_of_nonneg_right hy
        · exact le_add_of_nonneg_left hx
    _ = (p z.1 + p z.2) ^ (m + 3) := by ring

end Pointwise

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E}

private theorem integrable_prod_of_abs_le (hp : Continuous p) {G : E × E → ℝ} (hG : Continuous G)
    (k : ℕ) (h : ∀ z, |G z| ≤ (p z.1 + p z.2) ^ k) : Integrable G (μ.prod μ) := by
  have hk : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
  have := (((memLp_seminorm μ hp hk).comp_fst μ).add
    ((memLp_seminorm μ hp hk).comp_snd μ)).integrable_norm_pow'
  refine this.mono' hG.aestronglyMeasurable (.of_forall fun z ↦ (h z).trans (le_of_eq ?_))
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]

variable (μ p) in
/-- The mixed moment `𝔼 [p x ^ (m + 1) * p (cos θ • x + sin θ • y) ^ 2]` of independent `x` and `y`
with law `μ`. -/
private noncomputable def rotMoment (m : ℕ) (θ : ℝ) : ℝ :=
  ∫ z, p z.1 ^ (m + 1) * p (cos θ • z.1 + sin θ • z.2) ^ 2 ∂μ.prod μ

variable (μ p) in
/-- The mixed moment `𝔼 [(p x + h * p y) ^ m * p x * p y ^ 2]` of independent `x` and `y` with law
`μ`, which bounds the decrease of `rotMoment` under a small increment of the angle. -/
private noncomputable def errMoment (m : ℕ) (h : ℝ) : ℝ :=
  ∫ z, (p z.1 + h * p z.2) ^ m * p z.1 * p z.2 ^ 2 ∂μ.prod μ

private theorem integrable_pow_mul_sq (hp : Continuous p) (m : ℕ) {a b c d : ℝ} (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    Integrable (fun z : E × E ↦ p (a • z.1 + b • z.2) ^ (m + 1) * p (c • z.1 + d • z.2) ^ 2)
      (μ.prod μ) :=
  integrable_prod_of_abs_le hp (by fun_prop) (m + 3)
    fun z ↦ abs_pow_mul_sq_le p m z.1 z.2 ha hb hc hd

private theorem continuous_rotMoment (hp : Continuous p) (m : ℕ) :
    Continuous (rotMoment μ p m) := by
  refine continuous_of_dominated (bound := fun z ↦ (p z.1 + p z.2) ^ (m + 3))
    (fun θ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun θ ↦ .of_forall fun z ↦ ?_)
    (integrable_prod_of_abs_le hp (by fun_prop) (m + 3) fun z ↦ (abs_of_nonneg (by positivity)).le)
    (.of_forall fun z ↦ by fun_prop)
  simpa using abs_pow_mul_sq_le p m z.1 z.2 (a := 1) (b := 0) (by simp) (by simp)
    (abs_cos_le_one θ) (abs_sin_le_one θ)

/-- By rotation invariance, an increment of the angle can be moved to the first factor. -/
private theorem rotMoment_add (hμ : μ[id] = 0) (hp : Continuous p) (m : ℕ) (θ h : ℝ) :
    rotMoment μ p m (θ + h) = ∫ z, p (cos h • z.1 - sin h • z.2) ^ (m + 1) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2 ∂μ.prod μ := by
  conv_lhs => rw [rotMoment, ← map_rotation_eq_self hμ (-h)]
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- The rotations by `-h` and `θ + h` compose to the rotation by `θ`.
  have hrot := congrArg Prod.fst
    (DFunLike.congr_fun (ContinuousLinearMap.rotation_comp_rotation (θ + h) (-h)) z)
  rw [add_neg_cancel_right] at hrot
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.rotation_apply, cos_neg, sin_neg,
    neg_neg, neg_smul, ← sub_eq_add_neg] at hrot ⊢
  rw [hrot]

private theorem rotMoment_sub_rotMoment_le (hμ : μ[id] = 0) (hp : Continuous p) (m : ℕ)
    {θ h : ℝ} (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    rotMoment μ p m θ - rotMoment μ p m (θ + h) ≤
      ((m + 1) * h / 2 * rotMoment μ p m θ +
        2 * (m + 1) * cos θ * sin θ * errMoment μ p m h) * h := by
  have : μ.IsNegInvariant := ⟨map_neg_eq_self μ hμ⟩
  -- The integrand of `rotMoment` at `θ + t`, after moving `t` to the first factor.
  let G (t : ℝ) (z : E × E) : ℝ :=
    p (cos t • z.1 - sin t • z.2) ^ (m + 1) * p (cos θ • z.1 + sin θ • z.2) ^ 2
  have hG (t : ℝ) : Integrable (G t) (μ.prod μ) := by
    simpa only [G, neg_smul, ← sub_eq_add_neg] using integrable_pow_mul_sq (μ := μ) hp m
      (abs_cos_le_one t) ((abs_neg _).trans_le (abs_sin_le_one t)) (abs_cos_le_one θ)
      (abs_sin_le_one θ)
  have hS (t : ℝ) : Integrable (fun z ↦ G t z + G t (z.1, -z.2)) (μ.prod μ) :=
    (hG t).add (hG t).comp_neg_snd
  have hSint (t : ℝ) :
      ∫ z, (G t z + G t (z.1, -z.2)) ∂μ.prod μ = 2 * rotMoment μ p m (θ + t) := by
    rw [integral_add_comp_neg_snd (hG t), rotMoment_add hμ hp, smul_eq_mul]
  have hR : Integrable (fun z : E × E ↦ (p z.1 + h * p z.2) ^ m * p z.1 * p z.2 ^ 2)
      (μ.prod μ) :=
    integrable_prod_of_abs_le hp (by fun_prop) (m + 3)
      fun z ↦ abs_errMoment_integrand_le p m z h0 h1
  have key := integral_mono ((hS 0).sub (hS h)) (((hS 0).const_mul ((m + 1) * h ^ 2 / 2)).add
    (hR.const_mul (4 * (m + 1) * h * cos θ * sin θ))) fun z ↦ by
      have := seminorm_rotation_increment_le p m z.1 z.2 hc hs h0 h1
      simp only [G, Pi.sub_apply, Pi.add_apply, cos_zero, sin_zero, one_smul, zero_smul, sub_zero,
        add_zero, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      linarith
  -- Expand the two integrals, then substitute the moments.
  simp only [integral_sub' (hS 0) (hS h), integral_add' ((hS 0).const_mul _) (hR.const_mul _),
    integral_const_mul] at key
  simp only [hSint, add_zero] at key
  rw [← errMoment] at key
  linarith

private theorem tendsto_errMoment (hp : Continuous p) (m : ℕ) :
    Tendsto (errMoment μ p m) (𝓝[≥] 0)
      (𝓝 ((∫ x, p x ^ (m + 1) ∂μ) * ∫ x, p x ^ 2 ∂μ)) := by
  rw [← integral_prod_mul (fun x ↦ p x ^ (m + 1)) fun y ↦ p y ^ 2]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (p z.1 + p z.2) ^ (m + 3))
    (.of_forall fun h ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (integrable_prod_of_abs_le hp (by fun_prop) (m + 3) fun z ↦ (abs_of_nonneg (by positivity)).le)
    (.of_forall fun z ↦ ?_)
  · filter_upwards [Icc_mem_nhdsGE zero_lt_one] with h hh
    exact .of_forall fun z ↦ abs_errMoment_integrand_le p m z hh.1 hh.2
  · have hcont : Continuous fun h : ℝ ↦ (p z.1 + h * p z.2) ^ m * p z.1 * p z.2 ^ 2 := by
      fun_prop
    simpa [pow_succ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The total decrease of `rotMoment` as the angle grows from `0` to `π / 2`. -/
private theorem rotMoment_zero_sub_le (hμ : μ[id] = 0) (hp : Continuous p) (m : ℕ) :
    rotMoment μ p m 0 - rotMoment μ p m (π / 2) ≤
      (m + 1) * ((∫ x, p x ^ (m + 1) ∂μ) * ∫ x, p x ^ 2 ∂μ) := by
  set K := (∫ x, p x ^ (m + 1) ∂μ) * ∫ x, p x ^ 2 ∂μ
  have hB (θ : ℝ) : HasDerivAt (fun θ ↦ -rotMoment μ p m 0 + (m + 1) * K * sin θ ^ 2)
      (2 * (m + 1) * cos θ * sin θ * K) θ := by
    refine ((((hasDerivAt_sin θ).pow 2).const_mul ((m + 1) * K)).const_add _).congr_deriv ?_
    push_cast
    ring
  have hfence := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun θ ↦ -rotMoment μ p m θ) (a := 0) (b := π / 2)
    (continuous_rotMoment hp m).neg.continuousOn (by simp)
    (fun θ _ ↦ (hB θ).continuousAt.continuousWithinAt) (fun θ _ ↦ (hB θ).hasDerivWithinAt)
    (fun θ hθ r hr ↦ ?_) (right_mem_Icc.2 (by positivity))
  · simp only [sin_pi_div_two, one_pow, mul_one] at hfence
    linarith
  -- The slopes to the right of `θ` are bounded by a function tending to the prescribed derivative.
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hsub : Tendsto (fun z ↦ z - θ) (𝓝[>] θ) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right θ).tendsto' θ 0 (sub_self θ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using (sub_pos.2 (mem_Ioi.1 hz)).le
  have hlim : Tendsto (fun z ↦ (m + 1) * (z - θ) / 2 * rotMoment μ p m θ +
      2 * (m + 1) * cos θ * sin θ * errMoment μ p m (z - θ)) (𝓝[>] θ)
      (𝓝 (2 * (m + 1) * cos θ * sin θ * K)) := by
    have h0 := tendsto_nhds_of_tendsto_nhdsWithin hsub
    simpa using (((h0.const_mul ((m : ℝ) + 1)).div_const 2).mul_const (rotMoment μ p m θ)).add
      (((tendsto_errMoment (μ := μ) hp m).comp hsub).const_mul (2 * (m + 1) * cos θ * sin θ))
  refine Eventually.frequently ?_
  filter_upwards [hlim.eventually_lt_const hr, Ioc_mem_nhdsGT (lt_add_one θ)] with z hz hzθ
  refine lt_of_le_of_lt ?_ hz
  have h := rotMoment_sub_rotMoment_le hμ hp m hc hs (sub_pos.2 hzθ.1).le
    (by linarith [hzθ.2] : z - θ ≤ 1)
  rw [add_sub_cancel] at h
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hzθ.1)]
  linarith

/-- **Moment recursion for a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm. Then
`∫ p ^ (m + 2) ∂μ ≤ (m + 1) * (∫ p ^ 2 ∂μ) * ∫ p ^ m ∂μ` for every natural number `m`. Equality
holds for the absolute value on the real line. -/
theorem integral_seminorm_pow_add_two_le (hμ : μ[id] = 0) (hp : Continuous p) (m : ℕ) :
    ∫ x, p x ^ (m + 2) ∂μ ≤ (m + 1) * (∫ x, p x ^ 2 ∂μ) * ∫ x, p x ^ m ∂μ := by
  cases m with
  | zero => simp
  | succ m =>
    have h0 : rotMoment μ p m 0 = ∫ x, p x ^ (m + 1 + 2) ∂μ := by
      have := integral_fun_fst (μ := μ) (ν := μ) fun x ↦ p x ^ (m + 1 + 2)
      simpa [rotMoment, ← pow_add] using this
    have h1 : rotMoment μ p m (π / 2) = (∫ x, p x ^ (m + 1) ∂μ) * ∫ x, p x ^ 2 ∂μ := by
      simpa [rotMoment] using integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ p x ^ (m + 1))
        fun y ↦ p y ^ 2
    have h := rotMoment_zero_sub_le hμ hp m
    rw [h0, h1] at h
    push_cast
    linarith

/-- **Sharp even moments of a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm. Then
`∫ p ^ (2k) ∂μ ≤ (2k - 1)‼ * (∫ p ^ 2 ∂μ) ^ k` for every natural number `k`: the even moments of
`p` are at most those of a centred real Gaussian variable with the same second moment. -/
theorem integral_seminorm_pow_two_mul_le (hμ : μ[id] = 0) (hp : Continuous p) (k : ℕ) :
    ∫ x, p x ^ (2 * k) ∂μ ≤ (2 * k - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ k := by
  have : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  induction k with
  | zero => simp
  | succ k ih =>
    calc ∫ x, p x ^ (2 * k + 2) ∂μ
        ≤ ((2 * k : ℕ) + 1) * (∫ x, p x ^ 2 ∂μ) * ∫ x, p x ^ (2 * k) ∂μ :=
          integral_seminorm_pow_add_two_le hμ hp (2 * k)
      _ ≤ ((2 * k : ℕ) + 1) * (∫ x, p x ^ 2 ∂μ) *
          ((2 * k - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ k) := by gcongr
      _ = (2 * (k + 1) - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ (k + 1) := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]
          push_cast
          ring

private theorem lintegral_enorm_seminorm_pow (hp : Continuous p) (n : ℕ) :
    ∫⁻ x, ‖p x‖ₑ ^ n ∂μ = ENNReal.ofReal (∫ x, p x ^ n ∂μ) := by
  simpa only [Real.norm_of_nonneg (apply_nonneg p _)] using
    (memLp_seminorm μ hp (ENNReal.natCast_ne_top n)).integrable_norm_pow'
      |>.lintegral_enorm_pow_eq_ofReal_integral

/-- The sharp even moments of a Gaussian seminorm, in terms of `eLpNorm`. For a centred Gaussian
measure on a separable real Banach space and a continuous seminorm `p`, the `2k`-th power of the
`L^(2k)` norm of `p` is at most `(2k - 1)‼` times the `2k`-th power of its `L²` norm. -/
theorem eLpNorm_seminorm_two_mul_pow_le (hμ : μ[id] = 0) (hp : Continuous p) (k : ℕ) :
    eLpNorm p (2 * k : ℕ) μ ^ (2 * k) ≤ (2 * k - 1 : ℕ)‼ * eLpNorm p 2 μ ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hnorm {n : ℕ} (hn : n ≠ 0) : eLpNorm p n μ ^ n = ENNReal.ofReal (∫ x, p x ^ n ∂μ) := by
    rw [← TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn hp.aestronglyMeasurable,
      lintegral_enorm_seminorm_pow hp]
  have h2k : eLpNorm p 2 μ ^ (2 * k) = ENNReal.ofReal ((∫ x, p x ^ 2 ∂μ) ^ k) := by
    have h2 : eLpNorm p 2 μ ^ 2 = ENNReal.ofReal (∫ x, p x ^ 2 ∂μ) := by
      simpa only [Nat.cast_ofNat] using hnorm two_ne_zero
    rw [pow_mul, h2, ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm (by positivity), h2k, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_seminorm_pow_two_mul_le hμ hp k)

private theorem lintegral_ofReal_exp_mul_seminorm_sq_le (hμ : μ[id] = 0) (hp : Continuous p)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) :
    ∫⁻ x, ENNReal.ofReal (exp (δ * p x ^ 2)) ∂μ ≤
      ENNReal.ofReal (√(1 - 2 * δ * ∫ x, p x ^ 2 ∂μ))⁻¹ := by
  -- Compare the even moments with those of a real Gaussian variable of variance `v`.
  set v : NNReal := ⟨∫ x, p x ^ 2 ∂μ, integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hv : ∫ x, p x ^ 2 ∂μ = v := rfl
  rw [hv] at hsmall ⊢
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) := .id
  have hmom (k : ℕ) : ∫⁻ x, ‖p x‖ₑ ^ (2 * k) ∂μ ≤
      ∫⁻ y, ‖(id y : ℝ)‖ₑ ^ (2 * k) ∂gaussianReal 0 v := by
    have hg := lintegral_enorm_seminorm_pow (μ := gaussianReal 0 v) (p := normSeminorm ℝ ℝ)
      continuous_norm (2 * k)
    have hk := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
    simp only [coe_normSeminorm, eNorm_norm] at hg
    simp only [Real.norm_eq_abs, pow_abs_two_mul] at hg
    simp only [sub_zero] at hk
    simp only [id_eq]
    rw [hg, hk, lintegral_enorm_seminorm_pow hp, ← hv]
    exact ENNReal.ofReal_le_ofReal
      ((integral_seminorm_pow_two_mul_le hμ hp k).trans_eq (mul_comm _ _))
  have hle := AEMeasurable.lintegral_ofReal_exp_mul_norm_sq_mono
    hp.measurable.eNorm.aemeasurable measurable_id.eNorm.aemeasurable hδ hmom
  simp only [Real.norm_eq_abs, sq_abs] at hle
  refine hle.trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hid.integrable_exp_mul_sq_gaussianReal_iff δ).2 hsmall)
    (.of_forall fun _ ↦ (exp_pos _).le), hid.integral_exp_mul_sq_gaussianReal δ]

/-- **Exponential square integrability of a Gaussian seminorm.** Let `μ` be a centred Gaussian
measure on a separable real Banach space and `p` a continuous seminorm. Then `exp (δ * p ^ 2)` is
integrable for every real `δ` with `2 * δ * ∫ p ^ 2 ∂μ < 1`. -/
theorem integrable_exp_mul_seminorm_sq (hμ : μ[id] = 0) (hp : Continuous p) {δ : ℝ}
    (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) : Integrable (fun x ↦ exp (δ * p x ^ 2)) μ := by
  rcases le_or_gt 0 δ with hδ | hδ
  · refine ⟨Continuous.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2 ?_⟩
    exact (lintegral_ofReal_exp_mul_seminorm_sq_le hμ hp hδ hsmall).trans_lt ENNReal.ofReal_lt_top
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le (Continuous.aemeasurable (by fun_prop))
      (.of_forall fun _ ↦ sq_nonneg _)

/-- **Sharp exponential square bound for a Gaussian seminorm.** Let `μ` be a centred Gaussian
measure on a separable real Banach space and `p` a continuous seminorm with second moment
`v = ∫ p ^ 2 ∂μ`. Then `∫ exp (δ * p ^ 2) ∂μ ≤ (1 - 2 * δ * v) ^ (-1/2)` for every `0 ≤ δ` with
`2 * δ * v < 1`. Equality holds for the absolute value on the real line. -/
theorem integral_exp_mul_seminorm_sq_le (hμ : μ[id] = 0) (hp : Continuous p) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) :
    ∫ x, exp (δ * p x ^ 2) ∂μ ≤ (√(1 - 2 * δ * ∫ x, p x ^ 2 ∂μ))⁻¹ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_seminorm_sq hμ hp hsmall)
      (.of_forall fun _ ↦ (exp_pos _).le)]
  exact lintegral_ofReal_exp_mul_seminorm_sq_le hμ hp hδ hsmall

end ProbabilityTheory.IsGaussian
