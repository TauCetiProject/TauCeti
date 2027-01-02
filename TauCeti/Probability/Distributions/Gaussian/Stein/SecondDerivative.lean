/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.PositivePart
import TauCeti.Probability.Cdf
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# The second derivative of the Stein solution

Let `γ = gaussianReal 0 1`, `Φ = cdf γ` and `φ = gaussianPDFReal 0 1`, and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. This file shows that the derivative of `f_h` is `2K`-Lipschitz
when `h` is `K`-Lipschitz, the regularity of the Stein solution that Taylor expansions in
Stein's method use.

Where `h` is differentiable, differentiating the Stein equation gives
`f_h''(w) - h′(w) = (1 + w²) f_h(w) + w (h(w) - ∫ h dγ)`. Writing `f_h(w)` and `h(w) - ∫ h dγ`
through the increments `h(w) - h(t)` on either side of `w`, the coefficients have signs given by
the lower Mills ratio bound `w φ(w) ≤ (1 + w²) (1 - Φ(w))` and its reflection, so the right side
is nonpositive whenever `h` is monotone, with no differentiability needed. Integrated, this says
that `w ↦ w f_h(w)` is antitone for monotone `h`. If the slopes of `h` lie in `[a, b]`, applying
this to `h(x) - a x` and `b x - h(x)`, whose Stein solutions are `f_h + a` and `-(f_h + b)`,
bounds the increments of `f_h′ = w f_h + h - ∫ h dγ` by `(b - a)` times those of `w`.

The constant `2K` cannot be lowered, as Daly remarks on p. 577. Here this is shown with the
following family of test functions. For `h(x) = K |x - a|` the slopes of `h` jump from `-K` to
`K` at `a`, and left of `a` the Stein solution is explicit: with `g(x) = (x - a)⁺`,
`f_h′(w) = -2K E (Z - a)⁺ (1 + w Φ(w)/φ(w))` for `w ≤ a`. Its left derivative at `a` has absolute
value `2K (1 - a R(a)) (a φ(a) + (1 + a²) Φ(a))`, where `R = (1 - Φ)/φ` is the Mills ratio. By the
rational Mills ratio bound `1 - a R(a) > 1/(a² + 3)` it is at least
`2K (1 + a²) Φ(a)/(a² + 3)`, which tends to `2K` as `a → ∞`.

## Main results

* `TauCeti.Probability.one_add_sq_mul_steinSolution_add_mul_nonpos`: for monotone `h`,
  `(1 + w²) f_h(w) + w (h(w) - ∫ h dγ) ≤ 0`.
* `TauCeti.Probability.antitone_mul_steinSolution`: for monotone `h`, `w ↦ w f_h(w)` is
  antitone.
* `TauCeti.Probability.abs_deriv_steinSolution_sub_le`: if `h(x) - a x` and `b x - h(x)` are
  monotone, then `|f_h′(y) - f_h′(x)| ≤ (b - a) |y - x|`.
* `TauCeti.Probability.lipschitzWith_deriv_steinSolution`: for `K`-Lipschitz `h`, `f_h′` is
  `2K`-Lipschitz.
* `TauCeti.Probability.two_mul_le_of_forall_lipschitzWith_deriv_steinSolution`,
  `TauCeti.Probability.isLeast_lipschitzWith_deriv_steinSolution`: the constant `2K` is optimal.

## References

* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.4, p. 16.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, Theorem 1.1, Lemmas 2.1 and 2.2, and the sharpness remark on p. 577.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Lemma 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace TauCeti.Probability

/-- For a monotone test function `h` integrable against `γ`,
`(1 + w²) f_h(w) + w (h(w) - ∫ h dγ) ≤ 0` at every `w`. If `h` is differentiable, the left
side is `f_h''(w) - h′(w)`, so this says `f_h'' ≤ h′`. -/
theorem one_add_sq_mul_steinSolution_add_mul_nonpos {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (hm : Monotone h) (w : ℝ) :
    (1 + w ^ 2) * steinSolution h w + w * (h w - ∫ x, h x ∂gaussianReal 0 1) ≤ 0 := by
  have hφ := gaussianPDFReal_pos 0 1 w one_ne_zero
  -- For monotone `h`, the increments `h w - h t` are nonnegative left of `w`, nonpositive right.
  have hL : 0 ≤ ∫ t in Iic w, h w - h t ∂gaussianReal 0 1 :=
    setIntegral_nonneg measurableSet_Iic fun t ht => sub_nonneg.2 (hm ht)
  have hR : ∫ t in Ioi w, h w - h t ∂gaussianReal 0 1 ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun t ht => sub_nonpos.2 (hm (le_of_lt ht))
  -- The lower Mills ratio bound on both sides of `w` signs the two coefficients.
  have hA := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf w
  have hB := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf (-w)
  rw [gaussianPDFReal_zero_neg, cdf_gaussianReal_zero_one_neg, neg_sq, sub_sub_cancel] at hB
  rw [show (1 + w ^ 2) * steinSolution h w + w * (h w - ∫ x, h x ∂gaussianReal 0 1) =
      steinSolution h w + w * (w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1) by ring,
    mul_steinSolution_add_sub_integral_eq_integral_sub hh, steinSolution_eq_integral_sub hh]
  set Φ := cdf (gaussianReal 0 1) w
  set φ := gaussianPDFReal 0 1 w
  set L := ∫ t in Iic w, h w - h t ∂gaussianReal 0 1
  set R := ∫ t in Ioi w, h w - h t ∂gaussianReal 0 1
  have key : (Φ * R - (1 - Φ) * L) / φ + w * ((1 - w * ((1 - Φ) / φ)) * L + (1 + w * (Φ / φ)) * R) =
      (R * ((1 + w ^ 2) * Φ + w * φ) + L * (w * φ - (1 + w ^ 2) * (1 - Φ))) / φ := by
    field_simp
    ring
  rw [key]
  refine div_nonpos_of_nonpos_of_nonneg (add_nonpos ?_ ?_) hφ.le
  · exact mul_nonpos_of_nonpos_of_nonneg hR (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos hL (by linarith)

/-- For a monotone test function `h` integrable against `γ`, the function `w ↦ w f_h(w)` is
antitone. -/
theorem antitone_mul_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hm : Monotone h) : Antitone fun w => w * steinSolution h w := by
  intro x y hxy
  have hI := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    (ContDiffOn.absolutelyContinuousOnInterval (f := fun u : ℝ => u) (by fun_prop))
    (absolutelyContinuousOnInterval_steinSolution hh x y)
  have hle : ∫ u in x..y, deriv (fun u : ℝ => u) u * steinSolution h u +
      u * deriv (steinSolution h) u ≤ 0 := by
    rw [intervalIntegral.integral_of_le hxy]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_steinSolution hh)] with u hu
    rw [deriv_id'', hu.deriv, Pi.zero_apply]
    linarith [one_add_sq_mul_steinSolution_add_mul_nonpos hh hm u]
  dsimp only
  linarith

/-- If the increments of `h` have slopes in `[a, b]`, that is, `x ↦ h(x) - a x` and
`x ↦ b x - h(x)` are monotone, then `|f_h′(y) - f_h′(x)| ≤ (b - a) |y - x|`. -/
theorem abs_deriv_steinSolution_sub_le {h : ℝ → ℝ} {a b : ℝ}
    (ha : Monotone fun x => h x - a * x) (hb : Monotone fun x => b * x - h x) (x y : ℝ) :
    |deriv (steinSolution h) y - deriv (steinSolution h) x| ≤ (b - a) * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this y x (le_of_not_ge hxy)
  have hLip := TauCeti.lipschitzWith_of_monotone_sub_mul ha hb
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hLip
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  -- `w ↦ w (f_h(w) + a)` and `w ↦ -w (f_h(w) + b)` are antitone.
  have hA := antitone_mul_steinSolution (h := fun x => h x - a * x) (hint.sub (hid.const_mul a))
    ha hxy
  have hneg : steinSolution (fun x => b * x - h x) = fun w => -(steinSolution h w + b) := by
    have he : (fun x => b * x - h x) = fun x => (-h) x - (-b) * x := by
      ext x
      simp only [Pi.neg_apply]
      ring
    rw [he, steinSolution_sub_mul_id hint.neg, ← neg_one_smul ℝ h, steinSolution_smul]
    ext w
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hB := antitone_mul_steinSolution (h := fun x => b * x - h x) ((hid.const_mul b).sub hint)
    hb hxy
  simp only [steinSolution_sub_mul_id hint, hneg] at hA hB
  have h₁ : h x - a * x ≤ h y - a * y := ha hxy
  have h₂ : b * x - h x ≤ b * y - h y := hb hxy
  rw [deriv_steinSolution hint hLip.continuous.continuousAt,
    deriv_steinSolution hint hLip.continuous.continuousAt, abs_of_nonneg (sub_nonneg.2 hxy),
    abs_le]
  constructor <;> linarith

/-- **The Lipschitz bound on the Stein derivative.** If `h` is `K`-Lipschitz, then `f_h′` is
`2K`-Lipschitz. See Ross, Lemma 2.5, and Daly, Theorem 1.1 with `k = 0`. -/
theorem lipschitzWith_deriv_steinSolution {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) :
    LipschitzWith (2 * K) (deriv (steinSolution h)) := by
  have ha : Monotone fun x => h x - (-(K : ℝ)) * x := by
    simpa only [neg_mul, sub_neg_eq_add] using hh.monotone_add_mul
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith [abs_deriv_steinSolution_sub_le ha hh.monotone_mul_sub x y]

/-- Left of `a`, the derivative of the Stein solution of `x ↦ (x - a)⁺` is
`-E (Z - a)⁺ (1 + w Φ(w)/φ(w))`, since the test function vanishes on `(-∞, w]`. -/
private theorem deriv_steinSolution_max_sub_of_le {a w : ℝ} (hw : w ≤ a) :
    deriv (steinSolution fun x => max (x - a) 0) w =
      -(∫ x, max (x - a) 0 ∂gaussianReal 0 1) *
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) := by
  have hL := lipschitzWith_max_sub_const_zero a
  have hint := IsGaussian.integrable_of_lipschitzWith (μ := gaussianReal 0 1) hL
  have hzero : ∫ t in Iic w, max (t - a) 0 ∂gaussianReal 0 1 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => max_eq_right (by linarith [mem_Iic.1 ht])
  rw [deriv_steinSolution hint hL.continuous.continuousAt, steinSolution_eq_div, hzero,
    ← cdf_eq_real, max_eq_right (by linarith)]
  ring

/-- If `w ↦ s f_g′(w)` is `C`-Lipschitz for `g(x) = (x - a)⁺`, then the negative of its left
derivative at `a`, `s E (Z - a)⁺ (a + (1 + a²) Φ(a)/φ(a))`, is at most `C`. -/
private theorem mul_le_of_lipschitzWith_deriv_steinSolution {a s : ℝ} {C : ℝ≥0}
    (hC : LipschitzWith C fun w => s * deriv (steinSolution fun x => max (x - a) 0) w) :
    s * (∫ x, max (x - a) 0 ∂gaussianReal 0 1) *
      (a + (1 + a ^ 2) * (cdf (gaussianReal 0 1) a / gaussianPDFReal 0 1 a)) ≤ C := by
  set c := ∫ x, max (x - a) 0 ∂gaussianReal 0 1
  set Z : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) x / gaussianPDFReal 0 1 x
  have hZd (w : ℝ) : HasDerivAt Z (1 + w * Z w) w := hasDerivAt_cdf_div_gaussianPDFReal w
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun w => (hZd w).continuousAt
  -- Near each `w < a` the function is `-s c (1 + w Z(w))`, whose derivative at `w` is
  -- `-s c (w + (1 + w²) Z(w))`; a `C`-Lipschitz function has derivatives at most `C`.
  have hbound : ∀ w < a, s * c * (w + (1 + w ^ 2) * Z w) ≤ C := by
    intro w hw
    have hd : HasDerivAt (fun w => -(s * c) * (1 + w * Z w))
        (-(s * c) * (w + (1 + w ^ 2) * Z w)) w := by
      convert (((hasDerivAt_id' w).fun_mul (hZd w)).const_add 1).const_mul (-(s * c)) using 1
      ring
    have heq : (fun w => -(s * c) * (1 + w * Z w)) =ᶠ[𝓝 w]
        fun w => s * deriv (steinSolution fun x => max (x - a) 0) w := by
      filter_upwards [Iio_mem_nhds hw] with u hu
      rw [deriv_steinSolution_max_sub_of_le (le_of_lt hu)]
      ring
    have := (hd.congr_of_eventuallyEq heq.symm).le_of_lipschitz hC
    rw [Real.norm_eq_abs] at this
    linarith [neg_abs_le (-(s * c) * (w + (1 + w ^ 2) * Z w))]
  have hcont : Continuous fun w => s * c * (w + (1 + w ^ 2) * Z w) := by fun_prop
  exact le_of_tendsto (hcont.tendsto a |>.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Iio a) fun w hw => hbound w hw)

/-- The size of that left derivative: by the stop-loss formula
`E (Z - a)⁺ = φ(a) - a (1 - Φ(a)) = φ(a) (1 - a R(a))`,
`E (Z - a)⁺ (a + (1 + a²) Φ(a)/φ(a)) = (1 - a R(a)) (a φ(a) + (1 + a²) Φ(a))`. -/
private theorem integral_max_sub_mul_eq (a : ℝ) :
    (∫ x, max (x - a) 0 ∂gaussianReal 0 1) *
        (a + (1 + a ^ 2) * (cdf (gaussianReal 0 1) a / gaussianPDFReal 0 1 a)) =
      (1 - a * millsRatio a) *
        (a * gaussianPDFReal 0 1 a + (1 + a ^ 2) * cdf (gaussianReal 0 1) a) := by
  have hφ := (gaussianPDFReal_pos 0 1 a one_ne_zero).ne'
  rw [integral_max_sub_gaussianReal, NNReal.coe_one, one_mul, sub_zero,
    Measure.measureReal_Ioi_eq_one_sub_cdf, ← millsRatio_mul_gaussianPDFReal]
  field_simp

/-- The derivative of the Stein solution of `x ↦ K |x - a|` is `2K` times that of
`x ↦ (x - a)⁺`, since `K |x - a| = 2K (x - a)⁺ - K x + K a`. -/
private theorem deriv_steinSolution_mul_abs_sub (K a : ℝ) :
    deriv (steinSolution fun x => K * |x - a|) =
      fun w => 2 * K * deriv (steinSolution fun x => max (x - a) 0) w := by
  set g : ℝ → ℝ := fun x => max (x - a) 0 with hg_def
  have hg : Integrable g (gaussianReal 0 1) :=
    IsGaussian.integrable_of_lipschitzWith (lipschitzWith_max_sub_const_zero a)
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have he : (fun x => K * |x - a|) = ((2 * K) • g - K • id) + fun _ => K * a := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, id, hg_def]
    rcases le_total x a with hx | hx
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
      ring
  rw [he, steinSolution_add ((hg.smul _).sub (hid.smul _)) (integrable_const _),
    steinSolution_const, add_zero, steinSolution_sub (hg.smul _) (hid.smul _),
    steinSolution_smul, steinSolution_smul, steinSolution_id]
  have : (2 * K) • steinSolution g - K • (-1 : ℝ → ℝ) = fun w => 2 * K * steinSolution g w + K := by
    ext w
    simp
  rw [this]
  ext w
  rw [deriv_add_const, deriv_const_mul_field']

/-- **The constant `2K` is optimal.** If the derivative of the Stein solution of every
`K`-Lipschitz test function is `C`-Lipschitz, then `2K ≤ C`, so the constant of
`TauCeti.Probability.lipschitzWith_deriv_steinSolution` cannot be lowered (Daly, p. 577, remarks
that this bound is sharp). Already the test functions `x ↦ K |x - a|`, for large `a`, need `C`
arbitrarily close to `2K`. -/
theorem two_mul_le_of_forall_lipschitzWith_deriv_steinSolution {K C : ℝ≥0}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith K h → LipschitzWith C (deriv (steinSolution h))) :
    2 * K ≤ C := by
  -- For `a ≥ 0`, the test function `K |x - a|` gives `2K (1 + a²) Φ(a)/(a² + 3) ≤ C`, by the
  -- rational Mills ratio bound `1 - a R(a) > 1/(a² + 3)`.
  have hbound (a : ℝ) (ha : 0 ≤ a) :
      2 * (K : ℝ) * ((1 - 2 / (a ^ 2 + 3)) * cdf (gaussianReal 0 1) a) ≤ C := by
    have hL : LipschitzWith K fun x : ℝ => (K : ℝ) * |x - a| := by
      have h1 : LipschitzWith 1 fun x : ℝ => |x - a| := by
        simpa [Function.comp_def] using
          lipschitzWith_one_norm.comp (LipschitzWith.id.sub (LipschitzWith.const a))
      simpa [Function.comp_def] using (lipschitzWith_smul (K : ℝ)).comp h1
    have hlip := mul_le_of_lipschitzWith_deriv_steinSolution (s := 2 * K) (a := a)
      (deriv_steinSolution_mul_abs_sub (K : ℝ) a ▸ hC _ hL)
    rw [mul_assoc, integral_max_sub_mul_eq] at hlip
    have hR := mul_millsRatio_lt_sq_add_two_div_sq_add_three a
    have h1 : 1 / (a ^ 2 + 3) ≤ 1 - a * millsRatio a := by
      have : (a ^ 2 + 2) / (a ^ 2 + 3) = 1 - 1 / (a ^ 2 + 3) := by field_simp; ring
      linarith
    have hΦ := cdf_nonneg (gaussianReal 0 1) a
    have hφ := gaussianPDFReal_nonneg 0 1 a
    have h3 : 1 - 2 / (a ^ 2 + 3) = 1 / (a ^ 2 + 3) * (1 + a ^ 2) := by field_simp; ring
    refine le_trans ?_ hlip
    rw [h3, mul_assoc (1 / (a ^ 2 + 3))]
    gcongr
    · exact (by positivity : (0 : ℝ) ≤ 1 / (a ^ 2 + 3)).trans h1
    · exact le_add_of_nonneg_left (mul_nonneg ha hφ)
  -- Let `a → ∞`: `1 - 2/(a² + 3) → 1` and `Φ(a) → 1`.
  have hlim : Tendsto
      (fun a : ℝ => 2 * (K : ℝ) * ((1 - 2 / (a ^ 2 + 3)) * cdf (gaussianReal 0 1) a))
      atTop (𝓝 (2 * (K : ℝ) * ((1 - 0) * 1))) := by
    refine tendsto_const_nhds.mul ((tendsto_const_nhds.sub ?_).mul (tendsto_cdf_atTop _))
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))
  have hle : (2 * K : ℝ) ≤ C := by
    simpa using le_of_tendsto hlim ((eventually_ge_atTop 0).mono hbound)
  exact_mod_cast hle

/-- **The optimal Lipschitz constant of the Stein derivative.** `2K` is the least `C` such that
the derivative of the Stein solution of every `K`-Lipschitz test function is `C`-Lipschitz:
`TauCeti.Probability.lipschitzWith_deriv_steinSolution` shows that it is such a `C`, and
`TauCeti.Probability.two_mul_le_of_forall_lipschitzWith_deriv_steinSolution` that no smaller one
is. -/
theorem isLeast_lipschitzWith_deriv_steinSolution (K : ℝ≥0) :
    IsLeast {C : ℝ≥0 | ∀ h : ℝ → ℝ, LipschitzWith K h → LipschitzWith C (deriv (steinSolution h))}
      (2 * K) :=
  ⟨fun _ hh => lipschitzWith_deriv_steinSolution hh,
    fun _ hC => two_mul_le_of_forall_lipschitzWith_deriv_steinSolution hC⟩

end TauCeti.Probability
