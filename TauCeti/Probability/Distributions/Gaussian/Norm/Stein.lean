/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.Normed.Group.Seminorm
import TauCeti.Analysis.Normed.Module.Seminorm.DirectionalDerivative
import TauCeti.Analysis.Normed.Operator.Rotation.Basic
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# A Stein inequality for seminorms of Gaussian vectors

For a centred real Gaussian variable `g` of variance `v`, integration by parts gives
`𝔼 (g ^ 2 - v) F(|g|) = v 𝔼 |g| F'(|g|)`. Let now `μ` be a centred Gaussian measure on a separable
real Banach space, `p` a continuous seminorm, and `v` the integral of `p ^ 2`. For a nondecreasing
differentiable `F` on `[0, ∞)` whose derivative, taken from the right at `0`, is bounded by a
polynomial, one half of the identity survives:

`∫ F(p) p ^ 2 dμ ≤ v * (∫ F(p) dμ + ∫ p F'(p) dμ)`.

In other words, the covariance of `p ^ 2` and `F(p)` under `μ` is at most `v * ∫ p F'(p) dμ`, with
equality when `p` is the absolute value on the real line.

Stein's method turns this into a comparison of laws. Normalize to `v = 1`, let `g` be a standard
real Gaussian variable, and let `h` be a test function on `[0, ∞)`. If the scalar equation
`(t ^ 2 - 1) F(t) - t F'(t) = h(t) - 𝔼 h(|g|)` for `t ≥ 0` has a nondecreasing solution `F` whose
derivative is bounded by a polynomial, then integrating the equation at `t = p` gives
`∫ h(p) dμ ≤ 𝔼 h(|g|)`. This is how
`TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder` obtains sharp moment comparisons.

## Main results

* `ProbabilityTheory.IsGaussian.integral_comp_seminorm_mul_sq_le`: the inequality above.
* `ProbabilityTheory.IsGaussian.integral_sq_sub_mul_comp_seminorm_sub_nonpos`: the same inequality
  as a sign of the integral of `(p ^ 2 - v) F(p) - v p F'(p)`, the form used with Stein's method.

## Implementation notes

Let `x` and `y` be independent with law `μ` and set
`Ψ(θ) = 𝔼 F(p(x)) p(cos θ • x + sin θ • y) ^ 2`. Then `Ψ(0) = ∫ F(p) p ^ 2` and
`Ψ(π / 2) = ∫ F(p) * ∫ p ^ 2`. The function `Ψ` is continuous and has a right derivative `Ψ'₊`, and
the mean value inequality needs no more than that: it suffices to bound `Ψ'₊` from below on
`[0, π / 2)` by `-2 cos θ sin θ ∫ p F'(p) * ∫ p ^ 2`. The law of `(x, y)` is invariant under
rotations, which moves an increment of `θ` from the second factor to the first and makes the right
derivative

`Ψ'₊(θ) = 𝔼 F'(p(x)) D(x, -y) p(cos θ • x + sin θ • y) ^ 2`,

where `D(x, y)` is the right derivative of `s ↦ p(x + s • y)` at `s = 0`. Averaging over
`y` and `-y` and using `|D(x, y)| ≤ p(y)`, `D(x, y) + D(x, -y) ≥ 0` and
`|p(a + b) ^ 2 - p(a - b) ^ 2| ≤ 4 p(a) p(b)` gives the bound. A seminorm has one-sided directional
derivatives everywhere, by convexity (`Seminorm.hasDerivWithinAt_add_smul`), so no smoothness of `p`
and no approximation in finite dimension is needed.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §2, for the
  Stein equation of the normal law.
* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Annals of Probability 27 (1999), 1922–1938, for the comparison of a Gaussian norm with the modulus
  of a real Gaussian variable.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory.IsGaussian

/-! ### Pointwise estimates along a rotation -/

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Seminorm ℝ V} {F F' : ℝ → ℝ} {C : ℝ}
  {n : ℕ}

variable (p) in
/-- The lower bound for the symmetrized derivative of the first factor along a rotation. -/
private theorem neg_le_derivWithin_mul_sq_add (x y : V) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    -(4 * c * s * (p x * p y ^ 2)) ≤
      derivWithin (fun r : ℝ ↦ p (x + r • -y)) (Ioi 0) 0 * p (c • x + s • y) ^ 2 +
        derivWithin (fun r : ℝ ↦ p (x + r • y)) (Ioi 0) 0 * p (c • x - s • y) ^ 2 := by
  have h1 := TauCeti.abs_map_add_sq_sub_map_sub_sq_le p (c • x) (s • y)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hs] at h1
  have h2 := p.neg_derivWithin_add_smul_neg_le x y
  have h4 := p.abs_derivWithin_add_smul_le x y
  have h5 := p.abs_derivWithin_add_smul_le x (-y)
  rw [map_neg_eq_map] at h5
  set D := derivWithin (fun r : ℝ ↦ p (x + r • y)) (Ioi 0) 0
  set D' := derivWithin (fun r : ℝ ↦ p (x + r • -y)) (Ioi 0) 0
  have h3 : |D' - D| ≤ 2 * p y := (abs_sub _ _).trans (by linarith)
  have h6 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h6
  have h7 := neg_le_of_abs_le h6
  have h8 := mul_nonneg (neg_le_iff_add_nonneg.1 h2) (add_nonneg (sq_nonneg (p (c • x + s • y)))
    (sq_nonneg (p (c • x - s • y))))
  linarith

private theorem continuous_comp_seminorm [TopologicalSpace V] (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t) : Continuous fun x ↦ F (p x) :=
  ContinuousOn.comp_continuous (s := Ici 0) (fun t ht ↦ (hF t ht).continuousWithinAt) hp
    fun x ↦ apply_nonneg p x

private theorem norm_mul_sq_le_weight (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) {x y u w : V}
    (hu : p u ≤ p x + p y) (hw : p w ≤ p x + p y) :
    ‖F (p u) * p w ^ 2‖ ≤ (‖F 0‖ + C) * (1 + (p x + p y)) ^ (n + 3) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hF' 0 le_rfl)
  have h0 := apply_nonneg p u
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (p w)), show n + 3 = n + 1 + 2 by ring, pow_add,
    ← mul_assoc]
  gcongr
  · refine (TauCeti.norm_le_of_norm_hasDerivWithinAt_Ici_le hF hF' h0).trans ?_
    have h2 : (1 + p u) ^ (n + 1) ≤ (1 + (p x + p y)) ^ (n + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    gcongr
  · linarith

variable (p F) in
/-- The difference quotient, for the increment `h` of the angle `θ`, of the integrand of
`mixedMean` after a rotation has moved the increment to the first factor. -/
private noncomputable def diffQuot (θ h : ℝ) (z : V × V) : ℝ :=
  h⁻¹ * ((F (p (cos h • z.1 + sin h • -z.2)) - F (p z.1)) * p (cos θ • z.1 + sin θ • z.2) ^ 2)

variable (p F') in
/-- The limit, as `h` decreases to `0`, of the difference quotients `diffQuot p F θ h`. Its mean is
the right derivative of `mixedMean` at `θ`. -/
private noncomputable def slopeLimit (θ : ℝ) (z : V × V) : ℝ :=
  F' (p z.1) * derivWithin (fun s : ℝ ↦ p (z.1 + s • -z.2)) (Ioi 0) 0 *
    p (cos θ • z.1 + sin θ • z.2) ^ 2

private theorem norm_diffQuot_le (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) (θ : ℝ) {h : ℝ} (h0 : 0 < h) (z : V × V) :
    ‖diffQuot p F θ h z‖ ≤ C * (1 + (p z.1 + p z.2)) ^ (n + 3) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hF' 0 le_rfl)
  have hx := apply_nonneg p z.1
  have hy := apply_nonneg p z.2
  have hw := p.map_cos_smul_add_sin_smul_le z.1 z.2 θ
  have h2 := p.abs_map_cos_smul_add_sin_smul_sub_le z.1 (-z.2) h
  have h3 := p.map_cos_smul_add_sin_smul_le z.1 (-z.2) h
  rw [map_neg_eq_map] at h2 h3
  rw [abs_of_pos h0] at h2
  have h4 := TauCeti.norm_sub_le_of_norm_hasDerivWithinAt_Ici_le hF hF' (R := p z.1 + p z.2)
    ⟨hx, by linarith⟩ ⟨apply_nonneg p (cos h • z.1 + sin h • -z.2), h3⟩
  rw [diffQuot, norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 h0).le,
    Real.norm_of_nonneg (sq_nonneg (p (cos θ • z.1 + sin θ • z.2))), inv_mul_le_iff₀ h0]
  calc _ ≤ C * (1 + (p z.1 + p z.2)) ^ n * (h * (p z.1 + p z.2)) * (p z.1 + p z.2) ^ 2 := by
        gcongr
        exact h4.trans (by gcongr)
    _ = h * (C * ((1 + (p z.1 + p z.2)) ^ n * (p z.1 + p z.2) ^ 3)) := by ring
    _ ≤ h * (C * ((1 + (p z.1 + p z.2)) ^ n * (1 + (p z.1 + p z.2)) ^ 3)) := by
        have h5 : (p z.1 + p z.2) ^ 3 ≤ (1 + (p z.1 + p z.2)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        gcongr
    _ = _ := by rw [← pow_add]

private theorem tendsto_diffQuot (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (θ : ℝ) (z : V × V) :
    Tendsto (fun h ↦ diffQuot p F θ h z) (𝓝[>] 0) (𝓝 (slopeLimit p F' θ z)) := by
  have h1 : HasDerivWithinAt (fun h ↦ F (p (cos h • z.1 + sin h • -z.2)))
      (F' (p z.1) * derivWithin (fun s : ℝ ↦ p (z.1 + s • -z.2)) (Ioi 0) 0) (Ici 0) 0 :=
    HasDerivWithinAt.comp (h₂ := F) (s' := Ici 0) 0
      (by simpa using hF (p z.1) (apply_nonneg p z.1))
      (p.hasDerivWithinAt_cos_smul_add_sin_smul z.1 (-z.2)) fun h _ ↦ apply_nonneg p _
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h1.Ioi_of_Ici
  refine (h2.mul_const (p (cos θ • z.1 + sin θ • z.2) ^ 2)).congr fun h ↦ ?_
  simp only [diffQuot, slope_def_field, cos_zero, sin_zero, one_smul, zero_smul, add_zero, sub_zero]
  ring

end Pointwise

/-! ### The mean along a rotation of two independent copies -/

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E} {F F' : ℝ → ℝ} {C : ℝ} {n : ℕ}

private theorem integrable_weight (hp : Continuous p) (k : ℕ) :
    Integrable (fun z : E × E ↦ (1 + (p z.1 + p z.2)) ^ k) (μ.prod μ) := by
  let P : Seminorm ℝ (E × E) := p.comp (LinearMap.fst ℝ E E) + p.comp (LinearMap.snd ℝ E E)
  have hP (z : E × E) : P z = p z.1 + p z.2 := by
    simp only [P, add_apply, Seminorm.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  have hPc : Continuous P := by
    have h : ⇑P = fun z ↦ p z.1 + p z.2 := funext hP
    rw [h]
    fun_prop
  have h := integrable_comp_seminorm_of_norm_le (μ := μ.prod μ) hPc (G := fun t ↦ (1 + t) ^ k)
    (C := 1) (m := k) (by fun_prop) fun t ht ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
  simpa only [hP] using h

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_diffQuot (hp : Continuous p) (hF : Continuous fun x ↦ F (p x))
    (θ h : ℝ) : Continuous (diffQuot p F θ h) := by
  unfold diffQuot
  exact continuous_const.mul (((hF.comp (by fun_prop : Continuous fun z : E × E ↦
    cos h • z.1 + sin h • -z.2)).sub (hF.comp continuous_fst)).mul (by fun_prop))

variable (μ p F) in
/-- The mean of `F (p x) * p (cos θ • x + sin θ • y) ^ 2` for independent `x` and `y` with law `μ`.
It interpolates between `∫ F (p x) * p x ^ 2` at `θ = 0` and the product of the means of `F (p x)`
and `p x ^ 2` at `θ = π / 2`. -/
private noncomputable def mixedMean (θ : ℝ) : ℝ :=
  ∫ z, F (p z.1) * p (cos θ • z.1 + sin θ • z.2) ^ 2 ∂μ.prod μ

/-- By rotation invariance, an increment of the angle can be moved to the first factor. -/
private theorem mixedMean_add (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : Continuous fun x ↦ F (p x)) (θ h : ℝ) :
    mixedMean μ p F (θ + h) = ∫ z, F (p (cos h • z.1 + sin h • -z.2)) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2 ∂μ.prod μ := by
  have hcont : Continuous fun z : E × E ↦
      F (p z.1) * p (cos (θ + h) • z.1 + sin (θ + h) • z.2) ^ 2 :=
    (hF.comp continuous_fst).mul (by fun_prop)
  rw [mixedMean]
  conv_lhs => rw [← map_rotation_eq_self hμ (-h)]
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hrot := congrArg (fun R : E × E →L[ℝ] E × E ↦ (R z).1)
    (ContinuousLinearMap.rotation_comp_rotation (θ + h) (-h))
  simp only [add_neg_cancel_right, ContinuousLinearMap.comp_apply] at hrot
  simp only [ContinuousLinearMap.rotation_apply, cos_neg, sin_neg, neg_smul, smul_neg] at hrot ⊢
  rw [hrot]

private theorem integrable_rot_mul_sq (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) (θ h : ℝ) :
    Integrable (fun z : E × E ↦ F (p (cos h • z.1 + sin h • -z.2)) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2) (μ.prod μ) := by
  have hc := continuous_comp_seminorm hp hF
  refine ((integrable_weight hp (n + 3)).const_mul (‖F 0‖ + C)).mono'
    (((hc.comp (by fun_prop : Continuous fun z : E × E ↦ cos h • z.1 + sin h • -z.2)).mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  refine norm_mul_sq_le_weight hF hF' ?_ (p.map_cos_smul_add_sin_smul_le _ _ _)
  simpa only [map_neg_eq_map] using p.map_cos_smul_add_sin_smul_le z.1 (-z.2) h

private theorem continuous_mixedMean (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) : Continuous (mixedMean μ p F) := by
  have hc := continuous_comp_seminorm hp hF
  refine continuous_of_dominated (bound := fun z ↦ (‖F 0‖ + C) * (1 + (p z.1 + p z.2)) ^ (n + 3))
    (fun θ ↦ ((hc.comp continuous_fst).mul (by fun_prop)).aestronglyMeasurable)
    (fun θ ↦ ae_of_all _ fun z ↦ ?_) ((integrable_weight hp (n + 3)).const_mul _)
    (ae_of_all _ fun z ↦ by fun_prop)
  exact norm_mul_sq_le_weight hF hF' (le_add_of_nonneg_right (apply_nonneg p z.2))
    (p.map_cos_smul_add_sin_smul_le _ _ _)

private theorem integrable_slopeLimit (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) (θ : ℝ) :
    Integrable (slopeLimit p F' θ) (μ.prod μ) := by
  have hc := continuous_comp_seminorm hp hF
  refine ((integrable_weight hp (n + 3)).const_mul C).mono' (aestronglyMeasurable_of_tendsto_ae
    (𝓝[>] (0 : ℝ)) (fun h ↦ (continuous_diffQuot hp hc θ h).aestronglyMeasurable)
      (ae_of_all _ (tendsto_diffQuot hF θ))) (ae_of_all _ fun z ↦ ?_)
  refine le_of_tendsto (tendsto_diffQuot hF θ z).norm ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using norm_diffQuot_le hF hF' θ hh z

private theorem hasDerivWithinAt_mixedMean (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) (θ : ℝ) :
    HasDerivWithinAt (mixedMean μ p F) (∫ z, slopeLimit p F' θ z ∂μ.prod μ) (Ici θ) θ := by
  have hc := continuous_comp_seminorm hp hF
  have hint := integrable_rot_mul_sq (μ := μ) hp hF hF' θ
  have hlim : Tendsto (fun h ↦ ∫ z, diffQuot p F θ h z ∂μ.prod μ) (𝓝[>] 0)
      (𝓝 (∫ z, slopeLimit p F' θ z ∂μ.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ C * (1 + (p z.1 + p z.2)) ^ (n + 3))
      (.of_forall fun h ↦ (continuous_diffQuot hp hc θ h).aestronglyMeasurable) ?_
      ((integrable_weight hp (n + 3)).const_mul C) (ae_of_all _ (tendsto_diffQuot hF θ))
    filter_upwards [self_mem_nhdsWithin] with h hh using
      ae_of_all _ (norm_diffQuot_le hF hF' θ hh)
  have hsub : Tendsto (fun t ↦ t - θ) (𝓝[>] θ) (𝓝[>] 0) :=
    le_of_eq (by rw [Filter.map_subRight_nhdsGT, sub_self])
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine (hlim.comp hsub).congr fun t ↦ ?_
  have h0 := mixedMean_add (μ := μ) hμ hp hc θ 0
  have ht := mixedMean_add (μ := μ) hμ hp hc θ (t - θ)
  rw [add_zero] at h0
  rw [add_sub_cancel] at ht
  rw [slope_def_field, div_eq_inv_mul, ht, h0, ← integral_sub (hint _) (hint _),
    ← integral_const_mul, Function.comp_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [diffQuot, cos_zero, sin_zero, one_smul, zero_smul, add_zero]
  ring

private theorem integrable_mul_deriv_comp (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) : Integrable (fun x ↦ p x * F' (p x)) μ := by
  refine integrable_comp_seminorm_of_norm_le (m := n + 1) (C := C) hp (G := fun t ↦ t * F' t) ?_
    fun t ht ↦ ?_
  · have heq : (fun x ↦ p x * F' (p x)) = fun x ↦ p x * deriv F (p x) := by
      funext x
      rcases (apply_nonneg p x).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [((hF _ h.le).hasDerivAt (Ici_mem_nhds h)).deriv]
    rw [heq]
    exact (hp.measurable.mul ((measurable_deriv F).comp hp.measurable)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg ht, pow_succ', mul_left_comm]
    exact mul_le_mul (by linarith) (hF' t ht) (norm_nonneg _) (by linarith)

private theorem neg_le_integral_slopeLimit (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → ‖F' t‖ ≤ C * (1 + t) ^ n) {θ : ℝ}
    (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) :
    -(2 * cos θ * sin θ * ((∫ x, p x * F' (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ)) ≤
      ∫ z, slopeLimit p F' θ z ∂μ.prod μ := by
  have hneg : MeasurePreserving (fun z : E × E ↦ (z.1, -z.2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod ⟨measurable_neg, map_neg_eq_self μ hμ⟩
  have hint := integrable_slopeLimit (μ := μ) hp hF hF' θ
  have hint' : Integrable (fun z : E × E ↦ slopeLimit p F' θ (z.1, -z.2)) (μ.prod μ) :=
    hneg.integrable_comp_of_integrable hint
  have heq : ∫ z, slopeLimit p F' θ (z.1, -z.2) ∂μ.prod μ = ∫ z, slopeLimit p F' θ z ∂μ.prod μ :=
    hneg.hasLaw.integral_comp hint.aestronglyMeasurable
  have hprod := (integrable_mul_deriv_comp (μ := μ) hp hF hF').mul_prod
    (integrable_seminorm_pow (μ := μ) hp 2)
  have key := integral_mono ((hprod.const_mul (4 * cos θ * sin θ)).neg) (hint.add hint')
    fun z ↦ by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_derivWithin_mul_sq_add p z.1 z.2 hc hs)
        (hF₀ (p z.1) (apply_nonneg p _))
      simp only [Pi.neg_apply, Pi.add_apply, slopeLimit, neg_neg, smul_neg, ← sub_eq_add_neg]
        at h1 ⊢
      linarith
  rw [integral_neg', integral_const_mul, integral_prod_mul (fun x ↦ p x * F' (p x)) fun x ↦ p x ^ 2,
    integral_add' hint hint', heq] at key
  linarith

/-- **A Stein inequality for Gaussian seminorms.** Let `μ` be a centred Gaussian measure on a
separable real Banach space, `p` a continuous seminorm, and `F` a nondecreasing function on
`[0, ∞)` whose derivative `F'` has polynomial growth. Then the covariance of `F ∘ p` and `p ^ 2`
is at most `(∫ p ^ 2 ∂μ) * ∫ p * F' ∘ p ∂μ`. Equality holds for the absolute value on the real
line. -/
theorem integral_comp_seminorm_mul_sq_le (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) :
    ∫ x, F (p x) * p x ^ 2 ∂μ ≤
      (∫ x, F (p x) ∂μ + ∫ x, p x * F' (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ := by
  replace hF' (t : ℝ) (ht : 0 ≤ t) : ‖F' t‖ ≤ C * (1 + t) ^ n :=
    (Real.norm_of_nonneg (hF₀ t ht)).trans_le (hF' t ht)
  set K := (∫ x, p x * F' (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ
  have hB (θ : ℝ) : HasDerivAt (fun θ ↦ -mixedMean μ p F 0 + K * sin θ ^ 2)
      (2 * cos θ * sin θ * K) θ := by
    refine ((((hasDerivAt_sin θ).pow 2).const_mul K).const_add _).congr_deriv ?_
    push_cast
    ring
  have h := image_le_of_deriv_right_le_deriv_boundary (f := fun θ ↦ -mixedMean μ p F θ) (a := 0)
    (b := π / 2) (continuous_mixedMean hp hF hF').neg.continuousOn
    (fun θ _ ↦ (hasDerivWithinAt_mixedMean hμ hp hF hF' θ).neg) (by simp)
    (fun θ _ ↦ (hB θ).continuousAt.continuousWithinAt) (fun θ _ ↦ (hB θ).hasDerivWithinAt)
    (fun θ hθ ↦ neg_le.1 (neg_le_integral_slopeLimit hμ hp hF hF₀ hF'
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩)
      (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))))
    (right_mem_Icc.2 (by positivity))
  have h0 : mixedMean μ p F 0 = ∫ x, F (p x) * p x ^ 2 ∂μ := by
    simpa [mixedMean] using integral_fun_fst (μ := μ) (ν := μ) fun x ↦ F (p x) * p x ^ 2
  have h1 : mixedMean μ p F (π / 2) = (∫ x, F (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ := by
    simpa [mixedMean] using integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ F (p x))
      fun x ↦ p x ^ 2
  simp only [sin_pi_div_two, one_pow, mul_one, h0, h1] at h
  rw [add_mul]
  linarith

/-- **The Stein inequality for Gaussian seminorms, in operator form.** Under the hypotheses of
`ProbabilityTheory.IsGaussian.integral_comp_seminorm_mul_sq_le` and with `v = ∫ p ^ 2 ∂μ`, the
integral of `(p ^ 2 - v) * F ∘ p - v * (p * F' ∘ p)` is nonpositive. For the absolute value on the
real line it vanishes. -/
theorem integral_sq_sub_mul_comp_seminorm_sub_nonpos (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) :
    ∫ x, ((p x ^ 2 - ∫ y, p y ^ 2 ∂μ) * F (p x) - (∫ y, p y ^ 2 ∂μ) * (p x * F' (p x))) ∂μ ≤ 0 := by
  set v := ∫ y, p y ^ 2 ∂μ
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖F' t‖ ≤ C * (1 + t) ^ n :=
    (Real.norm_of_nonneg (hF₀ t ht)).trans_le (hF' t ht)
  have h1 : Integrable (fun x ↦ F (p x)) μ :=
    integrable_comp_seminorm_of_norm_le hp (continuous_comp_seminorm hp hF).aestronglyMeasurable
      fun t ht ↦ TauCeti.norm_le_of_norm_hasDerivWithinAt_Ici_le hF hn ht
  have h2 : Integrable (fun x ↦ F (p x) * p x ^ 2) μ := by
    simpa using (integrable_rot_mul_sq (μ := μ) hp hF hn 0 0).integral_prod_left
  have h3 := integrable_mul_deriv_comp (μ := μ) hp hF hn
  have h := integral_comp_seminorm_mul_sq_le hμ hp hF hF₀ hF'
  have heq : ∫ x, ((p x ^ 2 - v) * F (p x) - v * (p x * F' (p x))) ∂μ =
      ∫ x, F (p x) * p x ^ 2 ∂μ - v * ∫ x, F (p x) ∂μ - v * ∫ x, p x * F' (p x) ∂μ := by
    have h4 : Integrable (fun x ↦ F (p x) * p x ^ 2 - v * F (p x)) μ := h2.sub (h1.const_mul v)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h2 (h1.const_mul v),
      ← integral_sub h4 (h3.const_mul v)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [heq]
  linarith

end Rotation

end ProbabilityTheory.IsGaussian
