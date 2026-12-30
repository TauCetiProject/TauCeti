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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# A Stein inequality for seminorms of Gaussian vectors

For a centred real Gaussian variable `g` of variance `v`, integration by parts gives
`𝔼 (g ^ 2 - v) F(|g|) = v 𝔼 |g| F'(|g|)`. Let now `μ` be a centred Gaussian measure on a separable
real Banach space, `p` a continuous seminorm, and `v` the integral of `p ^ 2`. For nondecreasing `F`
one half of the identity survives:

`∫ F(p) p ^ 2 dμ ≤ v * (∫ F(p) dμ + ∫ p F'(p) dμ)`.

So the covariance of `p ^ 2` with a nondecreasing function of `p` is at most what it would be for
the modulus of a real Gaussian variable with the same second moment. Solving the scalar equation
`(t ^ 2 - 1) F(t) - t F'(t) = h(t) - 𝔼 h(g)` for a test function `h` then compares the mean of
`h(p)` with that of `h(|g|)`, by Stein's method. This is how
`TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder` obtains sharp moment comparisons.

## Main results

* `ProbabilityTheory.IsGaussian.integral_comp_seminorm_mul_sq_le`: the inequality above.
* `ProbabilityTheory.IsGaussian.integral_sq_sub_mul_comp_seminorm_sub_nonpos`: the same inequality
  as a sign of the integral of `(p ^ 2 - v) F(p) - v p F'(p)`, the form used with Stein's method.

## Implementation notes

Let `x` and `y` be independent with law `μ` and set
`Ψ(θ) = 𝔼 F(p(x)) p(cos θ • x + sin θ • y) ^ 2`. Then `Ψ(0) = ∫ F(p) p ^ 2` and
`Ψ(π / 2) = ∫ F(p) * ∫ p ^ 2`, so it suffices to bound `Ψ'` from below by
`-2 cos θ sin θ ∫ p F'(p) * ∫ p ^ 2`. The law of `(x, y)` is invariant under rotations, which moves
an increment of `θ` from the second factor to the first and makes the derivative

`Ψ'(θ) = 𝔼 F'(p(x)) D(x, -y) p(cos θ • x + sin θ • y) ^ 2`,

where `D(x, y)` is the one-sided derivative of `p` at `x` in the direction `y`. Averaging over
`y` and `-y` and using `|D(x, y)| ≤ p(y)`, `D(x, y) + D(x, -y) ≥ 0` and
`|p(a + b) ^ 2 - p(a - b) ^ 2| ≤ 4 p(a) p(b)` gives the bound. A seminorm has one-sided directional
derivatives everywhere, by convexity, so no smoothness of `p` and no approximation in finite
dimension is needed.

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

/-! ### Directional derivatives of a seminorm -/

section Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)

/-- The one-sided derivative at `0` of `s ↦ p (x + s • y)`, for a seminorm `p`. -/
private noncomputable def dirDeriv (x y : V) : ℝ :=
  derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0

private theorem hasDerivWithinAt_dirDeriv (x y : V) :
    HasDerivWithinAt (fun s : ℝ ↦ p (x + s • y)) (dirDeriv p x y) (Ioi 0) 0 := by
  have hconv : ConvexOn ℝ univ fun s : ℝ ↦ p (x + s • y) := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have h : x + (u • a + v • b) • y = u • (x + a • y) + v • (x + b • y) := by
      nth_rewrite 1 [← one_smul ℝ x, ← huv]
      module
    change p (x + (u • a + v • b) • y) ≤ u • p (x + a • y) + v • p (x + b • y)
    rw [h]
    exact p.convexOn.2 (mem_univ _) (mem_univ _) hu hv huv
  exact hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

private theorem tendsto_slope_dirDeriv (x y : V) :
    Tendsto (fun s : ℝ ↦ s⁻¹ * (p (x + s • y) - p x)) (𝓝[>] 0) (𝓝 (dirDeriv p x y)) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_dirDeriv p x y)
  simpa [slope_fun_def] using h

private theorem abs_dirDeriv_le (x y : V) : |dirDeriv p x y| ≤ p y := by
  refine le_of_tendsto (tendsto_slope_dirDeriv p x y).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  rw [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  refine (abs_sub_map_le_sub p _ _).trans_eq ?_
  rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg hs.le]

private theorem dirDeriv_add_dirDeriv_neg_nonneg (x y : V) :
    0 ≤ dirDeriv p x y + dirDeriv p x (-y) := by
  refine ge_of_tendsto ((tendsto_slope_dirDeriv p x y).add (tendsto_slope_dirDeriv p x (-y))) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have h := map_add_le_add p (x + s • y) (x + s • -y)
  rw [show x + s • y + (x + s • -y) = (2 : ℝ) • x by module, map_smul_eq_mul,
    Real.norm_of_nonneg zero_le_two] at h
  rw [← mul_add]
  exact mul_nonneg (inv_pos.2 hs).le (by linarith)

/-- The one-sided derivative of a seminorm along a rotation. -/
private theorem hasDerivWithinAt_rotation (x y : V) :
    HasDerivWithinAt (fun h : ℝ ↦ p (cos h • x + sin h • y)) (dirDeriv p x y) (Ici 0) 0 := by
  have htan : HasDerivWithinAt tan 1 (Ico 0 1) 0 := by
    simpa using (hasDerivAt_tan (x := 0) (by simp)).hasDerivWithinAt
  have hmaps : MapsTo tan (Ico 0 1) (Ici 0) := fun h hh ↦
    tan_nonneg_of_nonneg_of_le_pi_div_two hh.1 (by linarith [hh.2, two_le_pi])
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ p (x + s • y)) (dirDeriv p x y) (Ici 0) (tan 0) := by
    rw [tan_zero]
    exact (hasDerivWithinAt_dirDeriv p x y).Ici_of_Ioi
  have h2 := (hasDerivAt_cos 0).hasDerivWithinAt.mul (h1.comp 0 htan hmaps)
  simp only [sin_zero, neg_zero, zero_mul, cos_zero, mul_one, one_mul, zero_add] at h2
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (Ico_mem_nhdsGE zero_lt_one)
  refine h2.congr (fun h hh ↦ ?_) (by simp)
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hh.1, pi_pos],
    by linarith [hh.2, two_le_pi]⟩
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [← Real.norm_of_nonneg hc.le, ← map_smul_eq_mul, Real.norm_of_nonneg hc.le, smul_add,
    smul_smul, mul_comm (cos h), tan_mul_cos hc.ne']

/-- The squares of the seminorms of `a + b` and `a - b` differ by at most `4 * (p a * p b)`. -/
private theorem abs_sq_map_add_sub_sq_map_sub_le (a b : V) :
    |p (a + b) ^ 2 - p (a - b) ^ 2| ≤ 4 * (p a * p b) := by
  have h1 := abs_le.1 (abs_sub_map_le_sub p a b)
  have h2 := map_add_le_add p a b
  have h3 := map_sub_le_add p a b
  have h4 := abs_le.1 (abs_sub_map_le_sub p a (-b))
  rw [map_neg_eq_map, sub_neg_eq_add] at h4
  rw [abs_le]
  constructor <;> nlinarith [apply_nonneg p (a + b), apply_nonneg p (a - b)]

/-- The lower bound for the symmetrized derivative of the first factor along a rotation. -/
private theorem neg_le_dirDeriv_mul_sq_add (x y : V) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    -(4 * c * s * (p x * p y ^ 2)) ≤ dirDeriv p x (-y) * p (c • x + s • y) ^ 2 +
      dirDeriv p x y * p (c • x - s • y) ^ 2 := by
  have h1 := abs_sq_map_add_sub_sq_map_sub_le p (c • x) (s • y)
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hs] at h1
  have h2 := dirDeriv_add_dirDeriv_neg_nonneg p x y
  have h3 : |dirDeriv p x (-y) - dirDeriv p x y| ≤ 2 * p y := by
    have h4 := abs_dirDeriv_le p x y
    have h5 := abs_dirDeriv_le p x (-y)
    rw [map_neg_eq_map] at h5
    exact (abs_sub _ _).trans (by linarith)
  have h6 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h6
  have h7 := neg_le_of_abs_le h6
  have h8 := mul_nonneg h2 (add_nonneg (sq_nonneg (p (c • x + s • y)))
    (sq_nonneg (p (c • x - s • y))))
  linarith

private theorem map_rot_le (x y : V) (θ : ℝ) : p (cos θ • x + sin θ • y) ≤ p x + p y := by
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left (apply_nonneg p x) (abs_cos_le_one θ))
    (mul_le_of_le_one_left (apply_nonneg p y) (abs_sin_le_one θ))

private theorem abs_map_rot_sub_le (x y : V) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |p (cos h • x + sin h • y) - p x| ≤ h * (p x + p y) := by
  refine (abs_sub_map_le_sub p _ _).trans ?_
  rw [show cos h • x + sin h • y - x = (cos h - 1) • x + sin h • y by module]
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, mul_add, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc : |cos h - 1| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [cos_le_one h])]
    nlinarith [one_sub_sq_div_two_le_cos (x := h)]
  have hs : |sin h| ≤ h := (abs_sin_le_abs).trans_eq (abs_of_nonneg h0)
  gcongr

end Seminorm

/-! ### Functions of polynomial growth on the half-line -/

section Growth

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Seminorm ℝ V} {F F' : ℝ → ℝ} {C : ℝ}
  {n : ℕ}

private theorem continuous_comp_seminorm [TopologicalSpace V] (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t) : Continuous fun x ↦ F (p x) :=
  ContinuousOn.comp_continuous (s := Ici 0) (fun t ht ↦ (hF t ht).continuousWithinAt) hp
    fun x ↦ apply_nonneg p x

private theorem abs_sub_le_of_growth (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) {a b R : ℝ}
    (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R) : |F b - F a| ≤ C * (1 + R) ^ n * |b - a| := by
  have hC : 0 ≤ C := by simpa using (hF₀ 0 le_rfl).trans (hF' 0 le_rfl)
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := F') (s := Icc 0 R)
    (fun t ht ↦ (hF t ht.1).mono Icc_subset_Ici_self) (fun t ht ↦ ?_) (convex_Icc 0 R) ha hb
  rw [Real.norm_of_nonneg (hF₀ t ht.1)]
  refine (hF' t ht.1).trans ?_
  have := ht.1
  gcongr
  exact ht.2

private theorem abs_le_of_growth (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) {t : ℝ}
    (ht : 0 ≤ t) : |F t| ≤ (|F 0| + C) * (1 + t) ^ (n + 1) := by
  have hC : 0 ≤ C := by simpa using (hF₀ 0 le_rfl).trans (hF' 0 le_rfl)
  have h := abs_sub_le_of_growth hF hF₀ hF' (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [sub_zero, abs_of_nonneg ht] at h
  have h1 : (1 : ℝ) ≤ (1 + t) ^ (n + 1) := one_le_pow₀ (by linarith)
  have h2 : C * (1 + t) ^ n * t ≤ C * (1 + t) ^ (n + 1) := by
    rw [pow_succ, ← mul_assoc]
    gcongr
    linarith
  have h3 := abs_add_le (F t - F 0) (F 0)
  rw [sub_add_cancel] at h3
  nlinarith [abs_nonneg (F 0)]

private theorem abs_mul_sq_le_weight (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) {x y u w : V}
    (hu : p u ≤ p x + p y) (hw : p w ≤ p x + p y) :
    |F (p u) * p w ^ 2| ≤ (|F 0| + C) * (1 + (p x + p y)) ^ (n + 3) := by
  have hC : 0 ≤ C := by simpa using (hF₀ 0 le_rfl).trans (hF' 0 le_rfl)
  have h0 := apply_nonneg p u
  rw [abs_mul, abs_of_nonneg (sq_nonneg (p w)), show n + 3 = n + 1 + 2 by ring, pow_add,
    ← mul_assoc]
  gcongr
  · refine (abs_le_of_growth hF hF₀ hF' h0).trans ?_
    have h2 : (1 + p u) ^ (n + 1) ≤ (1 + (p x + p y)) ^ (n + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    gcongr
  · linarith

private theorem abs_slope_mul_sq_le_weight
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) (x y : V) {w : V}
    (hw : p w ≤ p x + p y) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    |h⁻¹ * ((F (p (cos h • x + sin h • -y)) - F (p x)) * p w ^ 2)| ≤
      C * (1 + (p x + p y)) ^ (n + 3) := by
  have hC : 0 ≤ C := by simpa using (hF₀ 0 le_rfl).trans (hF' 0 le_rfl)
  have hx := apply_nonneg p x
  have hy := apply_nonneg p y
  have h2 := abs_map_rot_sub_le p x (-y) h0.le h1
  have h3 := map_rot_le p x (-y) h
  rw [map_neg_eq_map] at h2 h3
  have h4 := abs_sub_le_of_growth hF hF₀ hF' (R := p x + p y) ⟨hx, by linarith⟩
    ⟨apply_nonneg p (cos h • x + sin h • -y), h3⟩
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 h0), abs_of_nonneg (sq_nonneg (p w)),
    inv_mul_le_iff₀ h0]
  calc _ ≤ C * (1 + (p x + p y)) ^ n * (h * (p x + p y)) * (p x + p y) ^ 2 := by
        gcongr
        exact h4.trans (by gcongr)
    _ = h * (C * ((1 + (p x + p y)) ^ n * (p x + p y) ^ 3)) := by ring
    _ ≤ h * (C * ((1 + (p x + p y)) ^ n * (1 + (p x + p y)) ^ 3)) := by
        have h5 : (p x + p y) ^ 3 ≤ (1 + (p x + p y)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        gcongr
    _ = _ := by rw [← pow_add]

variable (p F') in
/-- The limit of the difference quotients of the integrand of `mixedMean`. -/
private noncomputable def slopeLimit (θ : ℝ) (z : V × V) : ℝ :=
  F' (p z.1) * dirDeriv p z.1 (-z.2) * p (cos θ • z.1 + sin θ • z.2) ^ 2

private theorem tendsto_slopeLimit (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (θ : ℝ) (z : V × V) :
    Tendsto (fun h ↦ h⁻¹ * ((F (p (cos h • z.1 + sin h • -z.2)) - F (p z.1)) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2)) (𝓝[>] 0) (𝓝 (slopeLimit p F' θ z)) := by
  have h1 : HasDerivWithinAt (fun h ↦ F (p (cos h • z.1 + sin h • -z.2)))
      (F' (p z.1) * dirDeriv p z.1 (-z.2)) (Ici 0) 0 :=
    HasDerivWithinAt.comp (h₂ := F) (s' := Ici 0) 0
      (by simpa using hF (p z.1) (apply_nonneg p z.1))
      (hasDerivWithinAt_rotation p z.1 (-z.2)) fun h _ ↦ apply_nonneg p _
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h1.Ioi_of_Ici
  refine (h2.mul_const (p (cos θ • z.1 + sin θ • z.2) ^ 2)).congr fun h ↦ ?_
  simp only [slope_def_field, cos_zero, sin_zero, one_smul, zero_smul, add_zero, sub_zero]
  ring

end Growth

/-! ### The mean along a rotation of two independent copies -/

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E} {F F' : ℝ → ℝ} {C : ℝ} {n : ℕ}

private theorem integrable_weight (hp : Continuous p) (k : ℕ) :
    Integrable (fun z : E × E ↦ (1 + (p z.1 + p z.2)) ^ k) (μ.prod μ) := by
  let P : Seminorm ℝ (E × E) := p.comp (LinearMap.fst ℝ E E) + p.comp (LinearMap.snd ℝ E E)
  have hP : Continuous P := (hp.comp continuous_fst).add (hp.comp continuous_snd)
  refine memLp_one_iff_integrable.1 (memLp_comp_seminorm_of_norm_le (μ := μ.prod μ) hP
    (G := fun t ↦ (1 + t) ^ k) (C := 1) (m := k) (by fun_prop) (fun t ht ↦ ?_) ENNReal.one_ne_top)
  rw [one_mul, Real.norm_of_nonneg (by positivity)]

private theorem integrable_comp_seminorm (hp : Continuous p) {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable (fun x ↦ G (p x)) μ)
    (h : ∀ t, 0 ≤ t → |G t| ≤ C * (1 + t) ^ n) : Integrable (fun x ↦ G (p x)) μ :=
  memLp_one_iff_integrable.1 (memLp_comp_seminorm_of_norm_le hp hG h ENNReal.one_ne_top)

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
  have h1 := cos_sub (θ + h) h
  have h2 := sin_sub (θ + h) h
  rw [add_sub_cancel_right] at h1 h2
  simp only [ContinuousLinearMap.rotation_apply, cos_neg, sin_neg]
  congr 3
  · module
  · rw [h1, h2]
    module

private theorem integrable_rot_mul_sq (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) (θ h : ℝ) :
    Integrable (fun z : E × E ↦ F (p (cos h • z.1 + sin h • -z.2)) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2) (μ.prod μ) := by
  have hc := continuous_comp_seminorm hp hF
  refine ((integrable_weight hp (n + 3)).const_mul (|F 0| + C)).mono'
    (((hc.comp (by fun_prop : Continuous fun z : E × E ↦ cos h • z.1 + sin h • -z.2)).mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  refine abs_mul_sq_le_weight hF hF₀ hF' ?_ (map_rot_le p _ _ _)
  simpa only [map_neg_eq_map] using map_rot_le p z.1 (-z.2) h

private theorem continuous_mixedMean (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) :
    Continuous (mixedMean μ p F) := by
  have hc := continuous_comp_seminorm hp hF
  refine continuous_of_dominated (bound := fun z ↦ (|F 0| + C) * (1 + (p z.1 + p z.2)) ^ (n + 3))
    (fun θ ↦ ((hc.comp continuous_fst).mul (by fun_prop)).aestronglyMeasurable)
    (fun θ ↦ ae_of_all _ fun z ↦ ?_) ((integrable_weight hp (n + 3)).const_mul _)
    (ae_of_all _ fun z ↦ by fun_prop)
  exact abs_mul_sq_le_weight hF hF₀ hF' (le_add_of_nonneg_right (apply_nonneg p z.2))
    (map_rot_le p _ _ _)

private theorem integrable_slopeLimit (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) (θ : ℝ) :
    Integrable (slopeLimit p F' θ) (μ.prod μ) := by
  have hc := continuous_comp_seminorm hp hF
  refine ((integrable_weight hp (n + 3)).const_mul C).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (fun h ↦ ?_)
      (ae_of_all _ fun z ↦ tendsto_slopeLimit hF θ z)
    exact (continuous_const.mul (((hc.comp
      (by fun_prop : Continuous fun z : E × E ↦ cos h • z.1 + sin h • -z.2)).sub
        (hc.comp continuous_fst)).mul (by fun_prop))).aestronglyMeasurable
  · refine le_of_tendsto (tendsto_slopeLimit hF θ z).abs ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    exact abs_slope_mul_sq_le_weight hF hF₀ hF' z.1 z.2 (map_rot_le p _ _ _) hh.1 hh.2

private theorem hasDerivWithinAt_mixedMean (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) (θ : ℝ) :
    HasDerivWithinAt (mixedMean μ p F) (∫ z, slopeLimit p F' θ z ∂μ.prod μ) (Ici θ) θ := by
  have hc := continuous_comp_seminorm hp hF
  have hint := integrable_rot_mul_sq (μ := μ) hp hF hF₀ hF' θ
  have hlim : Tendsto (fun h ↦ ∫ z, h⁻¹ * ((F (p (cos h • z.1 + sin h • -z.2)) - F (p z.1)) *
      p (cos θ • z.1 + sin θ • z.2) ^ 2) ∂μ.prod μ) (𝓝[>] 0)
      (𝓝 (∫ z, slopeLimit p F' θ z ∂μ.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ C * (1 + (p z.1 + p z.2)) ^ (n + 3)) (.of_forall fun h ↦ ?_) ?_
      ((integrable_weight hp (n + 3)).const_mul C)
      (ae_of_all _ fun z ↦ tendsto_slopeLimit hF θ z)
    · exact (continuous_const.mul (((hc.comp
        (by fun_prop : Continuous fun z : E × E ↦ cos h • z.1 + sin h • -z.2)).sub
          (hc.comp continuous_fst)).mul (by fun_prop))).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
      exact ae_of_all _ fun z ↦
        abs_slope_mul_sq_le_weight hF hF₀ hF' z.1 z.2 (map_rot_le p _ _ _) hh.1 hh.2
  have hsub : Tendsto (fun t ↦ t - θ) (𝓝[>] θ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right θ).tendsto' θ 0 (sub_self θ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Ioi.1 ht)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine (hlim.comp hsub).congr fun t ↦ ?_
  have h0 := mixedMean_add (μ := μ) hμ hp hc θ 0
  have ht := mixedMean_add (μ := μ) hμ hp hc θ (t - θ)
  rw [add_zero] at h0
  rw [add_sub_cancel] at ht
  rw [slope_def_field, div_eq_inv_mul, ht, h0, ← integral_sub (hint _) (hint _),
    ← integral_const_mul, Function.comp_apply]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [cos_zero, sin_zero, one_smul, zero_smul, add_zero]
  ring

private theorem integrable_mul_deriv_comp (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) :
    Integrable (fun x ↦ p x * F' (p x)) μ := by
  refine integrable_comp_seminorm (n := n + 1) (C := C) hp (G := fun t ↦ t * F' t) ?_
    fun t ht ↦ ?_
  · have heq : (fun x ↦ p x * F' (p x)) = fun x ↦ p x * deriv F (p x) := by
      funext x
      rcases (apply_nonneg p x).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [((hF _ h.le).hasDerivAt (Ici_mem_nhds h)).deriv]
    rw [heq]
    exact (hp.measurable.mul ((measurable_deriv F).comp hp.measurable)).aestronglyMeasurable
  · rw [abs_of_nonneg (mul_nonneg ht (hF₀ t ht)), pow_succ', mul_left_comm]
    exact mul_le_mul (by linarith) (hF' t ht) (hF₀ t ht) (by linarith)

private theorem neg_le_integral_slopeLimit (hμ : μ[id] = 0) (hp : Continuous p)
    (hF : ∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    (hF₀ : ∀ t, 0 ≤ t → 0 ≤ F' t) (hF' : ∀ t, 0 ≤ t → F' t ≤ C * (1 + t) ^ n) {θ : ℝ}
    (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) :
    -(2 * cos θ * sin θ * ((∫ x, p x * F' (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ)) ≤
      ∫ z, slopeLimit p F' θ z ∂μ.prod μ := by
  have hneg : MeasurePreserving (fun z : E × E ↦ (z.1, -z.2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod ⟨measurable_neg, map_neg_eq_self μ hμ⟩
  have hint := integrable_slopeLimit (μ := μ) hp hF hF₀ hF' θ
  have hint' : Integrable (fun z : E × E ↦ slopeLimit p F' θ (z.1, -z.2)) (μ.prod μ) :=
    (hneg.integrable_comp hint.aestronglyMeasurable).2 hint
  have heq : ∫ z, slopeLimit p F' θ (z.1, -z.2) ∂μ.prod μ = ∫ z, slopeLimit p F' θ z ∂μ.prod μ := by
    rw [← integral_map hneg.measurable.aemeasurable
      (by rw [hneg.map_eq]; exact hint.aestronglyMeasurable), hneg.map_eq]
  have hprod := (integrable_mul_deriv_comp (μ := μ) hp hF hF₀ hF').mul_prod
    (integrable_seminorm_pow (μ := μ) hp 2)
  have key := integral_mono ((hprod.const_mul (4 * cos θ * sin θ)).neg) (hint.add hint')
    fun z ↦ by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_dirDeriv_mul_sq_add p z.1 z.2 hc hs)
        (hF₀ (p z.1) (apply_nonneg p _))
      simp only [Pi.neg_apply, Pi.add_apply, slopeLimit, neg_neg, smul_neg, ← sub_eq_add_neg]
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
  set K := (∫ x, p x * F' (p x) ∂μ) * ∫ x, p x ^ 2 ∂μ
  have hB (θ : ℝ) : HasDerivAt (fun θ ↦ -mixedMean μ p F 0 + K * sin θ ^ 2)
      (2 * cos θ * sin θ * K) θ := by
    refine ((((hasDerivAt_sin θ).pow 2).const_mul K).const_add _).congr_deriv ?_
    push_cast
    ring
  have h := image_le_of_deriv_right_le_deriv_boundary (f := fun θ ↦ -mixedMean μ p F θ) (a := 0)
    (b := π / 2) (continuous_mixedMean hp hF hF₀ hF').neg.continuousOn
    (fun θ _ ↦ (hasDerivWithinAt_mixedMean hμ hp hF hF₀ hF' θ).neg) (by simp)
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
  have hc := continuous_comp_seminorm hp hF
  have h1 : Integrable (fun x ↦ F (p x)) μ :=
    integrable_comp_seminorm hp hc.aestronglyMeasurable
      fun t ht ↦ abs_le_of_growth hF hF₀ hF' ht
  have h2 : Integrable (fun x ↦ F (p x) * p x ^ 2) μ := by
    refine integrable_comp_seminorm (G := fun t ↦ F t * t ^ 2) (C := |F 0| + C)
      (n := n + 3) hp (hc.mul (by fun_prop)).aestronglyMeasurable fun t ht ↦ ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg t), show n + 3 = n + 1 + 2 by ring, pow_add, ← mul_assoc]
    exact mul_le_mul (abs_le_of_growth hF hF₀ hF' ht) (pow_le_pow_left₀ ht (by linarith) 2)
      (sq_nonneg t) ((abs_nonneg _).trans (abs_le_of_growth hF hF₀ hF' ht))
  have h3 := integrable_mul_deriv_comp (μ := μ) hp hF hF₀ hF'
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
