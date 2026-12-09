/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Field
import TauCeti.MeasureTheory.Measure.ResolventTransform.Real

/-!
# The secular equation of a spike outside the semicircle support

Let `m(x) = ∫ (t - x)⁻¹ d(semicircleReal a v)(t)` be the real resolvent transform of the semicircle
law with centre `a` and variance `v` at a real point `x` outside its support
`[a - 2√v, a + 2√v]`. This file proves the deterministic facts behind the outliers of a rank-one
spiked Wigner matrix `H + θ u uᴴ`. By `Matrix.IsHermitian.mem_spectrum_add_smul_vecMulVec_iff`, a
real `x` off the spectrum of `H` is an eigenvalue of `H + θ u uᴴ` exactly when
`1 + θ ∑ⱼ |(Uᴴ u)ⱼ|² / (λⱼ - x) = 0`; the sum is the real transform of the spectral measure of `H`
in the state `u`, so the limiting secular equation is `1 + θ m(x) = 0`, and the limiting squared
overlap of the outlier eigenvector with `u` is `(θ² m'(x))⁻¹`
(`Matrix.IsHermitian.norm_star_dotProduct_sq_eq_inv`).

Above the upper edge, `m` is the root of `v m² + (x - a) m + 1 = 0` that vanishes at infinity,
namely `2 v m(x) + (x - a) = √((x - a)² - 4 v)`; it is negative, strictly increasing and larger
than `-1 / √v`. Consequently the limiting secular equation has a solution above the edge exactly
when `θ > √v`, and the solution is then `ρ(θ) = a + θ + v / θ`; the sign of `1 + θ m(x)` changes
there and nowhere else. Reflecting the law through its centre (`m_{-a,v}(-x) = -m_{a,v}(x)`)
gives the same statements below the lower edge for `θ < -√v`, with the same outlier location
`ρ(θ)`. At `ρ(θ)`, `|θ| > √v`, the transform is `-θ⁻¹` and its derivative is `(θ² - v)⁻¹`, so
`(θ² m'(ρ(θ)))⁻¹ = 1 - v / θ²`. For the standard law (`a = 0`, `v = 1`) these are the threshold
`|θ| = 1`, the outlier location `θ + 1 / θ` and the squared overlap `1 - 1 / θ²` of a spiked
Wigner matrix.

## Main results

* `TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support`:
  the quadratic equation of the real transform off the support.
* `TauCeti.Probability.two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt`,
  `TauCeti.Probability.two_mul_mul_resolventTransform_semicircleReal_add_eq_neg_sqrt`: the choice
  of root above and below the support.
* `TauCeti.Probability.hasDerivAt_resolventTransform_semicircleReal_of_lt`,
  `TauCeti.Probability.strictMonoOn_resolventTransform_semicircleReal`: the derivative
  `m'(x) = -m(x) / √((x - a)² - 4 v)` and the monotonicity of `m` above the edge.
* `TauCeti.Probability.resolventTransform_semicircleReal_neg`,
  `TauCeti.Probability.neg_one_lt_sqrt_mul_resolventTransform_semicircleReal`,
  `TauCeti.Probability.resolventTransform_semicircleReal_pos`: the bounds `-1 < √v m(x) < 0` above
  the edge and `0 < m(x)` below it.
* `TauCeti.Probability.resolventTransform_semicircleReal_neg_neg`: reflection through the centre.
* `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_eq_zero_iff`,
  `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_pos_iff`,
  `TauCeti.Probability.one_add_mul_resolventTransform_semicircleReal_neg_iff`, and their
  `_of_lt_sub` forms below the lower edge: the limiting secular equation of a spike and its sign.
* `TauCeti.Probability.resolventTransform_semicircleReal_add_add_div`: the value `-θ⁻¹` of the
  transform at the outlier location.
* `TauCeti.Probability.deriv_resolventTransform_semicircleReal_add_add_div`,
  `TauCeti.Probability.inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div`: the
  derivative at the outlier location and the limiting squared overlap.

## Implementation notes

The layout follows `TauCeti.Probability.Distributions.MarchenkoPastur.Spike`, the analogue for a
spiked sample covariance. The real transform `2 v m(x) + (x - a)` is continuous on the half-line
above the edge and its square is `(x - a)² - 4 v > 0`, so it has constant sign there
(`IsPreconnected.eq_or_eq_neg_of_sq_eq`); far from the edge the bound `m(x) ≥ -1 / (x - a - 2√v)`
makes it positive.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, §3.1.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, §2.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped NNReal

namespace TauCeti.Probability

variable {a : ℝ} {v : ℝ≥0} {x θ : ℝ}

/-! ### Above the upper edge -/

/-- The real resolvent transform of `semicircleReal a v` satisfies
`v * (m * m) + (x - a) * m + 1 = 0` at every real point off the support. -/
theorem resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (hx : x ∉ (semicircleReal a v).support) :
    (v : ℝ) * (resolventTransform (semicircleReal a v) x *
      resolventTransform (semicircleReal a v) x) +
      (x - a) * resolventTransform (semicircleReal a v) x + 1 = 0 := by
  rw [support_semicircleReal] at hx
  have hz : (x : ℂ) ∉ ((↑) : ℝ → ℂ) '' Icc (a - 2 * √(v : ℝ)) (a + 2 * √(v : ℝ)) := by
    rintro ⟨y, hy, hyx⟩
    exact hx (Complex.ofReal_injective hyx ▸ hy)
  have h := resolventTransform_semicircleReal_quadratic_eq_zero hz
  rw [Measure.resolventTransform_ofReal] at h
  exact_mod_cast h

/-- A real point above the upper edge `a + 2√v` is off the support of `semicircleReal a v`. -/
private lemma notMem_support_semicircleReal_of_lt (hx : a + 2 * √(v : ℝ) < x) :
    x ∉ (semicircleReal a v).support := by
  rw [support_semicircleReal]
  exact fun h ↦ h.2.not_gt hx

/-- Above the upper edge `a + 2√v`, the discriminant `(x - a)² - 4 v` is positive. -/
private lemma four_mul_lt_sq_sub (hx : a + 2 * √(v : ℝ) < x) : 4 * (v : ℝ) < (x - a) ^ 2 := by
  have h0 := Real.sqrt_nonneg (v : ℝ)
  have h1 := Real.sq_sqrt v.coe_nonneg
  nlinarith

/-- The real transform of `semicircleReal a v` is differentiable above the upper edge. -/
private lemma differentiableAt_resolventTransform_semicircleReal (hx : a + 2 * √(v : ℝ) < x) :
    DifferentiableAt ℝ (resolventTransform (semicircleReal a v)) x :=
  (hasDerivAt_resolventTransform x
    (by simpa using notMem_support_semicircleReal_of_lt hx)).differentiableAt

/-- Above the upper edge `a + 2√v`, the real transform `m` of `semicircleReal a v` is the root of
`v m² + (x - a) m + 1 = 0` that vanishes at infinity:
`2 v m(x) + (x - a) = √((x - a)² - 4 v)`. -/
theorem two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt
    (hx : a + 2 * √(v : ℝ) < x) :
    2 * v * resolventTransform (semicircleReal a v) x + (x - a) = √((x - a) ^ 2 - 4 * v) := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  set S := Ioi (a + 2 * √(v : ℝ))
  have hf : ContinuousOn (fun y ↦ 2 * v * m y + (y - a)) S := fun y hy ↦
    (((differentiableAt_resolventTransform_semicircleReal hy).continuousAt.const_mul _).add
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hg : ContinuousOn (fun y ↦ √((y - a) ^ 2 - 4 * v)) S := by fun_prop
  have hsq : EqOn ((fun y ↦ 2 * v * m y + (y - a)) ^ 2) ((fun y ↦ √((y - a) ^ 2 - 4 * v)) ^ 2)
      S := fun y hy ↦ by
    have hq := resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
      (notMem_support_semicircleReal_of_lt hy)
    simp only [Pi.pow_apply]
    rw [Real.sq_sqrt (by linarith [four_mul_lt_sq_sub hy])]
    linear_combination 4 * (v : ℝ) * hq
  have hne : ∀ {y}, y ∈ S → √((y - a) ^ 2 - 4 * v) ≠ 0 := fun hy ↦
    (Real.sqrt_pos.2 (by linarith [four_mul_lt_sq_sub hy])).ne'
  refine ((isPreconnected_Ioi.eq_or_eq_neg_of_sq_eq hf hg hsq hne).resolve_right fun hneg ↦ ?_) hx
  -- Far from the edge, the lower bound `m(y) ≥ -1 / (y - a - 2√v)` makes the left side positive.
  set y := a + 2 * √(v : ℝ) + (2 * v + 1)
  have hy : y ∈ S := lt_add_of_pos_right _ (by positivity)
  have hb : ∀ᵐ t ∂semicircleReal a v, t ≤ a + 2 * √(v : ℝ) := by
    filter_upwards [ae_mem_Icc_semicircleReal a v] with t ht using ht.2
  have hm := neg_div_sub_le_resolventTransform_of_ae_le hb hy
  rw [probReal_univ, show y - (a + 2 * √(v : ℝ)) = 2 * v + 1 by simp only [y]; ring] at hm
  have hc : 2 * (v : ℝ) * (1 / (2 * v + 1)) + 1 / (2 * v + 1) = 1 := by field_simp
  have ht : 0 < 1 / (2 * (v : ℝ) + 1) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * v)
  have hpos : 0 < 2 * v * m y + (y - a) := by
    simp only [y]
    nlinarith [Real.sqrt_nonneg (v : ℝ), v.coe_nonneg]
  have := hneg hy
  simp only [Pi.neg_apply] at this
  linarith [Real.sqrt_nonneg ((y - a) ^ 2 - 4 * v)]

/-- Above the upper edge the real transform of `semicircleReal a v` is negative. -/
theorem resolventTransform_semicircleReal_neg (hx : a + 2 * √(v : ℝ) < x) :
    resolventTransform (semicircleReal a v) x < 0 := by
  have hb : ∀ᵐ t ∂semicircleReal a v, t ≤ a + 2 * √(v : ℝ) := by
    filter_upwards [ae_mem_Icc_semicircleReal a v] with t ht using ht.2
  refine (resolventTransform_nonpos_of_ae_le hb hx).lt_of_ne fun h ↦ ?_
  have hq := resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (notMem_support_semicircleReal_of_lt hx)
  rw [h] at hq
  norm_num at hq

/-- Above the upper edge the real transform of `semicircleReal a v` exceeds `-1 / √v`, written
`-1 < √v m(x)` so that it also covers `v = 0`. -/
theorem neg_one_lt_sqrt_mul_resolventTransform_semicircleReal (hx : a + 2 * √(v : ℝ) < x) :
    -1 < √(v : ℝ) * resolventTransform (semicircleReal a v) x := by
  set m := resolventTransform (semicircleReal a v) x
  rcases (Real.sqrt_nonneg (v : ℝ)).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    norm_num
  have hvv := Real.mul_self_sqrt v.coe_nonneg
  have hD := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx
  -- `√((x - a)² - 4 v) > x - a - 2√v`, since the difference of squares is `4√v (x - a - 2√v)`.
  have hkey : x - a - 2 * √(v : ℝ) < √((x - a) ^ 2 - 4 * v) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * √(v : ℝ))]

/-- Above the upper edge the real transform `m` of `semicircleReal a v` has derivative
`m'(x) = -m(x) / √((x - a)² - 4 v)`. -/
theorem hasDerivAt_resolventTransform_semicircleReal_of_lt (hx : a + 2 * √(v : ℝ) < x) :
    HasDerivAt (resolventTransform (semicircleReal a v))
      (-resolventTransform (semicircleReal a v) x / √((x - a) ^ 2 - 4 * v)) x := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  have hd := (differentiableAt_resolventTransform_semicircleReal hx).hasDerivAt
  have hΦ := ((hd.mul hd).const_mul (v : ℝ)).add (((hasDerivAt_id' x).sub_const a).mul hd)
    |>.add_const 1
  have h0 : HasDerivAt (fun y ↦ (v : ℝ) * (m y * m y) + (y - a) * m y + 1) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
        (notMem_support_semicircleReal_of_lt hy)
  have huniq := hΦ.unique h0
  have hD := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx
  have hDpos : 0 < √((x - a) ^ 2 - 4 * v) :=
    Real.sqrt_pos.2 (by linarith [four_mul_lt_sq_sub hx])
  have hderiv : deriv m x = -m x / √((x - a) ^ 2 - 4 * v) := by
    rw [eq_div_iff hDpos.ne', ← hD]
    linear_combination huniq
  rwa [hderiv] at hd

/-- The real transform of `semicircleReal a v` is strictly increasing above the upper edge. -/
theorem strictMonoOn_resolventTransform_semicircleReal :
    StrictMonoOn (resolventTransform (semicircleReal a v)) (Ioi (a + 2 * √(v : ℝ))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun y hy ↦
    (hasDerivAt_resolventTransform_semicircleReal_of_lt hy).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt hy).deriv]
  exact div_pos (neg_pos.2 (resolventTransform_semicircleReal_neg hy))
    (Real.sqrt_pos.2 (by linarith [four_mul_lt_sq_sub hy]))

/-- For `θ > √v`, the outlier location `a + θ + v / θ` lies above the upper edge `a + 2√v`. -/
theorem add_two_mul_sqrt_lt_add_add_div (hθ : √(v : ℝ) < θ) :
    a + 2 * √(v : ℝ) < a + θ + v / θ := by
  have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
  have hvv := Real.sq_sqrt v.coe_nonneg
  have h : (2 * √(v : ℝ) - θ) * θ < v := by nlinarith [sq_pos_of_pos (sub_pos.2 hθ)]
  have := (lt_div_iff₀ hθ0).2 h
  linarith

/-- **The limiting secular equation of a spike.** Above the upper edge `a + 2√v`, the equation
`1 + θ m(x) = 0` for the real transform `m` of `semicircleReal a v` holds exactly when `θ > √v`
and `x = a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_eq_zero_iff (hx : a + 2 * √(v : ℝ) < x) :
    1 + θ * resolventTransform (semicircleReal a v) x = 0 ↔
      √(v : ℝ) < θ ∧ x = a + θ + v / θ := by
  set m := resolventTransform (semicircleReal a v) x
  have hq := resolventTransform_semicircleReal_quadratic_eq_zero_of_notMem_support
    (notMem_support_semicircleReal_of_lt hx)
  have hD := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt hx
  have hDpos : 0 < √((x - a) ^ 2 - 4 * v) :=
    Real.sqrt_pos.2 (by linarith [four_mul_lt_sq_sub hx])
  have hm := resolventTransform_semicircleReal_neg hx
  constructor
  · intro h
    have h1 : θ * m = -1 := by linarith
    have hθ0 : 0 < θ := by
      by_contra! hθ
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hθ hm.le]
    have h2 : (v : ℝ) - (x - a) * θ + θ ^ 2 = 0 := by
      linear_combination θ ^ 2 * hq - (v * (θ * m - 1) + (x - a) * θ) * h1
    have h3 : θ * (2 * v * m + (x - a)) = θ ^ 2 - v := by
      linear_combination 2 * (v : ℝ) * h1 - h2
    rw [hD] at h3
    refine ⟨(Real.sqrt_lt' hθ0).2 (by nlinarith [mul_pos hθ0 hDpos]), ?_⟩
    have h4 : (v : ℝ) / θ = x - a - θ := by
      rw [div_eq_iff hθ0.ne']
      linear_combination h2
    linarith
  · rintro ⟨hθ, hxe⟩
    have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
    have hvθ : (v : ℝ) < θ ^ 2 := (Real.sqrt_lt' hθ0).1 hθ
    have hs : (x - a) * θ = θ ^ 2 + v := by
      rw [hxe]
      field_simp
      ring
    have hfac : (θ * m + 1) * (v * m + θ) = 0 := by linear_combination θ * hq - m * hs
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    -- The other root would make `√((x - a)² - 4 v) = (v - θ²) / θ` negative.
    have h5 : θ * (2 * v * m + (x - a)) = v - θ ^ 2 := by
      linear_combination 2 * θ * h + hs
    rw [hD] at h5
    nlinarith [mul_nonneg hθ0.le (Real.sqrt_nonneg ((x - a) ^ 2 - 4 * v))]

/-- **The sign of the secular function above the edge.** Above the upper edge `a + 2√v`,
`1 + θ m(x)` is positive exactly when `θ ≤ √v` or `x` exceeds the outlier location
`a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_pos_iff (hx : a + 2 * √(v : ℝ) < x) :
    0 < 1 + θ * resolventTransform (semicircleReal a v) x ↔
      θ ≤ √(v : ℝ) ∨ a + θ + v / θ < x := by
  set m : ℝ → ℝ := resolventTransform (semicircleReal a v)
  rcases le_or_gt θ √(v : ℝ) with hθ | hθ
  · -- Below the threshold, `θ m(x) ≥ √v m(x) > -1`.
    refine iff_of_true ?_ (.inl hθ)
    have := mul_le_mul_of_nonpos_right hθ (resolventTransform_semicircleReal_neg hx).le
    linarith [neg_one_lt_sqrt_mul_resolventTransform_semicircleReal hx]
  have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
  have hρ := add_two_mul_sqrt_lt_add_add_div (a := a) hθ
  have hmρ : θ * m (a + θ + v / θ) = -1 := by
    have := (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hρ).2 ⟨hθ, rfl⟩
    linarith
  rw [or_iff_right (not_le.2 hθ), ← strictMonoOn_resolventTransform_semicircleReal.lt_iff_lt hρ hx]
  constructor
  · intro h
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle hθ0.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h hθ0]

/-- Above the upper edge `a + 2√v`, `1 + θ m(x)` is negative exactly when `θ > √v` and `x` lies
below the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_neg_iff (hx : a + 2 * √(v : ℝ) < x) :
    1 + θ * resolventTransform (semicircleReal a v) x < 0 ↔
      √(v : ℝ) < θ ∧ x < a + θ + v / θ := by
  constructor
  · intro h
    have hθ : √(v : ℝ) < θ := by
      by_contra! hθ
      exact lt_asymm h ((one_add_mul_resolventTransform_semicircleReal_pos_iff hx).2 (.inl hθ))
    refine ⟨hθ, lt_of_not_ge fun hle ↦ ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_asymm h ((one_add_mul_resolventTransform_semicircleReal_pos_iff hx).2 (.inr hlt))
    · exact h.ne ((one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hx).2 ⟨hθ, heq.symm⟩)
  · rintro ⟨hθ, hlt⟩
    rcases lt_trichotomy (1 + θ * resolventTransform (semicircleReal a v) x) 0 with h | h | h
    · exact h
    · exact absurd ((one_add_mul_resolventTransform_semicircleReal_eq_zero_iff hx).1 h).2 hlt.ne
    · rcases (one_add_mul_resolventTransform_semicircleReal_pos_iff hx).1 h with h' | h'
      · exact absurd hθ (not_lt.2 h')
      · exact absurd hlt (not_lt.2 h'.le)

/-! ### Below the lower edge -/

/-- **Reflection.** The real transform of `semicircleReal (-a) v` at `-x` is the negative of the
real transform of `semicircleReal a v` at `x`. -/
theorem resolventTransform_semicircleReal_neg_neg (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    resolventTransform (semicircleReal (-a) v) (-x) =
      -resolventTransform (semicircleReal a v) x := by
  have h := map_affine_semicircleReal a 0 (-1) v
  simp only [zero_add, neg_one_mul, neg_one_sq, Real.toNNReal_one, one_mul] at h
  rw [← h, Measure.resolventTransform_map_neg]

/-- Below the lower edge `a - 2√v`, the real transform `m` of `semicircleReal a v` satisfies
`2 v m(x) + (x - a) = -√((x - a)² - 4 v)`. -/
theorem two_mul_mul_resolventTransform_semicircleReal_add_eq_neg_sqrt
    (hx : x < a - 2 * √(v : ℝ)) :
    2 * v * resolventTransform (semicircleReal a v) x + (x - a) = -√((x - a) ^ 2 - 4 * v) := by
  have h := two_mul_mul_resolventTransform_semicircleReal_add_eq_sqrt (a := -a) (v := v)
    (x := -x) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, show (-x - -a) ^ 2 = (x - a) ^ 2 by ring] at h
  linarith

/-- Below the lower edge the real transform of `semicircleReal a v` is positive. -/
theorem resolventTransform_semicircleReal_pos (hx : x < a - 2 * √(v : ℝ)) :
    0 < resolventTransform (semicircleReal a v) x := by
  have h := resolventTransform_semicircleReal_neg (a := -a) (v := v) (x := -x) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg] at h
  linarith

/-- For `θ < -√v`, the outlier location `a + θ + v / θ` lies below the lower edge `a - 2√v`. -/
theorem add_add_div_lt_sub_two_mul_sqrt (hθ : θ < -√(v : ℝ)) :
    a + θ + v / θ < a - 2 * √(v : ℝ) := by
  have h := add_two_mul_sqrt_lt_add_add_div (a := -a) (v := v) (θ := -θ) (by linarith)
  rw [div_neg] at h
  linarith

/-- **The limiting secular equation of a negative spike.** Below the lower edge `a - 2√v`, the
equation `1 + θ m(x) = 0` for the real transform `m` of `semicircleReal a v` holds exactly when
`θ < -√v` and `x = a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_eq_zero_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    1 + θ * resolventTransform (semicircleReal a v) x = 0 ↔
      θ < -√(v : ℝ) ∧ x = a + θ + v / θ := by
  have h := one_add_mul_resolventTransform_semicircleReal_eq_zero_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Below the lower edge `a - 2√v`, `1 + θ m(x)` is positive exactly when `θ ≥ -√v` or `x` lies
below the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_pos_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    0 < 1 + θ * resolventTransform (semicircleReal a v) x ↔
      -√(v : ℝ) ≤ θ ∨ x < a + θ + v / θ := by
  have h := one_add_mul_resolventTransform_semicircleReal_pos_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro (h1 | h1) <;> [left; right; left; right] <;> linarith

/-- Below the lower edge `a - 2√v`, `1 + θ m(x)` is negative exactly when `θ < -√v` and `x`
exceeds the outlier location `a + θ + v / θ`. -/
theorem one_add_mul_resolventTransform_semicircleReal_neg_iff_of_lt_sub
    (hx : x < a - 2 * √(v : ℝ)) :
    1 + θ * resolventTransform (semicircleReal a v) x < 0 ↔
      θ < -√(v : ℝ) ∧ a + θ + v / θ < x := by
  have h := one_add_mul_resolventTransform_semicircleReal_neg_iff (a := -a) (v := v)
    (x := -x) (θ := -θ) (by linarith)
  rw [resolventTransform_semicircleReal_neg_neg, neg_mul_neg, div_neg] at h
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### The outlier location -/

/-- At the outlier location `a + θ + v / θ`, `|θ| > √v`, the real transform of
`semicircleReal a v` equals `-θ⁻¹`. -/
theorem resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    resolventTransform (semicircleReal a v) (a + θ + v / θ) = -θ⁻¹ := by
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hθ
    exact (Real.sqrt_nonneg _).not_gt hθ
  have h : 1 + θ * resolventTransform (semicircleReal a v) (a + θ + v / θ) = 0 := by
    rcases lt_abs.1 hθ with hθ | hθ
    · exact (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff
        (add_two_mul_sqrt_lt_add_add_div hθ)).2 ⟨hθ, rfl⟩
    · exact (one_add_mul_resolventTransform_semicircleReal_eq_zero_iff_of_lt_sub
        (add_add_div_lt_sub_two_mul_sqrt (by linarith))).2 ⟨by linarith, rfl⟩
  rw [← mul_right_inj' hθ0, mul_neg, mul_inv_cancel₀ hθ0]
  linarith

/-- The derivative at an outlier location above the upper edge, `θ > √v`. -/
private lemma deriv_resolventTransform_semicircleReal_add_add_div_of_sqrt_lt
    (hθ : √(v : ℝ) < θ) :
    deriv (resolventTransform (semicircleReal a v)) (a + θ + v / θ) = (θ ^ 2 - v)⁻¹ := by
  have hθ0 : 0 < θ := (Real.sqrt_nonneg _).trans_lt hθ
  have hvθ : (v : ℝ) < θ ^ 2 := (Real.sqrt_lt' hθ0).1 hθ
  rw [(hasDerivAt_resolventTransform_semicircleReal_of_lt
    (add_two_mul_sqrt_lt_add_add_div (a := a) hθ)).deriv,
    resolventTransform_semicircleReal_add_add_div (by rwa [abs_of_pos hθ0])]
  have hsq : (a + θ + v / θ - a) ^ 2 - 4 * v = ((θ ^ 2 - v) / θ) ^ 2 := by
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hθ0.le)]
  have hne : θ ^ 2 - (v : ℝ) ≠ 0 := by linarith
  field_simp

/-- At the outlier location `a + θ + v / θ`, `|θ| > √v`, the derivative of the real transform of
`semicircleReal a v` is `(θ² - v)⁻¹`. -/
theorem deriv_resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    deriv (resolventTransform (semicircleReal a v)) (a + θ + v / θ) = (θ ^ 2 - v)⁻¹ := by
  rcases lt_abs.1 hθ with hθ | hθ
  · exact deriv_resolventTransform_semicircleReal_add_add_div_of_sqrt_lt hθ
  -- Reflect: `m_{a,v}(y) = -m_{-a,v}(-y)`, and `-θ > √v`.
  have hfun : (resolventTransform (semicircleReal a v) : ℝ → ℝ) =
      -fun y : ℝ ↦ resolventTransform (semicircleReal (-a) v) (-y) := by
    ext y
    rw [Pi.neg_apply, resolventTransform_semicircleReal_neg_neg, neg_neg]
  have h := deriv_resolventTransform_semicircleReal_add_add_div_of_sqrt_lt (a := -a) (v := v) hθ
  rw [hfun, deriv.neg, deriv_comp_neg, neg_neg,
    show -(a + θ + v / θ) = -a + -θ + v / -θ by rw [div_neg]; ring, h, neg_sq]

/-- **The limiting squared overlap of a spike.** At the outlier location `a + θ + v / θ`,
`|θ| > √v`, the quantity `(θ² m'(a + θ + v / θ))⁻¹` equals `1 - v / θ²`. -/
theorem inv_sq_mul_deriv_resolventTransform_semicircleReal_add_add_div (hθ : √(v : ℝ) < |θ|) :
    (θ ^ 2 * deriv (resolventTransform (semicircleReal a v)) (a + θ + v / θ))⁻¹ =
      1 - v / θ ^ 2 := by
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hθ
    exact (Real.sqrt_nonneg _).not_gt hθ
  rw [deriv_resolventTransform_semicircleReal_add_add_div hθ]
  field_simp

end TauCeti.Probability
