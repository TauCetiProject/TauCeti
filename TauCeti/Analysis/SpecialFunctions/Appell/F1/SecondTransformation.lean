/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Gauss
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Appell.F1.Joint

/-!
# The transformation of Appell's `F₁` under `(x, y) ↦ (x / (x - 1), (y - x) / (1 - x))`

For all complex parameters,

```text
𝐅₁(α; β, β′; γ; x, y) = (1 − x)^{−α} 𝐅₁(α; γ − β − β′, β′; γ; x/(x − 1), (y − x)/(1 − x))
```

with the principal power (DLMF 16.16.8, second equality; Matsumoto, Prop. 3.7.1(2)), for `(x, y)` in
the connected component of the origin in the set
`{(x, y) ∈ appellDomain1 | (1 - y) / (1 - x) ∈ slitPlane}`, on which both sides are analytic. At
`γ = β + β′` the first of the new parameters `γ - β - β′`, `β′` is `0`, and `F₁` reduces to Gauss's
function: after an exchange of the variables,

```text
𝐅₁(α; β, β′; β + β′; x, y) = (1 − y)^{−α} 𝐅(α, β; β + β′; (x − y)/(1 − y))
```

(DLMF 16.16.1; Matsumoto, §3.12).

For real `x < 1` the substitution `u = v / (1 - x + x v)` maps `[0, 1]` to itself and proves the
transformation for Euler's integral `Complex.appellF1EulerIntegral`, for every complex `y`. Joint
holomorphy of `𝐅₁` in the parameters extends it from `0 < re α < re γ` to all parameters, and the
identity theorem extends it to complex `x`, first near the origin and then to the component.

## Main results

* `Complex.appellF1EulerIntegral_transform_16_16_8_snd`: the transformation of Euler's integral for
  real `x < 1`, and `Complex.regularizedAppellF1_transform_16_16_8_snd_ofReal`, that of `𝐅₁`.
* `Complex.regularizedAppellF1_transform_16_16_8_snd`, `Complex.appellF1_transform_16_16_8_snd`: the
  transformation of `𝐅₁`, for all parameters, including the poles of `Γ(γ)`, and of
  `F₁ = Γ(γ) 𝐅₁`.
* `Complex.regularizedAppellF1_reduction_16_16_1`, `Complex.appellF1_reduction_16_16_1`: the
  reduction to Gauss's function at `γ = β + β′`, for `𝐅₁` and for `F₁`.

## References

* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, 16.16.1 and 16.16.8,
  <https://dlmf.nist.gov/16.16>.
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Prop. 3.7.1(2), p. 90, and §3.12, p. 97.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Euler's integral -/

/-- The integrand of Euler's integral for `F₁`, at a point where `u = v / (p w)`,
`1 - u = (1 - v) / w`, `1 - x u = 1 / w` and `1 - y u = q / w`, times the factor `p⁻¹ w⁻²`, is
`p^{-α}` times the integrand with the parameters `(α; γ - β - β′, β′; γ)` at `v`. -/
private theorem eulerIntegrand_substitution (a b b' c : ℂ) {p w : ℝ} (v : ℝ) (q : ℂ)
    (hp : 0 < p) (hw : 0 < w) :
    ((p⁻¹ * w⁻¹ ^ 2 : ℝ) : ℂ) * (((v * p⁻¹ * w⁻¹ : ℝ) : ℂ) ^ (a - 1) *
        (((1 - v) * w⁻¹ : ℝ) : ℂ) ^ (c - a - 1) *
        (((w⁻¹ : ℝ) : ℂ) ^ (-b) * (((w⁻¹ : ℝ) : ℂ) * q) ^ (-b'))) =
      (p : ℂ) ^ (-a) * ((v : ℂ) ^ (a - 1) * ((1 - v : ℝ) : ℂ) ^ (c - a - 1) *
        ((w : ℂ) ^ (-(c - b - b')) * q ^ (-b'))) := by
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have hinv {r : ℝ} (hr : 0 < r) (s : ℂ) : ((r⁻¹ : ℝ) : ℂ) ^ s = (r : ℂ) ^ (-s) := by
    rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
      cpow_neg]
  rw [ofReal_mul, ofReal_mul (v * p⁻¹), mul_ofReal_cpow _ (inv_pos.2 hw).le, ofReal_mul v,
    mul_ofReal_cpow _ (inv_pos.2 hp).le, ofReal_mul (1 - v), mul_ofReal_cpow _ (inv_pos.2 hw).le,
    ofReal_mul_cpow (inv_pos.2 hw).le]
  simp only [hinv hp, hinv hw]
  have hP : (p : ℂ) ^ (-a) = ((p⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ (-(a - 1)) := by
    rw [← cpow_one ((p⁻¹ : ℝ) : ℂ), hinv hp, ← cpow_add _ _ hp0]
    ring_nf
  have hW : (w : ℂ) ^ (-(c - b - b')) = ((w⁻¹ ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ (-(a - 1)) *
      (w : ℂ) ^ (-(c - a - 1)) * (w : ℂ) ^ (- -b) * (w : ℂ) ^ (- -b') := by
    rw [ofReal_pow, ← cpow_ofNat, hinv hw, ← cpow_add _ _ hw0, ← cpow_add _ _ hw0,
      ← cpow_add _ _ hw0, ← cpow_add _ _ hw0]
    ring_nf
  rw [hP, hW]
  ring

/-- The substitution `u = v / (1 - x + x v)` in the integrand of Euler's integral for `F₁`,
including the absolute value of its derivative. -/
private theorem abs_deriv_smul_eulerIntegrand_eq (a b b' c : ℂ) {x : ℝ} (hx : x < 1) (y : ℂ)
    {v : ℝ} (hD : 0 < 1 - x + x * v) :
    |(1 - x) / (1 - x + x * v) ^ 2| • (((v / (1 - x + x * v) : ℝ) : ℂ) ^ (a - 1) *
        (1 - ((v / (1 - x + x * v) : ℝ) : ℂ)) ^ (c - a - 1) *
        ((1 - x * ((v / (1 - x + x * v) : ℝ) : ℂ)) ^ (-b) *
          (1 - y * ((v / (1 - x + x * v) : ℝ) : ℂ)) ^ (-b'))) =
      (1 - x : ℂ) ^ (-a) * ((v : ℂ) ^ (a - 1) * (1 - (v : ℂ)) ^ (c - a - 1) *
        ((1 - x / (x - 1) * v) ^ (-(c - b - b')) * (1 - (y - x) / (1 - x) * v) ^ (-b'))) := by
  have hp : 0 < 1 - x := sub_pos.2 hx
  obtain ⟨D, hDx⟩ : ∃ D, D = 1 - x + x * v := ⟨_, rfl⟩
  rw [← hDx] at hD ⊢
  have hDC : (D : ℂ) = 1 - x + x * v := by exact_mod_cast hDx
  have hp0 : (1 : ℂ) - x ≠ 0 := by exact_mod_cast hp.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have key := eulerIntegrand_substitution a b b' c v (1 - (y - x) / (1 - x) * v) hp
    (div_pos hD hp)
  have e1 : v * (1 - x)⁻¹ * (D / (1 - x))⁻¹ = v / D := by field_simp
  have e2 : (1 - v) * (D / (1 - x))⁻¹ = 1 - v / D := by
    field_simp
    rw [hDx]
    ring
  have e3 : (1 : ℂ) - x * ((v / D : ℝ) : ℂ) = (((D / (1 - x))⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [hDC]
    ring
  have e4 : (1 : ℂ) - y * ((v / D : ℝ) : ℂ) =
      (((D / (1 - x))⁻¹ : ℝ) : ℂ) * (1 - (y - x) / (1 - x) * v) := by
    push_cast
    field_simp
    rw [hDC]
    ring
  have e5 : (1 : ℂ) - x / (x - 1) * v = ((D / (1 - x) : ℝ) : ℂ) := by
    rw [← neg_sub (1 : ℂ), div_neg]
    push_cast
    field_simp
    rw [hDC]
    ring
  have e6 : |(1 - x) / D ^ 2| = (1 - x)⁻¹ * (D / (1 - x))⁻¹ ^ 2 := by
    rw [abs_of_pos (div_pos hp (pow_pos hD 2))]
    field_simp
  rw [e1, e2] at key
  rw [e3, e4, e5, e6, real_smul]
  simpa only [ofReal_sub, ofReal_one] using key

/-- **The transformation of Euler's integral for `F₁`** under
`(x, y) ↦ (x / (x - 1), (y - x) / (1 - x))`, for real `x < 1`, every complex `y` and all parameters:
`E₁(α; β, β′; γ; x, y) = (1 - x)^{-α} E₁(α; γ - β - β′, β′; γ; x/(x - 1), (y - x)/(1 - x))`. -/
theorem appellF1EulerIntegral_transform_16_16_8_snd (a b b' c : ℂ) {x : ℝ} (hx : x < 1) (y : ℂ) :
    appellF1EulerIntegral a b b' c x y = (1 - x) ^ (-a) *
      appellF1EulerIntegral a (c - b - b') b' c (x / (x - 1)) ((y - x) / (1 - x)) := by
  -- The substitution is `u = v / (1 - x + x v)`.
  have hbij := bijOn_div_one_sub_add_mul_Ioo hx
  have hD {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : 0 < 1 - x + x * v := by
    linear_combination mul_pos (sub_pos.2 hx) (sub_pos.2 hv.2) + hv.1
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun v ↦ v / (1 - x + x * v))
      ((1 - x) / (1 - x + x * v) ^ 2) (Ioo 0 1) v := by
    intro v hv
    refine (((hasDerivAt_id v).div (((hasDerivAt_id v).const_mul x).const_add (1 - x))
      (hD hv).ne').congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    ring
  rw [appellF1EulerIntegral_def, appellF1EulerIntegral_def, mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← hbij.image_eq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hbij.injOn, hbij.image_eq]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦
    abs_deriv_smul_eulerIntegrand_eq a b b' c hx y (hD hv)

/-! ### The principal branch -/

/-- **The transformation of `𝐅₁` under `(x, y) ↦ (x / (x - 1), (y - x) / (1 - x))`** at real
`x < 1`:
`𝐅₁(α; β, β′; γ; x, y) = (1 - x)^{-α} 𝐅₁(α; γ - β - β′, β′; γ; x/(x - 1), (y - x)/(1 - x))` for all
complex parameters and every complex `y`. Both sides are `0` on the cut `y ∈ [1, ∞)`. -/
theorem regularizedAppellF1_transform_16_16_8_snd_ofReal (a b b' c : ℂ) {x : ℝ}
    (hx : x < 1) (y : ℂ) :
    regularizedAppellF1 a b b' c x y = (1 - x) ^ (-a) *
      regularizedAppellF1 a (c - b - b') b' c (x / (x - 1)) ((y - x) / (1 - x)) := by
  have hp : 0 < 1 - x := sub_pos.2 hx
  have hx' : (1 : ℂ) - x ∈ slitPlane := by exact_mod_cast ofReal_mem_slitPlane.2 hp
  have hyx : 1 - (y - x) / (1 - x) = (1 - y) / ((1 - x : ℝ) : ℂ) := by
    rw [one_sub_div (slitPlane_ne_zero hx'), sub_sub_sub_cancel_right, ofReal_sub, ofReal_one]
  by_cases hy : 1 - y ∈ slitPlane
  case neg =>
    rw [regularizedAppellF1_of_notMem_appellDomain1 fun h ↦ hy (mem_appellDomain1.1 h).2,
      regularizedAppellF1_of_notMem_appellDomain1 fun h ↦ hy ?_, mul_zero]
    have h := TauCeti.ofReal_mul_mem_slitPlane hp (hyx ▸ (mem_appellDomain1.1 h).2)
    rwa [mul_div_cancel₀ _ (ofReal_ne_zero.2 hp.ne')] at h
  have h : ((x : ℂ), y) ∈ appellDomain1 := mem_appellDomain1.2 ⟨hx', hy⟩
  have h' : ((x : ℂ) / (x - 1), (y - x) / (1 - x)) ∈ appellDomain1 :=
    mem_appellDomain1_sub_div_one_sub hx'
      (by simpa only [ofReal_sub, ofReal_one] using TauCeti.div_ofReal_mem_slitPlane hy hp)
  -- Both sides are analytic in `(α, γ)`, as compositions of the jointly analytic `𝐅₁`.
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ regularizedAppellF1 p.1 b b' p.2 x y) univ :=
    fun _ _ ↦ analyticAt_fst.regularizedAppellF1 analyticAt_const analyticAt_const analyticAt_snd
      analyticAt_const analyticAt_const h
  have hG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ((1 : ℂ) - x) ^ (-p.1) *
      regularizedAppellF1 p.1 (p.2 - b - b') b' p.2 (x / (x - 1)) ((y - x) / (1 - x))) univ :=
    fun _ _ ↦ (analyticAt_const.cpow analyticAt_fst.neg hx').mul
      (analyticAt_fst.regularizedAppellF1 ((analyticAt_snd.sub analyticAt_const).sub
        analyticAt_const) analyticAt_const analyticAt_snd analyticAt_const analyticAt_const h')
  -- Near `(α, γ) = (1, 2)`, both sides are Euler integrals.
  have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 2), 0 < p.1.re ∧ p.1.re < p.2.re := by
    apply ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt (continuous_re.comp continuous_fst) (continuous_re.comp continuous_snd))).mem_nhds
    norm_num
  exact congrFun (hF.eq_of_eventuallyEq hG (hpos.mono fun p hp ↦ by
    simp only [regularizedAppellF1_eq_eulerIntegral h hp.1 hp.2,
      regularizedAppellF1_eq_eulerIntegral h' hp.1 hp.2]
    exact appellF1EulerIntegral_transform_16_16_8_snd p.1 b b' p.2 hx y)) (a, c)

/-- The set of the `(x, y)` in `appellDomain1` with `(1 - y) / (1 - x)` in the slit plane is
open. -/
private theorem isOpen_setOf_mem_appellDomain1_and_div_mem_slitPlane :
    IsOpen {p : ℂ × ℂ | p ∈ appellDomain1 ∧ (1 - p.2) / (1 - p.1) ∈ slitPlane} :=
  ContinuousOn.isOpen_inter_preimage
    ((continuous_const.sub continuous_snd).continuousOn.div
      (continuous_const.sub continuous_fst).continuousOn
      fun _ hp ↦ slitPlane_ne_zero (mem_appellDomain1.1 hp).1) isOpen_appellDomain1 isOpen_slitPlane

/-- **The transformation of `𝐅₁` under `(x, y) ↦ (x / (x - 1), (y - x) / (1 - x))`** (DLMF 16.16.8,
second equality, regularized): for all complex parameters,
`𝐅₁(α; β, β′; γ; x, y) = (1 - x)^{-α} 𝐅₁(α; γ - β - β′, β′; γ; x/(x - 1), (y - x)/(1 - x))` on the
connected component of the origin in the set of the `(x, y) ∈ appellDomain1` with
`(1 - y) / (1 - x)` in the slit plane. -/
theorem regularizedAppellF1_transform_16_16_8_snd (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ connectedComponentIn
      {p | p ∈ appellDomain1 ∧ (1 - p.2) / (1 - p.1) ∈ slitPlane} 0) :
    regularizedAppellF1 a b b' c x y = (1 - x) ^ (-a) *
      regularizedAppellF1 a (c - b - b') b' c (x / (x - 1)) ((y - x) / (1 - x)) := by
  set S : Set (ℂ × ℂ) := {p | p ∈ appellDomain1 ∧ (1 - p.2) / (1 - p.1) ∈ slitPlane} with hS
  have hSo : IsOpen S := isOpen_setOf_mem_appellDomain1_and_div_mem_slitPlane
  have h0 : (0 : ℂ × ℂ) ∈ S := by simp [hS]
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ regularizedAppellF1 a b b' c p.1 p.2) S :=
    (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd.mono fun _ hp ↦ hp.1
  have hG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ (1 - p.1) ^ (-a) *
      regularizedAppellF1 a (c - b - b') b' c (p.1 / (p.1 - 1)) ((p.2 - p.1) / (1 - p.1))) S := by
    intro p hp
    have hp1 : 1 - p.1 ∈ slitPlane := (mem_appellDomain1.1 hp.1).1
    have hsub : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ 1 - p.1) p := analyticAt_const.sub analyticAt_fst
    exact (hsub.cpow analyticAt_const hp1).mul
      (analyticAt_const.regularizedAppellF1 analyticAt_const analyticAt_const analyticAt_const
        (analyticAt_fst.div (analyticAt_fst.sub analyticAt_const)
          (sub_ne_zero.2 (sub_ne_zero.1 (slitPlane_ne_zero hp1)).symm))
        ((analyticAt_snd.sub analyticAt_fst).div hsub (slitPlane_ne_zero hp1))
        (mem_appellDomain1_sub_div_one_sub hp1 hp.2))
  refine (hF.mono (connectedComponentIn_subset _ _)).eqOn_of_preconnected_of_eventuallyEq
    (hG.mono (connectedComponentIn_subset _ _)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn h0) ?_ h
  -- On a polydisc about the origin, the identity at real `x` extends to complex `x`.
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hSo 0 h0
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hrS
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) hr] with p hp
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hp
  refine DifferentiableOn.eqOn_of_frequently_ofReal_eq (t₀ := 0)
    (f := fun z ↦ regularizedAppellF1 a b b' c z p.2)
    (g := fun z ↦ (1 - z) ^ (-a) *
      regularizedAppellF1 a (c - b - b') b' c (z / (z - 1)) ((p.2 - z) / (1 - z)))
    (fun z hz ↦ (hF (z, p.2) (hrS ⟨hz, hp.2⟩)).curry_left.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hG (z, p.2) (hrS ⟨hz, hp.2⟩)).curry_left.differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (convex_ball 0 r).isPreconnected (by simpa using hr) ?_ hp.1
  refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
  exact (gt_mem_nhds one_pos).mono fun t ht ↦
    regularizedAppellF1_transform_16_16_8_snd_ofReal a b b' c ht p.2

/-- **The transformation of `F₁` under `(x, y) ↦ (x / (x - 1), (y - x) / (1 - x))`** (DLMF 16.16.8,
second equality): for all complex parameters,
`F₁(α; β, β′; γ; x, y) = (1 - x)^{-α} F₁(α; γ - β - β′, β′; γ; x/(x - 1), (y - x)/(1 - x))` on the
connected component of the origin in the set of the `(x, y) ∈ appellDomain1` with
`(1 - y) / (1 - x)` in the slit plane. At a pole of `Γ(γ)` both sides are `0` by convention. -/
theorem appellF1_transform_16_16_8_snd (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ connectedComponentIn
      {p | p ∈ appellDomain1 ∧ (1 - p.2) / (1 - p.1) ∈ slitPlane} 0) :
    appellF1 a b b' c x y = (1 - x) ^ (-a) *
      appellF1 a (c - b - b') b' c (x / (x - 1)) ((y - x) / (1 - x)) := by
  rw [appellF1_def, appellF1_def, regularizedAppellF1_transform_16_16_8_snd a b b' c h,
    mul_left_comm]

/-! ### The reduction at `γ = β + β′` -/

/-- **The reduction of `𝐅₁` at `γ = β + β′`** (DLMF 16.16.1, regularized):
`𝐅₁(α; β, β′; β + β′; x, y) = (1 - y)^{-α} 𝐅(α, β; β + β′; (x - y)/(1 - y))` for all `α, β, β′`, on
the connected component of the origin in the set of the `(x, y) ∈ appellDomain1` with
`(1 - x) / (1 - y)` in the slit plane. -/
theorem regularizedAppellF1_reduction_16_16_1 (a b b' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ connectedComponentIn
      {p | p ∈ appellDomain1 ∧ (1 - p.1) / (1 - p.2) ∈ slitPlane} 0) :
    regularizedAppellF1 a b b' (b + b') x y =
      (1 - y) ^ (-a) * regularizedGaussHypergeometric a b (b + b') ((x - y) / (1 - y)) := by
  -- The exchange of the variables maps the component to the one of the second transformation.
  have hswap : (y, x) ∈ connectedComponentIn
      {p : ℂ × ℂ | p ∈ appellDomain1 ∧ (1 - p.2) / (1 - p.1) ∈ slitPlane} 0 := by
    have h0 : (0 : ℂ × ℂ) ∈ {p | p ∈ appellDomain1 ∧ (1 - p.1) / (1 - p.2) ∈ slitPlane} := by simp
    have hmaps := continuous_swap.continuousOn.mapsTo_connectedComponentIn h0 h
    refine connectedComponentIn_mono _ ?_ hmaps
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_appellDomain1_swap hp.1, hp.2⟩
  have hy : 1 - y ∈ slitPlane := (mem_appellDomain1.1 (connectedComponentIn_subset _ _ h).1).2
  rw [regularizedAppellF1_swap, regularizedAppellF1_transform_16_16_8_snd a b' b (b + b') hswap,
    add_sub_cancel_right, sub_self, regularizedAppellF1_swap,
    regularizedAppellF1_param_zero_right a b (b + b') _ (one_sub_div_sub_one_mem_slitPlane hy)]

/-- **The reduction of `F₁` at `γ = β + β′`** (DLMF 16.16.1):
`F₁(α; β, β′; β + β′; x, y) = (1 - y)^{-α} F(α, β; β + β′; (x - y)/(1 - y))` for all `α, β, β′`, on
the connected component of the origin in the set of the `(x, y) ∈ appellDomain1` with
`(1 - x) / (1 - y)` in the slit plane. At a pole of `Γ(β + β′)` both sides are `0` by convention. -/
theorem appellF1_reduction_16_16_1 (a b b' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ connectedComponentIn
      {p | p ∈ appellDomain1 ∧ (1 - p.1) / (1 - p.2) ∈ slitPlane} 0) :
    appellF1 a b b' (b + b') x y =
      (1 - y) ^ (-a) * gaussHypergeometric a b (b + b') ((x - y) / (1 - y)) := by
  rw [appellF1_def, gaussHypergeometric_def, regularizedAppellF1_reduction_16_16_1 a b b' h,
    mul_left_comm]

end Complex
