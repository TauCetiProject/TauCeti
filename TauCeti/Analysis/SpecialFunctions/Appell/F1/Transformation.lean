/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Joint
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The transformation of Appell's `F₁` under `(x, y) ↦ (x / (x - 1), y / (y - 1))`

For all complex parameters and all `(x, y)` in the principal domain `Complex.appellDomain1`,

```text
𝐅₁(α; β, β′; γ; x, y)
    = (1 − x)^{−β} (1 − y)^{−β′} 𝐅₁(γ − α; β, β′; γ; x/(x − 1), y/(y − 1))
```

with principal powers (DLMF 16.16.8, first equality; Matsumoto, Prop. 3.7.1(2)). The map
`(x, y) ↦ (x / (x - 1), y / (y - 1))` maps `appellDomain1` to itself
(`Complex.mem_appellDomain1_div_sub_one`), since `1 - x / (x - 1) = 1 / (1 - x)`.

Euler's integral `Complex.appellF1EulerIntegral` satisfies the same identity for all parameters
(`Complex.appellF1EulerIntegral_transform_16_16_8`): the reflection `u ↦ 1 - u` exchanges the
exponents `α - 1` and `γ - α - 1` of the Beta weight, and the kernel factors as
`1 - x u = (1 - x) (1 - (1 - u) x / (x - 1))`. The two factors on the right lie in the slit plane
on opposite sides of the real axis, so their arguments add without leaving the principal range
(`Complex.arg_add_arg_mem_Ioo_of_im_mul_nonpos`) and the principal power splits across the
product. In the region `0 < re α < re γ`, which `α ↦ γ - α` preserves, both sides of the
transformation of `𝐅₁` are Euler integrals. Joint holomorphy of `𝐅₁` in the parameters
(`Complex.analyticAt_regularizedAppellF1`) and the identity theorem in `(α, γ)` extend it to all
parameters.

## Main results

* `Complex.appellF1EulerIntegral_transform_16_16_8`: the transformation of Euler's integral.
* `Complex.regularizedAppellF1_transform_16_16_8`: the transformation of `𝐅₁` on
  `appellDomain1`, for all parameters, including the poles of `Γ(γ)`.
* `Complex.appellF1_transform_16_16_8`: its classical form for `F₁ = Γ(γ) 𝐅₁`.

## References

* NIST *Digital Library of Mathematical Functions*, Release 1.2.8, 16.16.8,
  <https://dlmf.nist.gov/16.16>.
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Prop. 3.7.1(2).
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- For `u ∈ [0, 1]` and `1 - x` in the slit plane, the factor `(1 - x u)^s` of Euler's integral
splits as `(1 - x)^s (1 - (1 - u) x / (x - 1))^s`: the two factors lie in the slit plane on
opposite sides of the real axis. -/
private theorem one_sub_mul_ofReal_cpow_eq_mul {x : ℂ} (hx : 1 - x ∈ slitPlane) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (s : ℂ) :
    (1 - x * u) ^ s = (1 - x) ^ s * (1 - x / (x - 1) * ((1 - u : ℝ) : ℂ)) ^ s := by
  have hx1 : x - 1 ≠ 0 := fun h => slitPlane_ne_zero hx (by rw [← neg_sub, h, neg_zero])
  have hv : 1 - x / (x - 1) * ((1 - u : ℝ) : ℂ) ∈ slitPlane :=
    one_sub_mul_ofReal_mem_slitPlane (one_sub_div_sub_one_mem_slitPlane hx)
      ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hprod : 1 - x * u = (1 - x) * (1 - x / (x - 1) * ((1 - u : ℝ) : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [hprod, mul_cpow (Ioo_subset_Ioc_self (arg_add_arg_mem_Ioo_of_im_mul_nonpos hx hv ?_)) s]
  -- `im (1 - x) = -im x` and `im (1 - (1 - u) x / (x - 1)) = (1 - u) im x / normSq (x - 1)`.
  have hN : 0 < normSq (x - 1) := normSq_pos.mpr hx1
  have him : (1 - x / (x - 1) * ((1 - u : ℝ) : ℂ)).im = (1 - u) * x.im / normSq (x - 1) := by
    simp only [sub_im, one_im, mul_im, ofReal_im, mul_zero, ofReal_re, zero_add, div_im,
      sub_re, one_re]
    field_simp
    ring
  rw [him, sub_im, one_im, zero_sub, neg_mul, neg_nonpos, ← mul_div_assoc, ← mul_assoc,
    mul_comm x.im, mul_assoc]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (mul_self_nonneg _)) hN.le

/-- **The transformation of Euler's integral for `F₁`** under
`(x, y) ↦ (x / (x - 1), y / (y - 1))`, for all parameters: on `appellDomain1`,
`E₁(α; β, β′; γ; x, y) = (1 - x)^{-β} (1 - y)^{-β′} E₁(γ - α; β, β′; γ; x/(x - 1), y/(y - 1))`. -/
theorem appellF1EulerIntegral_transform_16_16_8 (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    appellF1EulerIntegral a b b' c x y = (1 - x) ^ (-b) * (1 - y) ^ (-b') *
      appellF1EulerIntegral (c - a) b b' c (x / (x - 1)) (y / (y - 1)) := by
  obtain ⟨hx, hy⟩ : 1 - x ∈ slitPlane ∧ 1 - y ∈ slitPlane := mem_appellDomain1.1 h
  let f (u : ℝ) : ℂ := (u : ℂ) ^ (c - a - 1) * (1 - (u : ℂ)) ^ (a - 1) *
    ((1 - x / (x - 1) * u) ^ (-b) * (1 - y / (y - 1) * u) ^ (-b'))
  have hsub : (∫ u : ℝ in 0..1, f (1 - u)) = ∫ u : ℝ in 0..1, f u := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left f (a := 0) (b := 1) 1
  rw [appellF1EulerIntegral_def, appellF1EulerIntegral_def, sub_sub_cancel, ← hsub,
    mul_comm (Gamma (c - a)) (Gamma a), mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  simp only [f, one_sub_mul_ofReal_cpow_eq_mul hx hu, one_sub_mul_ofReal_cpow_eq_mul hy hu]
  push_cast
  rw [sub_sub_cancel]
  ring

/-- **The transformation of `𝐅₁` under `(x, y) ↦ (x / (x - 1), y / (y - 1))`** (DLMF 16.16.8,
first equality, regularized): for all complex parameters and `(x, y) ∈ appellDomain1`,
`𝐅₁(α; β, β′; γ; x, y) = (1 - x)^{-β} (1 - y)^{-β′} 𝐅₁(γ - α; β, β′; γ; x/(x - 1), y/(y - 1))`. -/
theorem regularizedAppellF1_transform_16_16_8 (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    regularizedAppellF1 a b b' c x y = (1 - x) ^ (-b) * (1 - y) ^ (-b') *
      regularizedAppellF1 (c - a) b b' c (x / (x - 1)) (y / (y - 1)) := by
  have h' := mem_appellDomain1_div_sub_one h
  -- Both sides are analytic in `(α, γ)`, as compositions of the jointly analytic `𝐅₁`.
  have hpar {x y : ℂ} (h : (x, y) ∈ appellDomain1) {a c : ℂ × ℂ → ℂ} (p : ℂ × ℂ)
      (ha : AnalyticAt ℂ a p) (hc : AnalyticAt ℂ c p) :
      AnalyticAt ℂ (fun q => regularizedAppellF1 (a q) b b' (c q) x y) p := by
    have hg : AnalyticAt ℂ (fun q : ℂ × ℂ => ((![a q, b, b', c q] : Fin 4 → ℂ), (x, y))) p := by
      refine AnalyticAt.prod (analyticAt_pi_iff.2 fun i => ?_) analyticAt_const
      fin_cases i <;> simp [ha, hc, analyticAt_const]
    simpa [Function.comp_def] using AnalyticAt.comp
      (f := fun q : ℂ × ℂ => ((![a q, b, b', c q] : Fin 4 → ℂ), (x, y)))
      (analyticAt_regularizedAppellF1 h) hg
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedAppellF1 p.1 b b' p.2 x y) univ :=
    fun p _ => hpar h p analyticAt_fst analyticAt_snd
  have hG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (1 - x) ^ (-b) * (1 - y) ^ (-b') *
      regularizedAppellF1 (p.2 - p.1) b b' p.2 (x / (x - 1)) (y / (y - 1))) univ :=
    fun p _ => analyticAt_const.mul (hpar h' p (analyticAt_snd.sub analyticAt_fst) analyticAt_snd)
  -- Near `(α, γ) = (1, 2)`, both sides are Euler integrals.
  have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 2), 0 < p.1.re ∧ p.1.re < p.2.re := by
    apply ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt (continuous_re.comp continuous_fst) (continuous_re.comp continuous_snd))).mem_nhds
    norm_num
  have heq := hF.eq_of_eventuallyEq hG (hpos.mono fun p hp => by
    have hca : 0 < (p.2 - p.1).re := by rw [sub_re]; exact sub_pos.mpr hp.2
    have hcac : (p.2 - p.1).re < p.2.re := by rw [sub_re]; linarith [hp.1]
    simp only [regularizedAppellF1_eq_eulerIntegral h hp.1 hp.2,
      regularizedAppellF1_eq_eulerIntegral h' hca hcac]
    exact appellF1EulerIntegral_transform_16_16_8 p.1 b b' p.2 h)
  exact congrFun heq (a, c)

/-- **The transformation of `F₁` under `(x, y) ↦ (x / (x - 1), y / (y - 1))`** (DLMF 16.16.8,
first equality): for all complex parameters and `(x, y) ∈ appellDomain1`,
`F₁(α; β, β′; γ; x, y) = (1 - x)^{-β} (1 - y)^{-β′} F₁(γ - α; β, β′; γ; x/(x - 1), y/(y - 1))`.
At a pole of `Γ(γ)` both sides are `0` by convention. -/
theorem appellF1_transform_16_16_8 (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    appellF1 a b b' c x y = (1 - x) ^ (-b) * (1 - y) ^ (-b') *
      appellF1 (c - a) b b' c (x / (x - 1)) (y / (y - 1)) := by
  rw [appellF1_def, appellF1_def, regularizedAppellF1_transform_16_16_8 a b b' c h]
  ring

end Complex
