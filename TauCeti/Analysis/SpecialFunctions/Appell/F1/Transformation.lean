/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Joint
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OneSubMul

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
`1 - x u = (1 - x) (1 - (1 - u) x / (x - 1))`, across which the principal power splits
(`Complex.one_sub_mul_ofReal_cpow_eq_one_sub_cpow_mul_cpow`). In the region `0 < re α < re γ`,
which `α ↦ γ - α` preserves, both sides of the transformation of `𝐅₁` are Euler integrals. Joint
holomorphy of `𝐅₁` in the parameters (`Complex.analyticAt_regularizedAppellF1`) and the identity
theorem in `(α, γ)` extend it to all parameters.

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
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [f, one_sub_mul_ofReal_cpow_eq_one_sub_cpow_mul_cpow hx,
    one_sub_mul_ofReal_cpow_eq_one_sub_cpow_mul_cpow hy]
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
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedAppellF1 p.1 b b' p.2 x y) univ :=
    fun _ _ => analyticAt_fst.regularizedAppellF1 analyticAt_const analyticAt_const analyticAt_snd
      analyticAt_const analyticAt_const h
  have hG : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (1 - x) ^ (-b) * (1 - y) ^ (-b') *
      regularizedAppellF1 (p.2 - p.1) b b' p.2 (x / (x - 1)) (y / (y - 1))) univ :=
    fun _ _ => analyticAt_const.mul ((analyticAt_snd.sub analyticAt_fst).regularizedAppellF1
      analyticAt_const analyticAt_const analyticAt_snd analyticAt_const analyticAt_const h')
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
