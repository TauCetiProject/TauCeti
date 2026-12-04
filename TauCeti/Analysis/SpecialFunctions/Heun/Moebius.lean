/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Homographies of the singular points of Heun's equation

A homography permuting the singular points `0, 1, a, ∞` of Heun's equation carries its solutions
to solutions of another Heun equation, possibly after multiplication by a power. This file treats
the generators (DLMF §31.2(v); Ronveaux Part A, §2.1):

* `z ↦ z / a` (`TauCeti.heun_moebius_div`), for `a ≠ 0`: `w(z/a)` solves the equation with
  `(a, q; α, β, γ, δ)` if `w` solves it with `(1/a, q/a; α, β, γ, ε)`, exchanging the `δ` and `ε`
  slots at the nominal locations `1` and `a`;
* `z ↦ 1 - z` (`TauCeti.heun_moebius_one_sub`): `w(1 - z)` solves it with `(a, q; α, β, γ, δ)` if
  `w` solves it with `(1 - a, αβ - q; α, β, δ, γ)`;
* `z ↦ z/(z - 1)` (`TauCeti.heun_moebius_div_sub_one`), which moves `∞` to `1`: for `a ≠ 1`, on an
  open set `U` avoiding `0` and `a` on which `1 - z` lies in `Complex.slitPlane`,
  `(1 - z) ^ (-α) w(z/(z - 1))` solves it with `(a, q; α, β, γ, δ)` if `w` solves it with
  `(a/(a - 1), -(q - aαγ)/(a - 1); α, α + 1 - δ, γ, α + 1 - β)` on the image of `U`.

The fifth parameter `ε` is unchanged by the last two maps (for the last one,
`TauCeti.heunEps_moebius_div_sub_one`). The power is principal (`Complex.cpow`).

## Main results

* `TauCeti.heun_moebius_div`, `TauCeti.heun_moebius_one_sub`, `TauCeti.heun_moebius_div_sub_one`:
  the three homographies.
* `TauCeti.isOpen_image_div_sub_one`: the image of an open set avoiding `1` under
  `z ↦ z/(z - 1)` is open.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.1, (2.1.2)–(2.1.3), pp. 14–15.
* *NIST Digital Library of Mathematical Functions*, §31.2(v) and 31.3.12–31.3.13.

The transformation `z ↦ z/(z - 1)` follows `DLMF.Heun.heun_homography_mobius` in B. Braams'
lean-DLMF (<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/Basic/Equation.lean`,
re-proved with Tau Ceti's second-order chain rule `AnalyticAt.hasDerivAt_deriv_mul_comp`.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

/-- For `a ≠ 0`, a Heun solution with parameters `(a⁻¹, q/a, α, β, γ, ε)` on the image of
`U` under `z ↦ z / a` pulls back to a solution with parameters `(a, q, α, β, γ, δ)` on
`U`. The Fuchs relation fixes `ε = heunEps α β γ δ`; the scaling exchanges the poles
carrying `δ` and `ε` (Ronveaux, *Heun’s Differential Equations*, Part A, §2.1). -/
theorem heun_moebius_div {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (ha : a ≠ 0)
    (hw : IsHeunSolutionOn a⁻¹ (q / a) α β γ (heunEps α β γ δ) w
      ((fun z ↦ z / a) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ w (z / a)) U := by
  refine isHeunSolutionOn_iff.mpr ⟨?_, ?_⟩
  · exact hw.differentiableOn.comp (differentiable_id.div_const a).differentiableOn
      (fun z hz ↦ ⟨z, hz, rfl⟩)
  · intro z hz
    have hza : z / a - 1 = (z - a) / a := (div_sub_same ha).symm
    have hz1 : z / a - a⁻¹ = (z - 1) / a := by rw [← div_sub_div_same, one_div]
    have hp : γ / (z / a) + heunEps α β γ δ / (z / a - 1) + δ / (z / a - a⁻¹) =
        a * (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) := by
      simp only [hza, hz1, div_div_eq_mul_div]
      ring
    have hr : (α * β * (z / a) - q / a) / (z / a * (z / a - 1) * (z / a - a⁻¹)) =
        a ^ 2 * ((α * β * z - q) / (z * (z - 1) * (z - a))) := by
      have hnum : α * β * (z / a) - q / a = (α * β * z - q) / a := by field_simp
      have hden : z / a * (z / a - 1) * (z / a - a⁻¹) = (z * (z - 1) * (z - a)) / a ^ 3 := by
        rw [hza, hz1]
        field_simp
      rw [hnum, hden, div_div_div_comm]
      field_simp [ha]
    have heq := hw.eq (z := z / a) ⟨z, hz, rfl⟩
    rw [heunEps_heunEps, hp, hr] at heq
    have hcomp : (fun t ↦ w (t / a)) = (fun t ↦ w (a⁻¹ * t)) := by
      simp only [div_eq_inv_mul]
    rw [hcomp, deriv_deriv_comp_mul_left, deriv_comp_mul_left]
    simp only [smul_eq_mul, ← div_eq_inv_mul]
    linear_combination (norm := field) (a ^ 2)⁻¹ * heq

/-- **The homography `z ↦ 1 - z`** (DLMF 31.3.6; Ronveaux Part A, §2.1): if `w` solves Heun's
equation with parameters `(1 - a, αβ - q; α, β, δ, γ)` on the image of `U` under `z ↦ 1 - z`,
then `w(1 - z)` solves it with `(a, q; α, β, γ, δ)` on `U`. -/
theorem heun_moebius_one_sub {a q α β γ δ : ℂ} {U : Set ℂ} {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn (1 - a) (α * β - q) α β δ γ w ((fun z ↦ 1 - z) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ w (1 - z)) U := by
  refine isHeunSolutionOn_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
  · exact hw.differentiableOn.comp ((differentiable_const 1).sub differentiable_id).differentiableOn
      (fun z hz ↦ ⟨z, hz, rfl⟩)
  · have heq := hw.eq (z := 1 - z) ⟨z, hz, rfl⟩
    have hd : deriv (fun y ↦ w (1 - y)) = fun y ↦ -deriv w (1 - y) :=
      funext fun y ↦ deriv_comp_const_sub w 1 y
    -- the coefficients at `1 - z` in terms of those at `z`
    have hP : δ / (1 - z) + γ / (1 - z - 1) + heunEps α β δ γ / (1 - z - (1 - a)) =
        -(γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) := by
      rw [show 1 - z - 1 = -z by ring, show 1 - z - (1 - a) = -(z - a) by ring,
        show 1 - z = -(z - 1) by ring]
      simp only [div_neg, heunEps]
      ring
    have hQ : (α * β * (1 - z) - (α * β - q)) / ((1 - z) * (1 - z - 1) * (1 - z - (1 - a))) =
        (α * β * z - q) / (z * (z - 1) * (z - a)) := by
      rw [show 1 - z - 1 = -z by ring, show 1 - z - (1 - a) = -(z - a) by ring,
        show 1 - z = -(z - 1) by ring, show α * β * -(z - 1) - (α * β - q) = -(α * β * z - q) by
          ring, show -(z - 1) * -z * -(z - a) = -(z * (z - 1) * (z - a)) by ring, neg_div_neg_eq]
    rw [hP, hQ] at heq
    rw [hd, deriv.fun_neg, deriv_comp_const_sub, neg_neg]
    linear_combination heq

/-- The fifth parameter of the equation of the homography `z ↦ z/(z - 1)`:
`heunEps α (α + 1 - δ) γ (α + 1 - β) = ε`. -/
@[simp]
theorem heunEps_moebius_div_sub_one (α β γ δ : ℂ) :
    heunEps α (α + 1 - δ) γ (α + 1 - β) = heunEps α β γ δ := by
  simp only [heunEps]
  ring

/-- The image of an open set `U` with `1 ∉ U` under `z ↦ z/(z - 1)` is open: off `1` the map is a
continuous involution, so the image is the set of points `y ≠ 1` with `y/(y - 1) ∈ U`. -/
theorem isOpen_image_div_sub_one {U : Set ℂ} (hU : IsOpen U) (h₁ : 1 ∉ U) :
    IsOpen ((fun z ↦ z / (z - 1)) '' U) := by
  have hinv {z : ℂ} (hz : z - 1 ≠ 0) : z / (z - 1) / (z / (z - 1) - 1) = z := by
    field_simp
    ring
  have himage : (fun z ↦ z / (z - 1)) '' U = {y | y ≠ 1} ∩ (fun y ↦ y / (y - 1)) ⁻¹' U := by
    ext y
    refine ⟨?_, fun ⟨hy, hyU⟩ ↦ ⟨_, hyU, hinv (sub_ne_zero.2 hy)⟩⟩
    rintro ⟨z, hz, rfl⟩
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
    have hy1 : z / (z - 1) - 1 ≠ 0 := by
      rw [div_sub_one hz1]
      simp [hz1]
    exact ⟨sub_ne_zero.1 hy1, by simpa [hinv hz1] using hz⟩
  rw [himage]
  exact ContinuousOn.isOpen_inter_preimage
    (continuousOn_id.div (continuousOn_id.sub continuousOn_const) fun y hy ↦ sub_ne_zero.2 hy)
    isOpen_ne hU

/-- The left side of Heun's equation with `(a, q; α, β, γ, δ)` for `(1 - z) ^ (-α) w(z/(z - 1))`
at a point `z ∉ {0, a}` with `1 - z` in the slit plane, near whose image `w` is analytic, is
`(1 - z) ^ (-α) ((z - 1) ^ 4)⁻¹` times the left side of the equation with
`(a/(a - 1), -(q - aαγ)/(a - 1); α, α + 1 - δ, γ, α + 1 - β)` for `w` at `z/(z - 1)`. -/
private theorem heun_lhs_moebius_div_sub_one {a q α β γ δ z : ℂ} {w : ℂ → ℂ} (ha : a ≠ 1)
    (h₀ : z ≠ 0) (hza : z ≠ a) (hz : 1 - z ∈ slitPlane) (hw : AnalyticAt ℂ w (z / (z - 1))) :
    deriv (deriv fun z ↦ (1 - z) ^ (-α) * w (z / (z - 1))) z
        + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
          * deriv (fun z ↦ (1 - z) ^ (-α) * w (z / (z - 1))) z
        + (α * β * z - q) / (z * (z - 1) * (z - a)) * ((1 - z) ^ (-α) * w (z / (z - 1)))
      = (1 - z) ^ (-α) * ((z - 1) ^ 4)⁻¹ * (deriv (deriv w) (z / (z - 1))
        + (γ / (z / (z - 1)) + (α + 1 - β) / (z / (z - 1) - 1)
          + heunEps α (α + 1 - δ) γ (α + 1 - β) / (z / (z - 1) - a / (a - 1)))
          * deriv w (z / (z - 1))
        + (α * (α + 1 - δ) * (z / (z - 1)) - -(q - a * α * γ) / (a - 1))
          / (z / (z - 1) * (z / (z - 1) - 1) * (z / (z - 1) - a / (a - 1)))
          * w (z / (z - 1))) := by
  have hz1' : 1 - z ≠ 0 := slitPlane_ne_zero hz
  have hz1 : z - 1 ≠ 0 := fun h ↦ hz1' (by linear_combination -h)
  have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
  have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha
  -- the prefactor `p(y) = (1 - y) ^ (-α)` has logarithmic derivative `α (1 - y)⁻¹`
  have hp (y : ℂ) (hy : 1 - y ∈ slitPlane) :
      HasDerivAt (fun y ↦ (1 - y) ^ (-α)) ((1 - y) ^ (-α) * (α * (1 - y)⁻¹)) y := by
    refine (((hasDerivAt_id y).const_sub 1).cpow_const hy).congr_deriv ?_
    rw [id_eq, cpow_sub _ _ (slitPlane_ne_zero hy), cpow_one]
    field_simp
  have hℓ : HasDerivAt (fun y ↦ α * (1 - y)⁻¹) (α * ((1 - z) ^ 2)⁻¹) z := by
    refine ((((hasDerivAt_id' z).const_sub 1).fun_inv hz1').const_mul α).congr_deriv ?_
    ring
  have hslit : ∀ᶠ y in 𝓝 z, 1 - y ∈ slitPlane :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds hz)
  -- the map `φ(y) = y/(y - 1)` has derivative `-((y - 1) ^ 2)⁻¹`, whose derivative is
  -- `2 ((y - 1) ^ 3)⁻¹`
  have hφ' : deriv (fun y ↦ y / (y - 1)) =ᶠ[𝓝 z] fun y ↦ -((y - 1) ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds (sub_ne_zero.1 hz1)] with y hy
    refine ((hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).sub_const 1)
      (sub_ne_zero.2 hy)).deriv.trans ?_
    field_simp
    ring
  have hφ'' : HasDerivAt (fun y ↦ -((y - 1) ^ 2)⁻¹) (2 * ((z - 1) ^ 3)⁻¹) z := by
    refine ((((hasDerivAt_id' z).sub_const 1).fun_pow 2).fun_inv (pow_ne_zero 2 hz1)).fun_neg
      |>.congr_deriv ?_
    field_simp
    ring
  have hpa : AnalyticAt ℂ (fun y ↦ (1 - y) ^ (-α)) z :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz
  have hφa : AnalyticAt ℂ (fun y ↦ y / (y - 1)) z :=
    analyticAt_id.div (analyticAt_id.sub analyticAt_const) hz1
  rw [(hpa.hasDerivAt_deriv_mul_comp hφa hw).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hw).self_of_nhds]
  -- the second-order chain rule leaves `p z`, `φ z` as beta-redexes
  beta_reduce
  rw [(hasDerivAt_deriv_of_eventually_hasDerivAt_mul (hslit.mono hp) hℓ).deriv, (hp z hz).deriv,
    (hφ''.congr_of_eventuallyEq hφ').deriv, hφ'.self_of_nhds, heunEps_moebius_div_sub_one,
    show z / (z - 1) - 1 = (z - 1)⁻¹ by field_simp; ring,
    show z / (z - 1) - a / (a - 1) = -(z - a) / ((z - 1) * (a - 1)) by field_simp; ring,
    show 1 - z = -(z - 1) by ring]
  simp only [heunEps]
  field_simp
  ring

/-- **The homography `z ↦ z/(z - 1)`** (DLMF 31.3.13; Ronveaux Part A, (2.1.3)): for `a ≠ 1`, on
an open set `U` avoiding `0` and `a` on which `1 - z` lies in the slit plane, if `w` solves Heun's
equation with parameters `(a/(a - 1), -(q - aαγ)/(a - 1); α, α + 1 - δ, γ, α + 1 - β)` on the
image of `U` under `z ↦ z/(z - 1)`, then `(1 - z) ^ (-α) w(z/(z - 1))` solves it with
`(a, q; α, β, γ, δ)` on `U`. The power is principal. -/
theorem heun_moebius_div_sub_one {a q α β γ δ : ℂ} (ha : a ≠ 1) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ≠ 0 ∧ z ≠ a) (hU' : ∀ z ∈ U, 1 - z ∈ slitPlane) {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn (a / (a - 1)) (-(q - a * α * γ) / (a - 1)) α (α + 1 - δ) γ
      (α + 1 - β) w ((fun z ↦ z / (z - 1)) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ (1 - z) ^ (-α) * w (z / (z - 1))) U := by
  have h₁ : 1 ∉ U := fun h ↦ slitPlane_ne_zero (hU' 1 h) (sub_self 1)
  have hV := isOpen_image_div_sub_one hU h₁
  have hwa (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ w (z / (z - 1)) :=
    hw.differentiableOn.analyticAt (hV.mem_nhds ⟨z, hz, rfl⟩)
  refine isHeunSolutionOn_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
    exact (((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hU' z hz)).mul
      ((hwa z hz).comp_of_eq (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hz1)
        rfl)).differentiableAt.differentiableWithinAt
  rw [heun_lhs_moebius_div_sub_one ha (hUs z hz).1 (hUs z hz).2 (hU' z hz) (hwa z hz),
    hw.eq ⟨z, hz, rfl⟩, mul_zero]

end TauCeti
