/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Homographies of the singular points of Heun's equation

Homographies reorder the singular points of Heun's equation and normalize three of them to
`0, 1, ∞`, generally changing the fourth singular location. They carry solutions to solutions of
another Heun equation, possibly after multiplication by a power. This file treats the
generators (DLMF §31.2(v); Ronveaux Part A, §2.1):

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

Composing the generators gives the homographies that move `a` and `∞` to `0`, which carry the local
solution at `0` to local solutions at `a` and at `∞` (DLMF 31.3.8–31.3.11):

* `z ↦ (a - z)/(a - 1)` (`TauCeti.heun_moebius_sub_div_sub_one`), for `a ≠ 1`: `w((a - z)/(a - 1))`
  solves the equation with `(a, q; α, β, γ, δ)` if `w` solves it with
  `(a/(a - 1), (aαβ - q)/(a - 1); α, β, ε, δ)`;
* `z ↦ 1/z` (`TauCeti.heun_moebius_inv`), for `a ≠ 0`: on an open set in the slit plane avoiding
  `1` and `a`, `z ^ (-α) w(1/z)` solves it with `(a, q; α, β, γ, δ)` if `w` solves it with
  `(1/a, q/a - α(β - ε) - (α/a)(β - δ); α, α - γ + 1, α - β + 1, δ)`.

## Main results

* `TauCeti.heun_moebius_div`, `TauCeti.heun_moebius_one_sub`, `TauCeti.heun_moebius_div_sub_one`:
  the three generating homographies.
* `TauCeti.heun_moebius_sub_div_sub_one`, `TauCeti.heun_moebius_inv`: the homographies sending `a`
  and `∞` to `0`.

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
    -- Sign normalization uses `div_neg` and `neg_div_neg_eq`, valid even at zero denominators.
    have hz0 : 1 - z - 1 = -z := by ring
    have hza : 1 - z - (1 - a) = -(z - a) := by ring
    have hz1 : 1 - z = -(z - 1) := by ring
    -- the coefficients at `1 - z` in terms of those at `z`
    have hP : δ / (1 - z) + γ / (1 - z - 1) + heunEps α β δ γ / (1 - z - (1 - a)) =
        -(γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) := by
      rw [hz0, hza, hz1]
      simp only [div_neg, heunEps]
      ring
    have hQ : (α * β * (1 - z) - (α * β - q)) / ((1 - z) * (1 - z - 1) * (1 - z - (1 - a))) =
        (α * β * z - q) / (z * (z - 1) * (z - a)) := by
      have hnum : α * β * -(z - 1) - (α * β - q) = -(α * β * z - q) := by ring
      have hden : -(z - 1) * -z * -(z - a) = -(z * (z - 1) * (z - a)) := by ring
      rw [hz0, hza, hz1, hnum, hden, neg_div_neg_eq]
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

private theorem hasDerivAt_div_sub_one {z : ℂ} (hz : z - 1 ≠ 0) :
    HasDerivAt (fun y ↦ y / (y - 1)) (-((z - 1) ^ 2)⁻¹) z := by
  simpa only [one_mul, zero_mul, add_zero, neg_zero, neg_div, one_div, sub_eq_add_neg] using
    (hasDerivAt_mul_add_div_mul_add (k := 1) (l := 0) (m := 1) (n := -1) (z := z)
      (by simpa only [one_mul, sub_eq_add_neg] using hz))

private theorem analyticAt_div_sub_one {z : ℂ} (hz : z - 1 ≠ 0) :
    AnalyticAt ℂ (fun y ↦ y / (y - 1)) z :=
  analyticAt_id.div (analyticAt_id.sub analyticAt_const) hz

/-- For `a ≠ 1`, the left side of Heun's equation with `(a, q; α, β, γ, δ)` for
`(1 - z) ^ (-α) w(z/(z - 1))` at a point `z ∉ {0, a}` with `1 - z` in the slit plane, near whose
image `w` is analytic, is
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
  -- Specialize the existing first and second derivatives of fractional-linear maps.
  have hφ' := hasDerivAt_div_sub_one hz1
  have hφ'' : HasDerivAt (deriv fun y ↦ y / (y - 1)) (2 * ((z - 1) ^ 3)⁻¹) z := by
    simpa [sub_eq_add_neg, div_eq_mul_inv] using
      (hasDerivAt_deriv_mul_add_div_mul_add (k := 1) (l := 0) (m := 1) (n := -1) (z := z)
        (by simpa [sub_eq_add_neg] using hz1))
  have hpa : AnalyticAt ℂ (fun y ↦ (1 - y) ^ (-α)) z :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz
  have hφa := analyticAt_div_sub_one hz1
  rw [(hpa.hasDerivAt_deriv_mul_comp hφa hw).deriv,
    (hpa.deriv_mul_comp_eventuallyEq hφa hw).self_of_nhds]
  -- the second-order chain rule leaves `p z`, `φ z` as beta-redexes
  beta_reduce
  rw [(hasDerivAt_deriv_of_eventually_hasDerivAt_mul (hslit.mono hp) hℓ).deriv, (hp z hz).deriv,
    hφ''.deriv, hφ'.deriv, heunEps_moebius_div_sub_one]
  -- Normalize the transformed rational coefficients separately from the derivatives.
  have hφ1 : z / (z - 1) - 1 = (z - 1)⁻¹ := by field_simp; ring
  have hφsub : z / (z - 1) - a / (a - 1) = -(z - a) / ((z - 1) * (a - 1)) := by
    field_simp
    ring
  have hsign : 1 - z = -(z - 1) := by ring
  rw [hφ1, hφsub, hsign]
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
  have hφa (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ (fun y ↦ y / (y - 1)) z :=
    analyticAt_div_sub_one
      (sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁))
  -- `z ↦ z/(z - 1)` has nonzero derivative on `U`, so it maps neighbourhoods onto
  -- neighbourhoods (inverse function theorem) and `w` is analytic on the image of `U`
  have hwa (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ w (z / (z - 1)) := by
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
    have hd : deriv (fun y ↦ y / (y - 1)) z ≠ 0 := by
      rw [(hasDerivAt_div_sub_one hz1).deriv]
      simp [hz1]
    refine hw.differentiableOn.analyticAt ?_
    rw [← (hφa z hz).hasStrictDerivAt.map_nhds_eq hd]
    exact Filter.image_mem_map (hU.mem_nhds hz)
  refine isHeunSolutionOn_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hU' z hz)).mul
      ((hwa z hz).comp_of_eq (hφa z hz) rfl)).differentiableAt.differentiableWithinAt
  rw [heun_lhs_moebius_div_sub_one ha (hUs z hz).1 (hUs z hz).2 (hU' z hz) (hwa z hz),
    hw.eq ⟨z, hz, rfl⟩, mul_zero]

/-! ### Composite homographies -/

/-- **The homography `z ↦ (a - z)/(a - 1)`** (DLMF 31.3.8), which sends `a, 1, 0` to
`0, 1, a/(a - 1)`: for `a ≠ 1`, if `w` solves Heun's equation with parameters
`(a/(a - 1), (aαβ - q)/(a - 1); α, β, ε, δ)` on the image of `U`, then `w((a - z)/(a - 1))` solves
it with `(a, q; α, β, γ, δ)` on `U`. It is the composite of `z ↦ 1 - z`, `z ↦ z/(1 - a)` and
`z ↦ 1 - z`. -/
theorem heun_moebius_sub_div_sub_one {a q α β γ δ : ℂ} (ha : a ≠ 1) {U : Set ℂ} {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn (a / (a - 1)) ((a * α * β - q) / (a - 1)) α β (heunEps α β γ δ) δ w
      ((fun z ↦ (a - z) / (a - 1)) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ w ((a - z) / (a - 1))) U := by
  have ha' : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
  have ha'' : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hφ (z : ℂ) : 1 - (1 - z) / (1 - a) = (a - z) / (a - 1) := by
    field_simp
    ring
  -- the parameters of the equation in the variable `(1 - z)/(1 - a)`
  have hp : IsHeunSolutionOn (1 - (1 - a)⁻¹) (α * β - (α * β - q) / (1 - a)) α β
      (heunEps α β δ γ) δ w
      ((fun s ↦ 1 - s) '' ((fun u ↦ u / (1 - a)) '' ((fun z ↦ 1 - z) '' U))) := by
    have e₁ : 1 - (1 - a)⁻¹ = a / (a - 1) := by
      field_simp
      ring
    have e₂ : α * β - (α * β - q) / (1 - a) = (a * α * β - q) / (a - 1) := by
      field_simp
      ring
    have e₃ : heunEps α β δ γ = heunEps α β γ δ := by
      simp only [heunEps]
      ring
    rw [e₁, e₂, e₃, Set.image_image, Set.image_image]
    simpa only [hφ] using hw
  simpa only [hφ] using heun_moebius_one_sub (heun_moebius_div ha' (heun_moebius_one_sub hp))

/-- **The homography `z ↦ 1/z`** (DLMF 31.3.10), which exchanges `0` and `∞`: for `a ≠ 0`, on an
open set `U` in the slit plane avoiding `1` and `a`, if `w` solves Heun's equation with parameters
`(1/a, q/a - α(β - ε) - (α/a)(β - δ); α, α - γ + 1, α - β + 1, δ)` on the image of `U` under
`z ↦ z⁻¹`, then `z ^ (-α) w(z⁻¹)` solves it with `(a, q; α, β, γ, δ)` on `U`. The power is
principal. The accessory parameter is the corrected one of the online DLMF; it is the negative of
the value printed in 2010. The map is the composite of `z ↦ 1 - z`, `z ↦ z/(z - 1)` and
`z ↦ 1 - z`. -/
theorem heun_moebius_inv {a q α β γ δ : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (h₁ : 1 ∉ U) (ha' : a ∉ U) (hU' : U ⊆ slitPlane) {w : ℂ → ℂ}
    (hw : IsHeunSolutionOn a⁻¹ (q / a - α * (β - heunEps α β γ δ) - α / a * (β - δ)) α
      (α - γ + 1) (α - β + 1) δ w ((fun z ↦ z⁻¹) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ z ^ (-α) * w z⁻¹) U := by
  set V := (fun z : ℂ ↦ 1 - z) '' U
  have hVo : IsOpen V := isOpenMap_sub_left 1 U hU
  have hVs : ∀ u ∈ V, u ≠ 0 ∧ u ≠ 1 - a := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨fun h ↦ h₁ (by rwa [sub_eq_zero.1 h]), fun h ↦ ha' (by rwa [← sub_right_inj.1 h])⟩
  have hVs' : ∀ u ∈ V, 1 - u ∈ slitPlane := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hU' hz
  have hφ {z : ℂ} (hz : z ≠ 0) : 1 - (1 - z) / (1 - z - 1) = z⁻¹ := by
    have : 1 - z - 1 = -z := by ring
    rw [this]
    field_simp
    ring
  -- the parameters of the equation in the variable `1 - (1 - z)/(1 - z - 1)`
  have hp : IsHeunSolutionOn (1 - (1 - a) / (1 - a - 1))
      (α * (α + 1 - γ) - -(α * β - q - (1 - a) * α * δ) / (1 - a - 1)) α (α + 1 - γ)
      (α + 1 - β) δ w ((fun s ↦ 1 - s) '' ((fun u ↦ u / (u - 1)) '' V)) := by
    have e₀ : 1 - a - 1 = -a := by ring
    have e₁ : 1 - (1 - a) / (1 - a - 1) = a⁻¹ := by
      rw [e₀]
      field_simp
      ring
    have e₂ : α * (α + 1 - γ) - -(α * β - q - (1 - a) * α * δ) / (1 - a - 1) =
        q / a - α * (β - heunEps α β γ δ) - α / a * (β - δ) := by
      rw [e₀]
      simp only [heunEps]
      field_simp
      ring
    rw [e₁, e₂, show α + 1 - γ = α - γ + 1 by ring, show α + 1 - β = α - β + 1 by ring]
    refine hw.mono ?_
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨z, hz, (hφ (slitPlane_ne_zero (hU' hz))).symm⟩
  have h := heun_moebius_one_sub (heun_moebius_div_sub_one (a := 1 - a) (q := α * β - q)
    (β := β) (γ := δ) (δ := γ) (by simpa using ha) hVo hVs hVs' (heun_moebius_one_sub hp))
  refine h.congr hU fun z hz ↦ ?_
  simp only [sub_sub_cancel, hφ (slitPlane_ne_zero (hU' hz))]

end TauCeti
