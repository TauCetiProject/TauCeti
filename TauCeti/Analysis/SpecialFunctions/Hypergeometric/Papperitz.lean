/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# The Papperitz equation: the point at infinity, Möbius maps and exponent shifts

Riemann's differential equation, or the Papperitz equation (DLMF 15.11.1), with distinct finite
singular points `α, β, γ` and exponent pairs `{a₁, a₂}`, `{b₁, b₂}`, `{c₁, c₂}` subject to Fuchs's
relation `a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1` (DLMF 15.11.2) is

`w′′ + (Σ (1 − a₁ − a₂)/(z − α)) w′ + (Σ (α − β)(α − γ) a₁ a₂/(z − α)) w / ((z − α)(z − β)(z − γ))
= 0`,

the sums running cyclically over the three singular points. Its solutions, the Riemann P-symbol
(DLMF 15.11.3), are not given a definition: every statement is about solutions on an open set,
with `deriv` and the equation written out.

## Main results

* `TauCeti.tendsto_riemannEquation_residual_cobounded`: as `γ → ∞`, the left side of the
  equation tends to the left side of its form with singular points `α, β, ∞` (DLMF 15.11.1).
* `TauCeti.hypergeometricEquation_residual_eq_mul_riemannEquation_residual`: with singular points
  `0, 1, ∞` and exponents `{0, 1 − c}`, `{0, c − a − b}`, `{a, b}` the equation is the
  hypergeometric equation (DLMF 15.11.4).
* `TauCeti.riemannEquation_residual_comp_moebius`, `TauCeti.riemannEquation_comp_moebius`,
  `TauCeti.riemannEquation_comp_moebius_iff`: under a Möbius map `t = (κz + ℓ)/(μz + ν)` with
  `κν − ℓμ = 1`, `w` solves the equation with singular points `α, β, γ` if and only if `w`
  composed with the inverse map solves it with the images of `α, β, γ` and the same exponents
  (DLMF 15.11.6), when no singular point is sent to `∞`.
* `TauCeti.riemannEquation_residual_comp_moebius_of_pole`,
  `TauCeti.riemannEquation_comp_moebius_iff_of_pole`: the same when the pole of the Möbius map is
  the singular point `γ`, which is sent to `∞`; the transformed equation is the form with
  singular points `T α, T β, ∞`.
* `TauCeti.riemannEquation_residual_mul_cpow`, `TauCeti.riemannEquation_mul_cpow_iff`:
  multiplication by `z^ℓ (1 − z)^μ` shifts the exponents at `0, 1, ∞` by `ℓ`, `μ`, `−ℓ − μ`
  (DLMF 15.11.8).

The correspondence with the hypergeometric equation through the Möbius variable (DLMF 15.11.7) is
in `TauCeti.Analysis.SpecialFunctions.Hypergeometric.RiemannEquation`.

## Implementation notes

The parameter `λ` of DLMF 15.11.6 and 15.11.8 is written `ℓ`, since `λ` is Lean syntax. Each
transformation is first proved as an operator identity at a point, in which the transformed left
side is an explicit nonzero multiple of the original one, and the statements about solutions follow.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §15.11, <https://dlmf.nist.gov/15.11>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§10.7–10.72.

The Möbius and exponent-shift computations are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Riemann.lean`
(`riemann_mobius_covariance`, `riemann_gauge_shift`, `riemannNormalOperator_gauss`).
-/

public section

open Complex Filter Bornology
open scoped Topology

namespace TauCeti

/-- **Riemann's equation with `γ = ∞`** (DLMF 15.11.1). As `γ → ∞`, the left side of Riemann's
equation with singular points `α, β, γ` tends to the left side of its form with singular points
`α, β, ∞`,
`w′′ + ((1 − a₁ − a₂)/(z − α) + (1 − b₁ − b₂)/(z − β)) w′ +
((α − β) a₁ a₂/(z − α) + (β − α) b₁ b₂/(z − β) + c₁ c₂) w / ((z − α)(z − β))`. -/
theorem tendsto_riemannEquation_residual_cobounded (α β a₁ a₂ b₁ b₂ c₁ c₂ : ℂ) (w : ℂ → ℂ)
    (z : ℂ) :
    Tendsto (fun γ => deriv (deriv w) z +
      ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) * deriv w z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * w z)
      (cobounded ℂ)
      (𝓝 (deriv (deriv w) z + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β)) * deriv w z +
        ((α - β) * a₁ * a₂ / (z - α) + (β - α) * b₁ * b₂ / (z - β) + c₁ * c₂) /
          ((z - α) * (z - β)) * w z)) := by
  -- In the variable `t = (z − γ)⁻¹`, which tends to `0`, both coefficients are polynomials.
  set G : ℂ → ℂ := fun t => deriv (deriv w) z +
    ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) * t) * deriv w z +
      ((α - β) * a₁ * a₂ / (z - α) * (1 + (α - z) * t) +
        (β - α) * b₁ * b₂ / (z - β) * (1 + (β - z) * t) +
          c₁ * c₂ * ((1 + (α - z) * t) * (1 + (β - z) * t))) / ((z - α) * (z - β)) * w z
    with hG
  have ht : Tendsto (fun γ : ℂ => (z - γ)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded z)
  have hGc : Continuous G := by
    rw [hG]
    fun_prop
  have h := (hGc.tendsto 0).comp ht
  simp only [hG, mul_zero, add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_cobounded z] with γ hγ
  have hzγ : z - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  simp only [Function.comp_apply]
  rw [div_mul_eq_div_div_swap]
  field_simp
  ring

/-- **DLMF 15.11.4**: Riemann's equation with singular points `0, 1, ∞` and exponents
`{0, 1 − c}`, `{0, c − a − b}`, `{a, b}` is the hypergeometric equation (DLMF 15.10.1): at every
`z ≠ 0, 1`, `z (1 − z)` times its left side is the left side
`z (1 − z) w′′ + (c − (a + b + 1) z) w′ − a b w` of the hypergeometric equation. -/
theorem hypergeometricEquation_residual_eq_mul_riemannEquation_residual (a b c : ℂ)
    (w : ℂ → ℂ) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z - a * b * w z =
      z * (1 - z) * (deriv (deriv w) z +
        ((1 - 0 - (1 - c)) / z + (1 - 0 - (c - a - b)) / (z - 1)) * deriv w z +
          (-(0 * (1 - c)) / z + 0 * (c - a - b) / (z - 1) + a * b) / (z * (z - 1)) * w z) := by
  have hz₁' : z - 1 ≠ 0 := sub_ne_zero.mpr hz₁
  field_simp
  ring

/-! ### Möbius maps (DLMF 15.11.6) -/

/-- The first two derivatives of `f ∘ T` at `z` for the Möbius map `T(x) = (κx + ℓ)/(μx + ν)`
with `κν − ℓμ = 1`, from `T′ = (μx + ν)⁻²` and `T′′ = −2μ (μx + ν)⁻³`. -/
private theorem deriv_comp_moebius {κ ℓ μ ν z : ℂ} {T : ℂ → ℂ}
    (hT : T = fun x => (κ * x + ℓ) / (μ * x + ν)) (hdet : κ * ν - ℓ * μ = 1)
    (hz : μ * z + ν ≠ 0) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (T z)) :
    deriv (fun x => f (T x)) z = deriv f (T z) * ((μ * z + ν) ^ 2)⁻¹ ∧
      deriv (deriv fun x => f (T x)) z = deriv (deriv f) (T z) * (((μ * z + ν) ^ 2)⁻¹) ^ 2 +
        deriv f (T z) * (-2 * μ / (μ * z + ν) ^ 3) := by
  subst hT
  have hTd : HasDerivAt (fun x => (κ * x + ℓ) / (μ * x + ν)) ((μ * z + ν) ^ 2)⁻¹ z := by
    have h := hasDerivAt_mul_add_div_mul_add (k := κ) (l := ℓ) hz
    rwa [hdet, one_div] at h
  have hTdd : HasDerivAt (deriv fun x => (κ * x + ℓ) / (μ * x + ν)) (-2 * μ / (μ * z + ν) ^ 3)
      z := by
    have h := hasDerivAt_deriv_mul_add_div_mul_add (k := κ) (l := ℓ) hz
    rwa [hdet, mul_one] at h
  have hTa : AnalyticAt ℂ (fun x => (κ * x + ℓ) / (μ * x + ν)) z :=
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hz
  -- The chain rule for `f ∘ T`, written as `1 · (f ∘ T)`.
  have h2 := (analyticAt_const (v := (1 : ℂ))).hasDerivAt_deriv_mul_comp hTa hf
  simp only [one_mul, deriv_const', deriv_const, zero_mul, mul_zero, zero_add] at h2
  refine ⟨(hf.differentiableAt.hasDerivAt.comp z hTd).deriv, ?_⟩
  rw [h2.deriv, hTd.deriv, hTdd.deriv]

/-- Differences of images under the Möbius map `T(x) = (κx + ℓ)/(μx + ν)` with `κν − ℓμ = 1`. -/
private theorem moebius_sub_moebius_of_det_eq_one {κ ℓ μ ν x y : ℂ} (hdet : κ * ν - ℓ * μ = 1)
    (hx : μ * x + ν ≠ 0) (hy : μ * y + ν ≠ 0) :
    (κ * x + ℓ) / (μ * x + ν) - (κ * y + ℓ) / (μ * y + ν) = (x - y) / ((μ * x + ν) * (μ * y + ν)) :=
  by rw [moebius_sub_moebius hy hx, hdet, one_mul]

/-- The inverse `S(t) = (νt − ℓ)/(κ − μt)` of the Möbius map `T(z) = (κz + ℓ)/(μz + ν)` with
`κν − ℓμ = 1` recovers `z` from `T z` off the pole of `T`. -/
private theorem moebiusInv_moebius {κ ℓ μ ν z : ℂ} (hdet : κ * ν - ℓ * μ = 1)
    (hz : μ * z + ν ≠ 0) :
    (ν * ((κ * z + ℓ) / (μ * z + ν)) - ℓ) / (κ - μ * ((κ * z + ℓ) / (μ * z + ν))) = z := by
  rw [sub_eq_neg_add κ, ← neg_mul]
  exact moebius_inv_moebius (hdet ▸ one_ne_zero) hz

/-- Off the pole of `T(z) = (κz + ℓ)/(μz + ν)`, with `κν − ℓμ = 1`, the image `T z` is off the
pole of the inverse `S(t) = (νt − ℓ)/(κ − μt)`. -/
private theorem moebiusInv_denom_ne_zero {κ ℓ μ ν z : ℂ} (hdet : κ * ν - ℓ * μ = 1)
    (hz : μ * z + ν ≠ 0) : κ - μ * ((κ * z + ℓ) / (μ * z + ν)) ≠ 0 := by
  rw [sub_eq_neg_add, ← neg_mul]
  exact neg_mul_moebius_add_ne_zero (hdet ▸ one_ne_zero) hz

/-- The denominator of `T(z) = (κz + ℓ)/(μz + ν)` at `S t = (νt − ℓ)/(κ − μt)`, for
`κν − ℓμ = 1` and `t` off the pole of `S`. -/
private theorem moebius_denom_moebiusInv {κ ℓ μ ν t : ℂ} (hdet : κ * ν - ℓ * μ = 1)
    (ht : κ - μ * t ≠ 0) : μ * ((ν * t - ℓ) / (κ - μ * t)) + ν = 1 / (κ - μ * t) := by
  field_simp
  linear_combination hdet

/-- The Möbius map `T(z) = (κz + ℓ)/(μz + ν)` with `κν − ℓμ = 1` recovers `t` from its inverse
`S(t) = (νt − ℓ)/(κ − μt)` off the pole of `S`. -/
private theorem moebius_moebiusInv {κ ℓ μ ν t : ℂ} (hdet : κ * ν - ℓ * μ = 1)
    (ht : κ - μ * t ≠ 0) :
    (κ * ((ν * t - ℓ) / (κ - μ * t)) + ℓ) / (μ * ((ν * t - ℓ) / (κ - μ * t)) + ν) = t := by
  have ht' : κ - t * μ ≠ 0 := by rwa [mul_comm]
  have hn : κ * ((ν * t - ℓ) / (κ - μ * t)) + ℓ = t / (κ - μ * t) := by
    field_simp
    linear_combination t * hdet
  rw [hn, moebius_denom_moebiusInv hdet ht]
  field_simp

/-- The set of `t` off the pole of `S(t) = (νt − ℓ)/(κ − μt)` with `S t ∈ U` is open for open
`U`. -/
private theorem isOpen_setOf_moebiusInv_mem {κ ℓ μ ν : ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {t | κ - μ * t ≠ 0 ∧ (ν * t - ℓ) / (κ - μ * t) ∈ U} :=
  ContinuousOn.isOpen_inter_preimage (s := {t | κ - μ * t ≠ 0})
    (fun t ht => (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ht).continuousWithinAt)
    (isOpen_ne_fun (by fun_prop : Continuous fun t : ℂ => κ - μ * t) continuous_const) hU

/-- **The operator identity behind DLMF 15.11.6.** Let `T(x) = (κx + ℓ)/(μx + ν)` be a Möbius map
with `κν − ℓμ = 1`, and let `f` be analytic at `T z`. For exponents under Fuchs's relation
(DLMF 15.11.2), at a point `z ≠ α, β, γ` off the pole of `T`, and with `α, β, γ` off the pole,
the left side of Riemann's equation (DLMF 15.11.1) with singular points `α, β, γ` for `f ∘ T` at
`z` is `T′(z)² = (μz + ν)⁻⁴` times the left side of Riemann's equation with singular points
`T α, T β, T γ` and the same exponents for `f` at `T z`. -/
theorem riemannEquation_residual_comp_moebius {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ ℓ μ ν z : ℂ}
    (hdet : κ * ν - ℓ * μ = 1) (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν ≠ 0) (hz : μ * z + ν ≠ 0)
    (hzα : z ≠ α) (hzβ : z ≠ β) (hzγ : z ≠ γ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f ((κ * z + ℓ) / (μ * z + ν))) :
    let T : ℂ → ℂ := fun x => (κ * x + ℓ) / (μ * x + ν)
    deriv (deriv fun x => f (T x)) z +
      ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) *
        deriv (fun x => f (T x)) z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * f (T z) =
      ((μ * z + ν) ^ 4)⁻¹ * (deriv (deriv f) (T z) +
        ((1 - a₁ - a₂) / (T z - T α) + (1 - b₁ - b₂) / (T z - T β) +
          (1 - c₁ - c₂) / (T z - T γ)) * deriv f (T z) +
        ((T α - T β) * (T α - T γ) * a₁ * a₂ / (T z - T α) +
          (T β - T α) * (T β - T γ) * b₁ * b₂ / (T z - T β) +
          (T γ - T α) * (T γ - T β) * c₁ * c₂ / (T z - T γ)) /
            ((T z - T α) * (T z - T β) * (T z - T γ)) * f (T z)) := by
  intro T
  obtain ⟨h1, h2⟩ := deriv_comp_moebius (T := T) rfl hdet hz hf
  rw [h2, h1]
  have hdiff (x y : ℂ) (hx : μ * x + ν ≠ 0) (hy : μ * y + ν ≠ 0) :
      T x - T y = (x - y) / ((μ * x + ν) * (μ * y + ν)) :=
    moebius_sub_moebius_of_det_eq_one hdet hx hy
  rw [hdiff z α hz hα, hdiff z β hz hβ, hdiff z γ hz hγ, hdiff α β hα hβ, hdiff α γ hα hγ,
    hdiff β α hβ hα, hdiff β γ hβ hγ, hdiff γ α hγ hα, hdiff γ β hγ hβ]
  have hc2 : c₂ = 1 - a₁ - a₂ - b₁ - b₂ - c₁ := by linear_combination hsum
  subst hc2
  generalize f (T z) = F0
  generalize deriv f (T z) = F1
  generalize deriv (deriv f) (T z) = F2
  have h1 : z - α ≠ 0 := sub_ne_zero.mpr hzα
  have h2 : z - β ≠ 0 := sub_ne_zero.mpr hzβ
  have h3 : z - γ ≠ 0 := sub_ne_zero.mpr hzγ
  rw [← sub_eq_zero]
  field_simp
  ring

/-- **DLMF 15.11.6**, one direction: let `T(z) = (κz + ℓ)/(μz + ν)` with `κν − ℓμ = 1`, let the
singular points `α, β, γ` lie off the pole of `T`, and let the exponents satisfy Fuchs's relation
(DLMF 15.11.2). If `f` solves Riemann's equation (DLMF 15.11.1) with singular points
`T α, T β, T γ` on an open set `V`, then `f ∘ T` solves Riemann's equation with singular points
`α, β, γ` and the same exponents on every set `U` avoiding `α, β, γ` and the pole that `T` maps
into `V`. -/
theorem riemannEquation_comp_moebius {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ ℓ μ ν : ℂ}
    (hdet : κ * ν - ℓ * μ = 1) (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν ≠ 0) {U V : Set ℂ} (hV : IsOpen V)
    (hUs : ∀ z ∈ U, μ * z + ν ≠ 0 ∧ z ≠ α ∧ z ≠ β ∧ z ≠ γ)
    (hUV : ∀ z ∈ U, (κ * z + ℓ) / (μ * z + ν) ∈ V) {f : ℂ → ℂ} :
    let T : ℂ → ℂ := fun z => (κ * z + ℓ) / (μ * z + ν)
    (DifferentiableOn ℂ f V ∧ ∀ t ∈ V, deriv (deriv f) t +
      ((1 - a₁ - a₂) / (t - T α) + (1 - b₁ - b₂) / (t - T β) +
        (1 - c₁ - c₂) / (t - T γ)) * deriv f t +
      ((T α - T β) * (T α - T γ) * a₁ * a₂ / (t - T α) +
        (T β - T α) * (T β - T γ) * b₁ * b₂ / (t - T β) +
        (T γ - T α) * (T γ - T β) * c₁ * c₂ / (t - T γ)) /
          ((t - T α) * (t - T β) * (t - T γ)) * f t = 0) →
      DifferentiableOn ℂ (fun z => f (T z)) U ∧ ∀ z ∈ U, deriv (deriv fun z => f (T z)) z +
        ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) *
          deriv (fun z => f (T z)) z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * f (T z) = 0 := by
  intro T ⟨hf, hf'⟩
  have hTx (x : ℂ) : (κ * x + ℓ) / (μ * x + ν) = T x := rfl
  have hfa := hf.analyticOnNhd hV
  have hTd (z : ℂ) (hz : μ * z + ν ≠ 0) : DifferentiableAt ℂ T z :=
    ((differentiableAt_id.const_mul κ).add_const ℓ).div
      ((differentiableAt_id.const_mul μ).add_const ν) hz
  refine ⟨fun z hz => ((hfa _ (hUV z hz)).differentiableAt.comp z
    (hTd z (hUs z hz).1)).differentiableWithinAt, fun z hz => ?_⟩
  obtain ⟨hz', hzα, hzβ, hzγ⟩ := hUs z hz
  have h := riemannEquation_residual_comp_moebius (f := f) hdet hsum hα hβ hγ hz' hzα hzβ hzγ
    (hfa _ (hUV z hz))
  simp only [hTx] at h
  rw [h, hf' _ (hUV z hz), mul_zero]

/-- **DLMF 15.11.6**: Riemann's equation is invariant under Möbius maps. Let
`T(z) = (κz + ℓ)/(μz + ν)` with `κν − ℓμ = 1`, with inverse `S(t) = (νt − ℓ)/(κ − μt)`, let the
singular points `α, β, γ` lie off the pole of `T`, and let the exponents satisfy Fuchs's relation
(DLMF 15.11.2). On an open set `U` avoiding `α, β, γ` and the pole, `w` solves Riemann's
equation (DLMF 15.11.1) with singular points `α, β, γ` if and only if `w ∘ S` solves Riemann's
equation with singular points `T α, T β, T γ` and the same exponents on the image of `U`, the set
of `t` off the pole of `S` with `S t ∈ U`. When a singular point is the pole of `T`, so that its
image is `∞`, the transformed equation is the form with one singular point at `∞`:
`TauCeti.riemannEquation_comp_moebius_iff_of_pole`. -/
theorem riemannEquation_comp_moebius_iff {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ ℓ μ ν : ℂ}
    (hdet : κ * ν - ℓ * μ = 1) (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, μ * z + ν ≠ 0 ∧ z ≠ α ∧ z ≠ β ∧ z ≠ γ) {w : ℂ → ℂ} :
    let T : ℂ → ℂ := fun z => (κ * z + ℓ) / (μ * z + ν)
    let S : ℂ → ℂ := fun t => (ν * t - ℓ) / (κ - μ * t)
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z +
      ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) * deriv w z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * w z = 0) ↔
      (DifferentiableOn ℂ (fun t => w (S t)) {t | κ - μ * t ≠ 0 ∧ S t ∈ U} ∧
        ∀ t ∈ {t | κ - μ * t ≠ 0 ∧ S t ∈ U}, deriv (deriv fun t => w (S t)) t +
          ((1 - a₁ - a₂) / (t - T α) + (1 - b₁ - b₂) / (t - T β) +
            (1 - c₁ - c₂) / (t - T γ)) * deriv (fun t => w (S t)) t +
          ((T α - T β) * (T α - T γ) * a₁ * a₂ / (t - T α) +
            (T β - T α) * (T β - T γ) * b₁ * b₂ / (t - T β) +
            (T γ - T α) * (T γ - T β) * c₁ * c₂ / (t - T γ)) /
              ((t - T α) * (t - T β) * (t - T γ)) * w (S t) = 0) := by
  intro T S
  have hTx (x : ℂ) : (κ * x + ℓ) / (μ * x + ν) = T x := rfl
  have hSx (t : ℂ) : (ν * t + -ℓ) / (-μ * t + κ) = S t := by simp only [S]; ring
  have hST (z : ℂ) (hz : μ * z + ν ≠ 0) : S (T z) = z := moebiusInv_moebius hdet hz
  have hpole (δ : ℂ) (hδ : μ * δ + ν ≠ 0) : -μ * T δ + κ ≠ 0 :=
    neg_mul_moebius_add_ne_zero (hdet ▸ one_ne_zero) hδ
  have hV : IsOpen {t | κ - μ * t ≠ 0 ∧ S t ∈ U} := isOpen_setOf_moebiusInv_mem hU
  constructor
  · -- Pull back along the inverse map `S`, with base points `T α, T β, T γ`.
    intro hw
    have hne (δ : ℂ) (hδ : μ * δ + ν ≠ 0) (t : ℂ) (htδ : S t ≠ δ) : t ≠ T δ := fun h =>
      htδ (h ▸ hST δ hδ)
    have h := riemannEquation_comp_moebius (κ := ν) (ℓ := -ℓ) (μ := -μ) (ν := κ) (f := w)
      (U := {t | κ - μ * t ≠ 0 ∧ S t ∈ U}) (by linear_combination hdet) hsum (hpole α hα)
      (hpole β hβ) (hpole γ hγ) hU
      (fun t ht => ⟨by rw [neg_mul, neg_add_eq_sub]; exact ht.1,
        hne α hα t (hUs _ ht.2).2.1, hne β hβ t (hUs _ ht.2).2.2.1,
        hne γ hγ t (hUs _ ht.2).2.2.2⟩)
      (fun t ht => by rw [hSx]; exact ht.2)
    simp only [hSx, hST α hα, hST β hβ, hST γ hγ] at h
    exact h hw
  · -- Pull back along `T`, and use `S ∘ T = id` near each point of `U`.
    intro hg
    have hTV (z : ℂ) (hz : z ∈ U) : T z ∈ {t | κ - μ * t ≠ 0 ∧ S t ∈ U} :=
      ⟨by rw [sub_eq_neg_add, ← neg_mul]; exact hpole z (hUs z hz).1,
        by rw [hST z (hUs z hz).1]; exact hz⟩
    have h := riemannEquation_comp_moebius (f := fun t => w (S t)) hdet hsum hα hβ hγ hV hUs hTV
    simp only [hTx] at h
    obtain ⟨h1, h2⟩ := h hg
    have hev (z : ℂ) (hz : z ∈ U) : (fun x => w (S (T x))) =ᶠ[𝓝 z] w :=
      Filter.mem_of_superset ((isOpen_ne_fun (by fun_prop : Continuous fun x : ℂ => μ * x + ν)
        continuous_const).mem_nhds
        (hUs z hz).1) fun x hx => (congrArg w (hST x hx) : w (S (T x)) = w x)
    refine ⟨fun z hz => ((h1 z hz).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq
      (hev z hz).symm |>.differentiableWithinAt, fun z hz => ?_⟩
    have h3 := h2 z hz
    rw [(hev z hz).deriv.deriv_eq, (hev z hz).deriv_eq, hST z (hUs z hz).1] at h3
    exact h3

/-- **The operator identity behind DLMF 15.11.6, with a singular point sent to `∞`.** Let
`T(x) = (κx + ℓ)/(μx + ν)` be a Möbius map with `κν − ℓμ = 1` whose pole is the singular point
`γ`, and let `f` be analytic at `T z`. For exponents under Fuchs's relation (DLMF 15.11.2), at a
point `z ≠ α, β` off the pole, and with `α, β` off the pole, the left side of Riemann's equation
(DLMF 15.11.1) with singular points `α, β, γ` for `f ∘ T` at `z` is `T′(z)² = (μz + ν)⁻⁴` times
the left side of Riemann's equation with singular points `T α, T β, ∞` and the same exponents for
`f` at `T z`. -/
theorem riemannEquation_residual_comp_moebius_of_pole {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ ℓ μ ν z : ℂ}
    (hdet : κ * ν - ℓ * μ = 1) (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν = 0) (hz : μ * z + ν ≠ 0)
    (hzα : z ≠ α) (hzβ : z ≠ β) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ((κ * z + ℓ) / (μ * z + ν))) :
    let T : ℂ → ℂ := fun x => (κ * x + ℓ) / (μ * x + ν)
    deriv (deriv fun x => f (T x)) z +
      ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) *
        deriv (fun x => f (T x)) z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * f (T z) =
      ((μ * z + ν) ^ 4)⁻¹ * (deriv (deriv f) (T z) +
        ((1 - a₁ - a₂) / (T z - T α) + (1 - b₁ - b₂) / (T z - T β)) * deriv f (T z) +
        ((T α - T β) * a₁ * a₂ / (T z - T α) + (T β - T α) * b₁ * b₂ / (T z - T β) + c₁ * c₂) /
          ((T z - T α) * (T z - T β)) * f (T z)) := by
  intro T
  obtain ⟨h1, h2⟩ := deriv_comp_moebius (T := T) rfl hdet hz hf
  rw [h2, h1]
  have hdiff (x y : ℂ) (hx : μ * x + ν ≠ 0) (hy : μ * y + ν ≠ 0) :
      T x - T y = (x - y) / ((μ * x + ν) * (μ * y + ν)) :=
    moebius_sub_moebius_of_det_eq_one hdet hx hy
  rw [hdiff z α hz hα, hdiff z β hz hβ, hdiff α β hα hβ, hdiff β α hβ hα]
  have hc2 : c₂ = 1 - a₁ - a₂ - b₁ - b₂ - c₁ := by linear_combination hsum
  subst hc2
  generalize f (T z) = F0
  generalize deriv f (T z) = F1
  generalize deriv (deriv f) (T z) = F2
  -- The pole is `γ = −ν/μ`, so `μx + ν = μ (x − γ)`.
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_add] at hγ
    simp [hγ] at hdet
  obtain rfl : ν = -(μ * γ) := by linear_combination hγ
  have hlin (x : ℂ) : μ * x + -(μ * γ) = μ * (x - γ) := by ring
  simp only [hlin] at hα hβ hz ⊢
  have h1 : z - α ≠ 0 := sub_ne_zero.mpr hzα
  have h2 : z - β ≠ 0 := sub_ne_zero.mpr hzβ
  have h3 : z - γ ≠ 0 := right_ne_zero_of_mul hz
  have h4 : α - γ ≠ 0 := right_ne_zero_of_mul hα
  have h5 : β - γ ≠ 0 := right_ne_zero_of_mul hβ
  rw [← sub_eq_zero]
  field_simp
  ring

/-- **DLMF 15.11.6, with a singular point sent to `∞`**: let `T(z) = (κz + ℓ)/(μz + ν)` with
`κν − ℓμ = 1`, with inverse `S(t) = (νt − ℓ)/(κ − μt)`, let the singular point `γ` be the pole of
`T` and `α, β` lie off it, and let the exponents satisfy Fuchs's relation (DLMF 15.11.2). On an
open set `U` avoiding `α, β` and the pole, `w` solves Riemann's equation (DLMF 15.11.1) with
singular points `α, β, γ` if and only if `w ∘ S` solves Riemann's equation with singular points
`T α, T β, ∞` and the same exponents on the image of `U`, the set of `t` off the pole of `S`
with `S t ∈ U`. -/
theorem riemannEquation_comp_moebius_iff_of_pole {α β γ a₁ a₂ b₁ b₂ c₁ c₂ κ ℓ μ ν : ℂ}
    (hdet : κ * ν - ℓ * μ = 1) (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1)
    (hα : μ * α + ν ≠ 0) (hβ : μ * β + ν ≠ 0) (hγ : μ * γ + ν = 0) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, μ * z + ν ≠ 0 ∧ z ≠ α ∧ z ≠ β) {w : ℂ → ℂ} :
    let T : ℂ → ℂ := fun z => (κ * z + ℓ) / (μ * z + ν)
    let S : ℂ → ℂ := fun t => (ν * t - ℓ) / (κ - μ * t)
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z +
      ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)) * deriv w z +
        ((α - β) * (α - γ) * a₁ * a₂ / (z - α) + (β - α) * (β - γ) * b₁ * b₂ / (z - β) +
          (γ - α) * (γ - β) * c₁ * c₂ / (z - γ)) / ((z - α) * (z - β) * (z - γ)) * w z = 0) ↔
      (DifferentiableOn ℂ (fun t => w (S t)) {t | κ - μ * t ≠ 0 ∧ S t ∈ U} ∧
        ∀ t ∈ {t | κ - μ * t ≠ 0 ∧ S t ∈ U}, deriv (deriv fun t => w (S t)) t +
          ((1 - a₁ - a₂) / (t - T α) + (1 - b₁ - b₂) / (t - T β)) * deriv (fun t => w (S t)) t +
          ((T α - T β) * a₁ * a₂ / (t - T α) + (T β - T α) * b₁ * b₂ / (t - T β) + c₁ * c₂) /
            ((t - T α) * (t - T β)) * w (S t) = 0) := by
  intro T S
  have hTx (z : ℂ) : (κ * z + ℓ) / (μ * z + ν) = T z := rfl
  have hST (z : ℂ) (hz : μ * z + ν ≠ 0) : S (T z) = z := moebiusInv_moebius hdet hz
  have hTS (t : ℂ) (ht : κ - μ * t ≠ 0) : T (S t) = t := moebius_moebiusInv hdet ht
  have hSz (t : ℂ) (ht : κ - μ * t ≠ 0) : μ * S t + ν ≠ 0 := by
    rw [moebius_denom_moebiusInv hdet ht]
    exact one_div_ne_zero ht
  have hSd (t : ℂ) (ht : κ - μ * t ≠ 0) : AnalyticAt ℂ S t :=
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ht
  have hTd (z : ℂ) (hz : μ * z + ν ≠ 0) : AnalyticAt ℂ T z :=
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hz
  have hV : IsOpen {t | κ - μ * t ≠ 0 ∧ S t ∈ U} := isOpen_setOf_moebiusInv_mem hU
  have hTV (z : ℂ) (hz : z ∈ U) : T z ∈ {t | κ - μ * t ≠ 0 ∧ S t ∈ U} :=
    ⟨moebiusInv_denom_ne_zero hdet (hUs z hz).1, by rw [hST z (hUs z hz).1]; exact hz⟩
  -- Near each point of `U`, `(w ∘ S) ∘ T = w`.
  have hev (z : ℂ) (hz : z ∈ U) : (fun x => w (S (T x))) =ᶠ[𝓝 z] w :=
    Filter.mem_of_superset ((isOpen_ne_fun (by fun_prop : Continuous fun x : ℂ => μ * x + ν)
      continuous_const).mem_nhds (hUs z hz).1) fun x hx => (congrArg w (hST x hx) :
        w (S (T x)) = w x)
  -- Both directions are the operator identity for `w ∘ S` at `z`, where `T z` is the point `t`.
  constructor
  · rintro ⟨hw, hw'⟩
    have hwa := hw.analyticOnNhd hU
    have hga (t : ℂ) (ht : t ∈ {t | κ - μ * t ≠ 0 ∧ S t ∈ U}) :
        AnalyticAt ℂ (fun t => w (S t)) t :=
      (hwa _ ht.2).comp (hSd t ht.1)
    refine ⟨fun t ht => (hga t ht).differentiableAt.differentiableWithinAt, fun t ht => ?_⟩
    have hz := ht.2
    have hga' : AnalyticAt ℂ (fun t => w (S t)) (T (S t)) := by
      rw [hTS t ht.1]
      exact hga t ht
    have h := riemannEquation_residual_comp_moebius_of_pole (c₁ := c₁) (c₂ := c₂) hdet hsum hα
      hβ hγ (hUs _ hz).1 (hUs _ hz).2.1 (hUs _ hz).2.2 hga'
    simp only [hTx] at h
    rw [(hev _ hz).deriv.deriv_eq, (hev _ hz).deriv_eq,
      congrArg w (hST _ (hSz t ht.1)), hw' _ hz, hTS t ht.1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (pow_ne_zero 4 (hSz t ht.1)))
  · rintro ⟨hg, hg'⟩
    have hga := hg.analyticOnNhd hV
    refine ⟨fun z hz => (((hga _ (hTV z hz)).comp (hTd z (hUs z hz).1)).differentiableAt
      |>.congr_of_eventuallyEq (hev z hz).symm).differentiableWithinAt, fun z hz => ?_⟩
    have h := riemannEquation_residual_comp_moebius_of_pole (c₁ := c₁) (c₂ := c₂) hdet hsum hα
      hβ hγ (hUs z hz).1 (hUs z hz).2.1 (hUs z hz).2.2 (hga _ (hTV z hz))
    simp only [hTx] at h
    rw [hg' _ (hTV z hz), mul_zero, (hev z hz).deriv.deriv_eq, (hev z hz).deriv_eq,
      congrArg w (hST z (hUs z hz).1)] at h
    exact h

/-! ### Exponent shifts (DLMF 15.11.8) -/

/-- **The operator identity behind DLMF 15.11.8.** For exponents under Fuchs's relation
(DLMF 15.11.2) and `z` with `z, 1 − z ∈ slitPlane`, and `w` analytic at `z`, the left side of
Riemann's equation with singular points `0, 1, ∞` and exponents
`{a₁ + ℓ, a₂ + ℓ}`, `{b₁ + μ, b₂ + μ}`, `{c₁ − ℓ − μ, c₂ − ℓ − μ}` for
`v(x) = x^ℓ (1 − x)^μ w(x)` at `z` is `z^ℓ (1 − z)^μ` times the left side of the equation with
exponents `{a₁, a₂}`, `{b₁, b₂}`, `{c₁, c₂}` for `w` at `z`. -/
theorem riemannEquation_residual_mul_cpow {a₁ a₂ b₁ b₂ c₁ c₂ ℓ μ z : ℂ}
    (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1) (hz : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w z) :
    let v : ℂ → ℂ := fun x => x ^ ℓ * (1 - x) ^ μ * w x
    deriv (deriv v) z +
      ((1 - (a₁ + ℓ) - (a₂ + ℓ)) / z + (1 - (b₁ + μ) - (b₂ + μ)) / (z - 1)) * deriv v z +
        (-((a₁ + ℓ) * (a₂ + ℓ)) / z + (b₁ + μ) * (b₂ + μ) / (z - 1) +
          (c₁ - ℓ - μ) * (c₂ - ℓ - μ)) / (z * (z - 1)) * v z =
      z ^ ℓ * (1 - z) ^ μ * (deriv (deriv w) z +
        ((1 - a₁ - a₂) / z + (1 - b₁ - b₂) / (z - 1)) * deriv w z +
          (-(a₁ * a₂) / z + b₁ * b₂ / (z - 1) + c₁ * c₂) / (z * (z - 1)) * w z) := by
  intro v
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hz10 : 1 - z ≠ 0 := slitPlane_ne_zero hz₁
  set p : ℂ → ℂ := fun x => x ^ ℓ * (1 - x) ^ μ with hp
  have hopen : IsOpen {x : ℂ | x ∈ slitPlane ∧ 1 - x ∈ slitPlane} :=
    isOpen_slitPlane.inter (isOpen_slitPlane.preimage (by fun_prop))
  -- `p′ = p (ℓ/x − μ/(1 − x))` on the open set where both powers are holomorphic.
  have hpd (x : ℂ) (hx : x ∈ slitPlane ∧ 1 - x ∈ slitPlane) :
      HasDerivAt p (p x * (ℓ * x⁻¹ - μ * (1 - x)⁻¹)) x := by
    have hx0 := slitPlane_ne_zero hx.1
    have hx10 := slitPlane_ne_zero hx.2
    refine (((hasDerivAt_id x).cpow_const (c := ℓ) hx.1).mul
      (((hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_id x)).cpow_const (c := μ) hx.2)).congr_deriv
      ?_
    simp only [id, hp, Pi.sub_apply]
    rw [cpow_sub _ _ hx0, cpow_sub _ _ hx10, cpow_one, cpow_one]
    field_simp
    ring
  have hpdd : HasDerivAt (deriv p)
      (p z * ((ℓ * z⁻¹ - μ * (1 - z)⁻¹) ^ 2 - ℓ * (z ^ 2)⁻¹ - μ * ((1 - z) ^ 2)⁻¹)) z := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.mem_of_superset (hopen.mem_nhds ⟨hz, hz₁⟩) fun x hx => (hpd x hx).deriv)
    refine ((hpd z ⟨hz, hz₁⟩).mul ((((hasDerivAt_id z).inv hz0).const_mul ℓ).sub
      ((((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).inv hz10).const_mul μ))).congr_deriv
      ?_
    simp only [id, Pi.sub_apply, Pi.inv_apply]
    field_simp
    ring
  have hpa : AnalyticAt ℂ p z :=
    (analyticAt_id.cpow analyticAt_const hz).mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hz₁)
  have hv : v = fun x => p x * w (id x) := rfl
  rw [hv, (hpa.hasDerivAt_deriv_mul_comp analyticAt_id hw).deriv,
    (hpa.deriv_mul_comp_eventuallyEq analyticAt_id hw).eq_of_nhds, hpdd.deriv,
    (hpd z ⟨hz, hz₁⟩).deriv]
  simp only [deriv_id', deriv_id, deriv_const', id, mul_one, mul_zero, add_zero]
  have hc2 : c₂ = 1 - a₁ - a₂ - b₁ - b₂ - c₁ := by linear_combination hsum
  subst hc2
  have hz1 : z - 1 ≠ 0 := fun h => hz10 (by linear_combination -h)
  have hpz : z ^ ℓ * (1 - z) ^ μ = p z := rfl
  rw [hpz]
  generalize p z = P
  generalize w z = F0
  generalize deriv w z = F1
  generalize deriv (deriv w) z = F2
  rw [← sub_eq_zero]
  field_simp
  ring

/-- **DLMF 15.11.8**: on an open set `U` where `z, 1 − z ∈ slitPlane`, and for exponents under
Fuchs's relation (DLMF 15.11.2), `w` solves Riemann's equation with singular points `0, 1, ∞`
and exponents `{a₁, a₂}`, `{b₁, b₂}`, `{c₁, c₂}` if and only if `z^ℓ (1 − z)^μ w(z)` solves the
equation with exponents `{a₁ + ℓ, a₂ + ℓ}`, `{b₁ + μ, b₂ + μ}`, `{c₁ − ℓ − μ, c₂ − ℓ − μ}`.
Restricted to `U`, multiplication by `z^ℓ (1 − z)^μ` therefore maps the first solution set onto
the second: every solution `v` of the second equation agrees on `U` with `z^ℓ (1 − z)^μ w(z)`
for the solution `w = z^{−ℓ} (1 − z)^{−μ} v` of the first, though not necessarily off `U`. -/
theorem riemannEquation_mul_cpow_iff {a₁ a₂ b₁ b₂ c₁ c₂ ℓ μ : ℂ}
    (hsum : a₁ + a₂ + b₁ + b₂ + c₁ + c₂ = 1) {U : Set ℂ} (hU : IsOpen U)
    (hUs : ∀ z ∈ U, z ∈ slitPlane ∧ 1 - z ∈ slitPlane) {w : ℂ → ℂ} :
    let v : ℂ → ℂ := fun x => x ^ ℓ * (1 - x) ^ μ * w x
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z +
      ((1 - a₁ - a₂) / z + (1 - b₁ - b₂) / (z - 1)) * deriv w z +
        (-(a₁ * a₂) / z + b₁ * b₂ / (z - 1) + c₁ * c₂) / (z * (z - 1)) * w z = 0) ↔
      (DifferentiableOn ℂ v U ∧ ∀ z ∈ U, deriv (deriv v) z +
        ((1 - (a₁ + ℓ) - (a₂ + ℓ)) / z + (1 - (b₁ + μ) - (b₂ + μ)) / (z - 1)) * deriv v z +
          (-((a₁ + ℓ) * (a₂ + ℓ)) / z + (b₁ + μ) * (b₂ + μ) / (z - 1) +
            (c₁ - ℓ - μ) * (c₂ - ℓ - μ)) / (z * (z - 1)) * v z = 0) := by
  intro v
  simp only [v]
  have hpa (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ (fun x : ℂ => x ^ ℓ * (1 - x) ^ μ) z :=
    (analyticAt_id.cpow analyticAt_const (hUs z hz).1).mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (hUs z hz).2)
  have hp0 (z : ℂ) (hz : z ∈ U) : z ^ ℓ * (1 - z) ^ μ ≠ 0 :=
    mul_ne_zero (fun h => slitPlane_ne_zero (hUs z hz).1 ((cpow_eq_zero_iff _ _).mp h).1)
      (fun h => slitPlane_ne_zero (hUs z hz).2 ((cpow_eq_zero_iff _ _).mp h).1)
  have key (z : ℂ) (hz : z ∈ U) (hw : AnalyticAt ℂ w z) := by
    have h := riemannEquation_residual_mul_cpow (ℓ := ℓ) (μ := μ) hsum (hUs z hz).1 (hUs z hz).2 hw
    simp only at h
    exact h
  constructor
  · rintro ⟨hw, hw'⟩
    have hwa := hw.analyticOnNhd hU
    refine ⟨fun z hz => ((hpa z hz).differentiableAt.mul
      (hwa z hz).differentiableAt).differentiableWithinAt, fun z hz => ?_⟩
    rw [key z hz (hwa z hz), hw' z hz, mul_zero]
  · rintro ⟨hv, hv'⟩
    have hwv : Set.EqOn (fun x => (x ^ ℓ * (1 - x) ^ μ)⁻¹ * (x ^ ℓ * (1 - x) ^ μ * w x)) w U :=
      fun z hz => inv_mul_cancel_left₀ (hp0 z hz) (w z)
    have hw : DifferentiableOn ℂ w U :=
      ((DifferentiableOn.inv (fun z hz => (hpa z hz).differentiableAt.differentiableWithinAt)
        hp0).mul hv).congr
        (fun z hz => (hwv hz).symm)
    have hwa := hw.analyticOnNhd hU
    refine ⟨hw, fun z hz => ?_⟩
    have h := key z hz (hwa z hz)
    rw [hv' z hz] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hp0 z hz)

end TauCeti
