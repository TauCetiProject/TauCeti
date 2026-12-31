/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
public import TauCeti.Analysis.SpecialFunctions.Legendre.Toroidal.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.Conformal.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Complex
import TauCeti.Analysis.InnerProductSpace.Laplacian.Polar
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Legendre.Equation

/-!
# Laplace's equation in toroidal coordinates, and toroidal harmonics

In toroidal coordinates `(η, θ, φ)` Laplace's equation separates after the factor
`(cosh η − cos θ)^{1/2}` is split off: a product

`u = (cosh η − cos θ)^{1/2} Y(η) X(θ) Z(φ)`

is harmonic where `X'' = −ν² X`, `Z'' = −μ² Z` and
`Y'' + coth η Y' = (ν² − 1/4 + μ² / sinh² η) Y`. The last equation is the associated Legendre
equation of degree `ν − 1/2` and order `μ` in the variable `cosh η`. With `ν = n` and `μ = m`
integers, this gives the toroidal harmonics

`(cosh η − cos θ)^{1/2} P^m_{n−1/2}(cosh η) cos (n θ) e^{imφ}`.

## Main definitions

* `TauCeti.toroidalHarmonic c n m`: the function above, as a function of the Cartesian
  coordinates.

## Main statements

* `TauCeti.laplacian_eq_zero_of_toroidalMap`: separation of variables, for complex separation
  constants `ν`, `μ` and any solutions `X`, `Y`, `Z` of the three equations.
* `TauCeti.toroidalHarmonic_toroidalMap`: `toroidalHarmonic c n m` in toroidal coordinates.
* `TauCeti.harmonicOnNhd_toroidalHarmonic`: `toroidalHarmonic c n m` is harmonic on
  `toroidalDomain c`, the set of points with `η > 0`.

## Implementation notes

The meridian half plane is the image of the variable `w = θ + iη` under a conformal map `m`, and
in cylindrical coordinates `ρ^{1/2} Δ u = Δ (ρ^{1/2} u) + ρ^{1/2} u / (4ρ²) + ρ^{−3/2} ∂φ² u`,
where the Laplacian on the right is that of the meridian half plane. Since
`ρ (cosh η − cos θ) = c sinh η`, the function `ρ^{1/2} u` is the product
`c^{1/2} sinh^{1/2} η Y(η) X(θ) Z(φ)` in the variable `w`, and its Laplacian there is
`|m'|² Δ (ρ^{1/2} u)`.

## References

* NIST *Digital Library of Mathematical Functions*, §14.19, <https://dlmf.nist.gov/14.19>.
* N. N. Lebedev, *Special Functions and Their Applications*, revised English edition, translated
  and edited by R. A. Silverman, Prentice-Hall, 1965, §8.10, p. 221.
* G. Kristensson, *Second Order Differential Equations: Special Functions and Their
  Classification*, Springer, 2010, Example 6.2, pp. 120–121.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Topology

namespace TauCeti

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)

/-! ### One-variable derivatives -/

/-- The second derivative of `s ↦ √(k s) v s`: the square root contributes the first-order term
`k'/k` and the potential `k''/(2k) − k'²/(4k²)`. -/
private theorem deriv_deriv_sqrt_mul {k k' : ℝ → ℝ} {k'' t : ℝ} {v : ℝ → ℂ}
    (hk : ∀ s, HasDerivAt k (k' s) s) (hk' : HasDerivAt k' k'' t) (ht : 0 < k t)
    (hv : ContDiffAt ℝ 2 v t) :
    deriv (deriv fun s ↦ (√(k s) : ℂ) * v s) t =
      √(k t) * (deriv (deriv v) t + k' t / k t * deriv v t +
        (k'' / (2 * k t) - k' t ^ 2 / (4 * k t ^ 2)) * v t) := by
  have hsqrt {s : ℝ} (hs : 0 < k s) :
      HasDerivAt (fun s ↦ (√(k s) : ℂ)) (√(k s) * (k' s / (2 * k s) : ℝ)) s := by
    refine ((hk s).sqrt hs.ne').ofReal_comp.congr_deriv ?_
    rw [← ofReal_mul]
    congr 1
    have := Real.sqrt_pos.2 hs
    field_simp
    rw [Real.sq_sqrt hs.le]
  have hpos : ∀ᶠ s in 𝓝 t, 0 < k s := (hk t).continuousAt.eventually_const_lt ht
  have hv' : HasDerivAt (deriv v) (deriv (deriv v) t) t :=
    ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hquot : HasDerivAt (fun s ↦ ((k' s / (2 * k s) : ℝ) : ℂ))
      ((k'' * (2 * k t) - k' t * (2 * k' t)) / (2 * k t) ^ 2 : ℝ) t :=
    (hk'.div ((hk t).const_mul 2) (by positivity)).ofReal_comp
  have hkt : (k t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [deriv_deriv_eq_of_hasDerivAt (φ' := fun s ↦ (√(k s) : ℂ) *
    (((k' s / (2 * k s) : ℝ) : ℂ) * v s + deriv v s)) (v := √(k t) *
      (((k' t / (2 * k t) : ℝ) : ℂ) * (((k' t / (2 * k t) : ℝ) : ℂ) * v t + deriv v t) +
        (((k'' * (2 * k t) - k' t * (2 * k' t)) / (2 * k t) ^ 2 : ℝ) * v t +
          ((k' t / (2 * k t) : ℝ) : ℂ) * deriv v t + deriv (deriv v) t)))]
  · push_cast
    field_simp
    ring
  · filter_upwards [hpos, hv.eventually (by simp)] with s hs hvs
    exact ((hsqrt hs).mul (hvs.differentiableAt two_ne_zero).hasDerivAt).congr_deriv (by ring)
  · exact ((hsqrt ht).mul ((hquot.mul (hv.differentiableAt two_ne_zero).hasDerivAt).add
      hv')).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-! ### The conformal map of the meridian half plane -/

/-- The meridian half plane as a function of `w = θ + iη`: `(ρ + iz) / c = (1 + q) / (1 − q)` with
`q = e^{iw}`. -/
private def meridianMap (w : ℂ) : ℂ := (1 + exp (w * I)) / (1 - exp (w * I))

private theorem exp_mul_I_eq (w : ℂ) : exp (w * I) = exp (-w.im + w.re * I) := by
  congr 1
  apply Complex.ext <;> simp

private theorem meridianMap_eq (w : ℂ) :
    meridianMap w = ⟨Real.sinh w.im / (Real.cosh w.im - Real.cos w.re),
      Real.sin w.re / (Real.cosh w.im - Real.cos w.re)⟩ := by
  rw [meridianMap, exp_mul_I_eq, ← sinh_add_sin_mul_I_div_cosh_sub_cos]
  apply Complex.ext
  · rw [div_ofReal_re]; simp [-ofReal_sinh, -ofReal_sin]
  · rw [div_ofReal_im]; simp [-ofReal_sinh, -ofReal_sin]

private theorem one_sub_exp_mul_I_ne_zero {w : ℂ} (hw : w.im ≠ 0) : 1 - exp (w * I) ≠ 0 := by
  rw [exp_mul_I_eq]
  exact one_sub_exp_ne_zero hw _

private theorem contDiffAt_meridianMap {w : ℂ} (hw : 1 - exp (w * I) ≠ 0) :
    ContDiffAt ℂ 2 meridianMap w := by
  have he : ContDiffAt ℂ 2 (fun w ↦ exp (w * I)) w := by fun_prop
  exact (contDiffAt_const.add he).div (contDiffAt_const.sub he) hw

/-- The conformal factor `|dζ/dw| = 1 / (cosh η − cos θ)` of the meridian half plane. -/
private theorem exists_hasDerivAt_meridianMap {w : ℂ} (hq : 1 - exp (w * I) ≠ 0) :
    ∃ d, HasDerivAt meridianMap d w ∧ ‖d‖ = (Real.cosh w.im - Real.cos w.re)⁻¹ := by
  have he : HasDerivAt (fun w ↦ exp (w * I)) (exp (w * I) * I) w := by
    simpa using ((hasDerivAt_id w).mul_const I).cexp
  have hd : HasDerivAt meridianMap (2 * I * exp (w * I) / (1 - exp (w * I)) ^ 2) w :=
    ((he.const_add 1).div (he.const_sub 1) hq).congr_deriv (by ring)
  -- `|1 − q|² = 2 |q| (cosh η − cos θ)` for `q = e^{−η + iθ}`.
  have hn : ‖1 - exp (w * I)‖ ^ 2 =
      2 * Real.exp (-w.im) * (Real.cosh w.im - Real.cos w.re) := by
    rw [← normSq_eq_norm_sq, normSq_apply, exp_mul_I_eq, exp_add_mul_I, ← ofReal_neg,
      ← ofReal_exp, ← ofReal_cos, ← ofReal_sin, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul,
      Real.cosh_eq]
    simp only [one_re, one_im, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
      I_re, I_im, mul_zero, mul_one, add_zero, zero_add]
    have hexp : Real.exp w.im * Real.exp (-w.im) = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.exp (-w.im) ^ 2 * Real.sin_sq_add_cos_sq w.re - hexp
  refine ⟨_, hd, ?_⟩
  have hD : Real.cosh w.im - Real.cos w.re ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hn
    exact hq (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hn))
  rw [norm_div, norm_pow, hn, norm_mul, norm_mul, norm_I, RCLike.norm_ofNat,
    norm_exp, mul_I_re]
  have := Real.exp_pos (-w.im)
  field_simp

/-! ### Separation of variables -/

/-- The restriction of a `C²` function to a meridian half plane, times `ρ^{1/2}`, is `C²` off the
axis. -/
private theorem contDiffAt_meridianSlice {u : 𝔼³ → ℂ} {ρ φ z : ℝ} (hρ : ρ ≠ 0)
    (hu : ContDiffAt ℝ 2 u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z]) :
    ContDiffAt ℝ 2 (fun ζ : ℂ ↦ (√ζ.re : ℂ) *
      u !₂[ζ.re * Real.cos φ, ζ.re * Real.sin φ, ζ.im]) ⟨ρ, z⟩ := by
  refine ContDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp _
    (reCLM.contDiff.contDiffAt.sqrt hρ)) (ContDiffAt.comp (⟨ρ, z⟩ : ℂ) hu
      ((contDiffAt_piLp 2).2 fun i ↦ ?_))
  fin_cases i
  exacts [reCLM.contDiff.contDiffAt.mul contDiffAt_const,
    reCLM.contDiff.contDiffAt.mul contDiffAt_const, imCLM.contDiff.contDiffAt]

/-- **Laplace's operator in cylindrical coordinates, with the factor `ρ^{1/2}` split off.** The
Laplacian on the right is that of the meridian half plane, read as `ℂ` with `ζ = ρ + iz`. -/
private theorem laplacian_eq_meridianSlice {u : 𝔼³ → ℂ} {ρ φ z : ℝ} (hρ : 0 < ρ)
    (hu : ContDiffAt ℝ 2 u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z]) :
    Δ u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z] =
      Δ (fun ζ : ℂ ↦ (√ζ.re : ℂ) * u !₂[ζ.re * Real.cos φ, ζ.re * Real.sin φ, ζ.im]) ⟨ρ, z⟩ / √ρ +
        (u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z] / (4 * ρ ^ 2) +
          deriv (deriv fun t : ℝ ↦ u !₂[ρ * Real.cos t, ρ * Real.sin t, z]) φ / ρ ^ 2) := by
  have hray : ContDiffAt ℝ 2 (fun r : ℝ ↦ u !₂[r * Real.cos φ, r * Real.sin φ, z]) ρ := by
    refine ContDiffAt.comp ρ hu ((contDiffAt_piLp 2).2 fun i ↦ ?_)
    fin_cases i
    exacts [contDiffAt_id.mul contDiffAt_const, contDiffAt_id.mul contDiffAt_const,
      contDiffAt_const]
  have hsq := deriv_deriv_sqrt_mul (k := id) (k' := fun _ ↦ 1) (fun s ↦ hasDerivAt_id s)
    (hasDerivAt_const ρ 1) hρ hray
  rw [(contDiffAt_meridianSlice hρ.ne' hu).laplacian_eq_deriv_deriv_re_add_im,
    hu.laplacian_cylindrical hρ.ne']
  simp only [id] at hsq
  simp only [hsq, deriv_const_mul_field']
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hsqrt : (√ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hρ).ne'
  simp only [real_smul]
  generalize deriv (deriv fun r : ℝ ↦ u !₂[r * Real.cos φ, r * Real.sin φ, z]) ρ = a
  generalize deriv (fun r : ℝ ↦ u !₂[r * Real.cos φ, r * Real.sin φ, z]) ρ = b
  generalize deriv (deriv fun s : ℝ ↦ u !₂[ρ * Real.cos φ, ρ * Real.sin φ, s]) z = d
  generalize deriv (deriv fun t : ℝ ↦ u !₂[ρ * Real.cos t, ρ * Real.sin t, z]) φ = e
  push_cast
  field_simp
  ring

/-- The factor `sinh^{1/2} η` removes the first-order term of the radial equation: it turns
`Y'' + coth η Y' = (ν² − 1/4 + μ² / sinh² η) Y` into `g'' = (ν² + (μ² − 1/4) / sinh² η) g` for
`g = sinh^{1/2} η Y(η)`, here with a constant factor `κ` and divided by `sinh^{1/2} η`. That `g` is
`C²` is assumed, not that `Y` is, since nothing is known about `Y` if `κ = 0`. -/
private theorem deriv_deriv_sqrt_sinh_mul {g Y : ℝ → ℂ} {κ ν μ : ℂ} {η : ℝ} (hη : 0 < η)
    (hg : ContDiffAt ℝ 2 g η) (h : g =ᶠ[𝓝 η] fun y ↦ √(Real.sinh y) * (Y y * κ))
    (hY : deriv (deriv Y) η + Real.cosh η / Real.sinh η * deriv Y η =
      (ν ^ 2 - 1 / 4 + μ ^ 2 / (Real.sinh η : ℂ) ^ 2) * Y η) :
    deriv (deriv g) η / √(Real.sinh η) =
      (ν ^ 2 + (μ ^ 2 - 1 / 4) / (Real.sinh η : ℂ) ^ 2) * (Y η * κ) := by
  have hS := Real.sinh_pos_iff.2 hη
  have hS' : (Real.sinh η : ℂ) ≠ 0 := ofReal_ne_zero.2 hS.ne'
  have hSc : ContDiffAt ℝ 2 (fun y ↦ (√(Real.sinh y) : ℂ)) η :=
    ofRealCLM.contDiff.contDiffAt.comp η (Real.contDiff_sinh.contDiffAt.sqrt hS.ne')
  have hYc : ContDiffAt ℝ 2 (fun y ↦ Y y * κ) η := by
    refine (hg.mul (hSc.inv (ofReal_ne_zero.2
      (Real.sqrt_pos.2 hS).ne'))).congr_of_eventuallyEq ?_
    filter_upwards [h, eventually_gt_nhds hη] with y hy hy₀
    have : (√(Real.sinh y) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hy₀)).ne'
    rw [hy, Pi.inv_apply]
    field_simp
  have hCS : (Real.cosh η : ℂ) ^ 2 = Real.sinh η ^ 2 + 1 := by exact_mod_cast Real.cosh_sq η
  rw [h.deriv.deriv_eq,
    deriv_deriv_sqrt_mul Real.hasDerivAt_sinh (Real.hasDerivAt_cosh η) hS hYc,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hS).ne')]
  simp only [deriv_mul_const_field']
  linear_combination (norm := (field_simp; ring)) κ * hY -
    (Y η * κ) / (4 * Real.sinh η ^ 2) * hCS

/-- In the variable `w = θ + iη` of the meridian half plane, the separated product
`g = sinh^{1/2} η Y(η) X(θ) κ` satisfies `Δ g = (μ² − 1/4) / sinh² η · g`, here divided by
`sinh^{1/2} η`. -/
private theorem laplacian_sqrt_sinh_mul {g : ℂ → ℂ} {X Y : ℝ → ℂ} {κ ν μ : ℂ} {η θ : ℝ}
    (hη : 0 < η) (hg : ContDiffAt ℝ 2 g ⟨θ, η⟩)
    (h : g =ᶠ[𝓝 ⟨θ, η⟩] fun w ↦ √(Real.sinh w.im) * (Y w.im * X w.re * κ))
    (hY : deriv (deriv Y) η + Real.cosh η / Real.sinh η * deriv Y η =
      (ν ^ 2 - 1 / 4 + μ ^ 2 / (Real.sinh η : ℂ) ^ 2) * Y η)
    (hX : deriv (deriv X) θ = -ν ^ 2 * X θ) :
    Δ g ⟨θ, η⟩ / √(Real.sinh η) =
      (μ ^ 2 - 1 / 4) / (Real.sinh η : ℂ) ^ 2 * (Y η * X θ * κ) := by
  have hxc : Continuous fun x : ℝ ↦ (⟨x, η⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hyc : ContDiff ℝ 2 fun y : ℝ ↦ (⟨θ, y⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  have h₁ : deriv (deriv fun x : ℝ ↦ g ⟨x, η⟩) θ =
      -ν ^ 2 * (Y η * X θ * κ) * √(Real.sinh η) := by
    have he : (fun x : ℝ ↦ g ⟨x, η⟩) =ᶠ[𝓝 θ] fun x ↦ √(Real.sinh η) * Y η * κ * X x := by
      filter_upwards [hxc.continuousAt.eventually h] with x hx
      rw [hx]
      ring
    rw [he.deriv.deriv_eq]
    simp only [deriv_const_mul_field', hX]
    ring
  have h₂ := deriv_deriv_sqrt_sinh_mul (g := fun y ↦ g ⟨θ, y⟩) (κ := X θ * κ) hη
    (hg.comp η hyc.contDiffAt)
    ((hyc.continuous.continuousAt.eventually h).mono fun y hy ↦ hy.trans (by ring)) hY
  rw [hg.laplacian_eq_deriv_deriv_re_add_im, h₁, add_div, h₂, mul_div_cancel_right₀ _
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hη)).ne')]
  ring

/-- Toroidal coordinates with `c = 1` as cylindrical coordinates. -/
private theorem toroidalMap_one_eq (p : ℝ × ℝ × ℝ) : toroidalMap 1 p =
    !₂[Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) * Real.cos p.2.2,
      Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) * Real.sin p.2.2,
      Real.sin p.2.1 / (Real.cosh p.1 - Real.cos p.2.1)] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Separation of variables in toroidal coordinates with `c = 1`, for a function `u` such that
`ρ^{1/2} u = sinh^{1/2} η Y(η) X(θ) Z(φ)`, where `ρ = sinh η / (cosh η − cos θ)`. -/
private theorem laplacian_eq_zero_of_toroidalMap_one {u : 𝔼³ → ℂ} {X Y Z : ℝ → ℂ} {ν μ : ℂ}
    {η θ φ : ℝ} (hη : 0 < η) (hu : ContDiffAt ℝ 2 u (toroidalMap 1 (η, θ, φ)))
    (h : ∀ᶠ p in 𝓝 (η, θ, φ),
      √(Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1)) * u (toroidalMap 1 p) =
        √(Real.sinh p.1) * (Y p.1 * X p.2.1 * Z p.2.2))
    (hY : deriv (deriv Y) η + Real.cosh η / Real.sinh η * deriv Y η =
      (ν ^ 2 - 1 / 4 + μ ^ 2 / (Real.sinh η : ℂ) ^ 2) * Y η)
    (hX : deriv (deriv X) θ = -ν ^ 2 * X θ) (hZ : deriv (deriv Z) φ = -μ ^ 2 * Z φ) :
    Δ u (toroidalMap 1 (η, θ, φ)) = 0 := by
  have hD := cosh_sub_cos_pos hη.ne' θ
  have hS := Real.sinh_pos_iff.2 hη
  simp only [toroidalMap_one_eq] at hu h ⊢
  set ρ := Real.sinh η / (Real.cosh η - Real.cos θ) with hρdef
  set z := Real.sin θ / (Real.cosh η - Real.cos θ)
  have hρ : 0 < ρ := div_pos hS hD
  have hρs : (√ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hρ).ne'
  have hu₀ : √ρ * u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z] = √(Real.sinh η) * (Y η * X θ * Z φ) :=
    h.self_of_nhds
  -- The angular part.
  have hφ : √ρ * deriv (deriv fun t : ℝ ↦ u !₂[ρ * Real.cos t, ρ * Real.sin t, z]) φ =
      -μ ^ 2 * (√(Real.sinh η) * (Y η * X θ * Z φ)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (η, θ, t)) φ := by fun_prop
    have he : (fun t : ℝ ↦ √ρ * u !₂[ρ * Real.cos t, ρ * Real.sin t, z]) =ᶠ[𝓝 φ]
        fun t ↦ √(Real.sinh η) * (Y η * X θ) * Z t :=
      (hc.eventually h).mono fun t ht ↦ ht.trans (by ring)
    have := he.deriv.deriv_eq
    simp only [deriv_const_mul_field', hZ] at this
    rw [this]
    ring
  -- The meridian part, in the variable `w = θ + iη`.
  let W : ℂ → ℂ := fun ζ ↦ √ζ.re * u !₂[ζ.re * Real.cos φ, ζ.re * Real.sin φ, ζ.im]
  have hm : meridianMap ⟨θ, η⟩ = ⟨ρ, z⟩ := meridianMap_eq _
  have hWm : W ∘ meridianMap =ᶠ[𝓝 ⟨θ, η⟩] fun w ↦
      √(Real.sinh w.im) * (Y w.im * X w.re * Z φ) := by
    have hc : ContinuousAt (fun w : ℂ ↦ (w.im, w.re, φ)) ⟨θ, η⟩ := by fun_prop
    filter_upwards [hc.eventually h] with w hw
    simpa only [Function.comp_apply, W, meridianMap_eq] using hw
  have hWc : ContDiffAt ℝ 2 W (meridianMap ⟨θ, η⟩) := hm ▸ contDiffAt_meridianSlice hρ.ne' hu
  have hq : 1 - exp ((⟨θ, η⟩ : ℂ) * I) ≠ 0 := one_sub_exp_mul_I_ne_zero hη.ne'
  have hmc := contDiffAt_meridianMap hq
  obtain ⟨d, hd, hdn⟩ := exists_hasDerivAt_meridianMap hq
  have hΔ := laplacian_sqrt_sinh_mul hη (hWc.comp _ (hmc.restrict_scalars ℝ)) hWm hY hX
  rw [laplacian_comp_eq_norm_deriv_sq_smul hWc hmc, hd.deriv, hdn, hm, real_smul, div_eq_iff
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 hS).ne')] at hΔ
  -- `|m'|² = (cosh η − cos θ)⁻²` and `sinh η = ρ (cosh η − cos θ)`.
  have hS' : (Real.sinh η : ℂ) = ρ * (Real.cosh η - Real.cos θ : ℝ) := by
    rw [← ofReal_mul, hρdef, div_mul_cancel₀ _ hD.ne']
  have hρ₂ : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hD' : ((Real.cosh η - Real.cos θ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.ne'
  rw [hS', ofReal_pow, ofReal_inv] at hΔ
  have hcyl : Δ u !₂[ρ * Real.cos φ, ρ * Real.sin φ, z] = Δ W ⟨ρ, z⟩ / √ρ + _ :=
    laplacian_eq_meridianSlice hρ hu
  rw [hcyl]
  refine (mul_eq_zero.1 ?_).resolve_left hρs
  linear_combination (norm := (field_simp; ring))
    ((Real.cosh η - Real.cos θ : ℝ) : ℂ) ^ 2 * hΔ + hu₀ / (4 * ρ ^ 2) + hφ / ρ ^ 2

variable {c : ℝ} {n m : ℤ} {u : 𝔼³ → ℂ}

/-- **Separation of variables for Laplace's equation in toroidal coordinates.** Let `u` be a
function on space that is `C²` at the point with toroidal coordinates `(η, θ, φ)`, `η ≠ 0`, and
that is `(cosh η − cos θ)^{1/2} Y(η) X(θ) Z(φ)` in toroidal coordinates near that point. If
`Y'' + coth η Y' = (ν² − 1/4 + μ² / sinh² η) Y` at `η`, `X'' = −ν² X` at `θ` and `Z'' = −μ² Z`
at `φ`, then `Δ u = 0` at the point. -/
theorem laplacian_eq_zero_of_toroidalMap (hc : c ≠ 0) {X Y Z : ℝ → ℂ} {ν μ : ℂ} {η θ φ : ℝ}
    (hη : η ≠ 0) (hu : ContDiffAt ℝ 2 u (toroidalMap c (η, θ, φ)))
    (h : ∀ᶠ p in 𝓝 (η, θ, φ), u (toroidalMap c p) =
      √(Real.cosh p.1 - Real.cos p.2.1) * (Y p.1 * X p.2.1 * Z p.2.2))
    (hY : deriv (deriv Y) η + Real.cosh η / Real.sinh η * deriv Y η =
      (ν ^ 2 - 1 / 4 + μ ^ 2 / (Real.sinh η : ℂ) ^ 2) * Y η)
    (hX : deriv (deriv X) θ = -ν ^ 2 * X θ) (hZ : deriv (deriv Z) φ = -μ ^ 2 * Z φ) :
    Δ u (toroidalMap c (η, θ, φ)) = 0 := by
  wlog hη' : 0 < η generalizing η φ Y Z
  · -- The points `(-η, θ, φ)` and `(η, θ, φ + π)` coincide.
    have hneg (s t r : ℝ) : toroidalMap c (s, t, r) = toroidalMap c (-s, t, r + Real.pi) := by
      rw [← toroidalMap_neg, neg_neg]
    rw [hneg] at hu ⊢
    refine this (Y := fun s ↦ Y (-s)) (Z := fun r ↦ Z (r - Real.pi)) (neg_ne_zero.2 hη) hu ?_ ?_ ?_
      (neg_pos.2 (hη.lt_or_gt.resolve_right hη'))
    · have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, p.2.2 - Real.pi))
          (-η, θ, φ + Real.pi) := by fun_prop
      have ht : Tendsto (fun p : ℝ × ℝ × ℝ ↦ (-p.1, p.2.1, p.2.2 - Real.pi))
          (𝓝 (-η, θ, φ + Real.pi)) (𝓝 (η, θ, φ)) := by simpa [ContinuousAt] using hc
      filter_upwards [ht.eventually h] with p hp
      rw [hneg, neg_neg, sub_add_cancel] at hp
      simpa [-ofReal_cosh, -ofReal_cos] using hp
    · have hd : deriv (fun s ↦ Y (-s)) = fun s ↦ -deriv Y (-s) := funext fun s ↦ deriv_comp_neg Y s
      have hd' : deriv (fun s ↦ -deriv Y (-s)) (-η) = deriv (deriv Y) η := by
        rw [deriv.fun_neg, deriv_comp_neg (deriv Y), neg_neg, neg_neg]
      rw [hd, hd']
      simp only [Real.cosh_neg, Real.sinh_neg, neg_neg, ofReal_neg, neg_sq, div_neg, neg_mul_neg]
      exact hY
    · have hd : deriv (fun r ↦ Z (r - Real.pi)) = fun r ↦ deriv Z (r - Real.pi) :=
        funext fun r ↦ deriv_comp_sub_const Z Real.pi r
      rw [hd, deriv_comp_sub_const (deriv Z), add_sub_cancel_right]
      exact hZ
  rw [toroidalMap_eq_smul] at hu ⊢
  have h' : ∀ᶠ p in 𝓝 (η, θ, φ),
      √(Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1)) * u (c • toroidalMap 1 p) =
        √(Real.sinh p.1) * (Y p.1 * X p.2.1 * Z p.2.2) := by
    filter_upwards [h, continuous_fst.continuousAt.eventually_const_lt hη'] with p hp hp₀
    rw [← toroidalMap_eq_smul, hp, ← mul_assoc, ← ofReal_mul,
      Real.sqrt_div (Real.sinh_pos_iff.2 hp₀).le,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 (cosh_sub_cos_pos hp₀.ne' _)).ne']
  have h₁ := laplacian_eq_zero_of_toroidalMap_one (u := fun x ↦ u (c • x)) hη'
    (hu.comp _ (contDiff_const_smul c).contDiffAt) h' hY hX hZ
  rw [laplacian_comp_smul_right] at h₁
  exact (smul_eq_zero.1 h₁).resolve_left (pow_ne_zero 2 hc)

/-! ### Toroidal harmonics -/

private theorem cosh_sub_one_mem_slitPlane {η : ℝ} (hη : η ≠ 0) :
    (Real.cosh η : ℂ) - 1 ∈ slitPlane := by
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]
  exact sub_pos.2 (Real.one_lt_cosh.2 hη)

private theorem contDiffAt_associatedLegendreP_cosh {ν μ : ℂ} {η : ℝ} (hη : η ≠ 0) :
    ContDiffAt ℂ 2 (associatedLegendreP ν μ) (Real.cosh η) :=
  (analyticOnNhd_associatedLegendreP ν μ _ (cosh_sub_one_mem_slitPlane hη)).contDiffAt

private theorem deriv_deriv_cos_mul (ν : ℂ) (θ : ℝ) :
    deriv (deriv fun t : ℝ ↦ cos (ν * t)) θ = -ν ^ 2 * cos (ν * θ) := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ν * (t : ℂ)) ν t := by
    simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul ν
  have hc (t : ℝ) : HasDerivAt (fun t : ℝ ↦ cos (ν * t)) (-sin (ν * t) * ν) t :=
    HasDerivAt.comp (h₂ := cos) t (Complex.hasDerivAt_cos _) (hl t)
  have hs : HasDerivAt (fun t : ℝ ↦ sin (ν * t)) (cos (ν * θ) * ν) θ :=
    HasDerivAt.comp (h₂ := sin) θ (Complex.hasDerivAt_sin _) (hl θ)
  exact deriv_deriv_eq_of_hasDerivAt (Eventually.of_forall hc)
    ((hs.neg.mul_const ν).congr_deriv (by ring))

private theorem deriv_deriv_exp_mul_I (μ : ℂ) (φ : ℝ) :
    deriv (deriv fun t : ℝ ↦ exp (μ * t * I)) φ = -μ ^ 2 * exp (μ * φ * I) := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ) * I) (μ * I) t := by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).const_mul μ).mul_const I
  exact deriv_deriv_eq_of_hasDerivAt (Eventually.of_forall fun t ↦ (hl t).cexp)
    (((hl φ).cexp.mul_const (μ * I)).congr_deriv (by
      linear_combination μ ^ 2 * exp (μ * φ * I) * I_sq))

/-- The toroidal harmonic `(cosh η − cos θ)^{1/2} P^m_{n−1/2}(cosh η) cos (n θ) e^{imφ}` as a
function of the Cartesian coordinates, where `(η, θ, φ) = toroidalCoord c x`. It is meaningful on
`toroidalDomain c`, for `c ≠ 0`. -/
def toroidalHarmonic (c : ℝ) (n m : ℤ) (x : 𝔼³) : ℂ :=
  √(Real.cosh (toroidalCoord c x).1 - Real.cos (toroidalCoord c x).2.1) *
    (associatedLegendreP (n - 1 / 2) m (Real.cosh (toroidalCoord c x).1) *
      cos (n * (toroidalCoord c x).2.1) * exp (m * (toroidalCoord c x).2.2 * I))

theorem toroidalHarmonic_def (c : ℝ) (n m : ℤ) (x : 𝔼³) :
    toroidalHarmonic c n m x =
      √(Real.cosh (toroidalCoord c x).1 - Real.cos (toroidalCoord c x).2.1) *
        (associatedLegendreP (n - 1 / 2) m (Real.cosh (toroidalCoord c x).1) *
          cos (n * (toroidalCoord c x).2.1) * exp (m * (toroidalCoord c x).2.2 * I)) := (rfl)

private theorem exp_mul_I_zpow (t : ℝ) (k : ℤ) : exp (t * I) ^ k = exp (k * t * I) := by
  rw [← exp_intCast_mul, mul_assoc]

private theorem re_exp_mul_I_zpow (t : ℝ) (k : ℤ) :
    ((exp (t * I) ^ k).re : ℂ) = cos (k * t) := by
  rw [exp_mul_I_zpow, ← ofReal_intCast, ← ofReal_mul, exp_ofReal_mul_I_re, ofReal_cos]

/-- Without angles: the factors `cos θ`, `cos (n θ)`, `e^{imφ}` with `θ = arg q` and `φ = arg w` are
functions of `q / |q| = e^{iθ}` and `w / |w| = e^{iφ}`, which have no branch cut. -/
private theorem sqrt_mul_cos_mul_exp_eq {q w : ℂ} (hq : q ≠ 0) (hw : w ≠ 0) (a : ℝ) (P : ℂ)
    (n m : ℤ) :
    √(a - Real.cos (arg q)) * (P * cos (n * arg q) * exp (m * arg w * I)) =
      √(a - (q / ‖q‖).re) * (P * (((q / ‖q‖) ^ n).re : ℂ) * (w / ‖w‖) ^ m) := by
  rw [← exp_arg_mul_I hq, ← exp_arg_mul_I hw, re_exp_mul_I_zpow, exp_mul_I_zpow,
    exp_ofReal_mul_I_re]

/-- **A toroidal harmonic in toroidal coordinates**: at `toroidalMap c (η, θ, φ)`, `η > 0`, the
value is `(cosh η − cos θ)^{1/2} P^m_{n−1/2}(cosh η) cos (n θ) e^{imφ}`, for all real `θ`, `φ`. -/
theorem toroidalHarmonic_toroidalMap (hc : c ≠ 0) (n m : ℤ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.1) :
    toroidalHarmonic c n m (toroidalMap c p) =
      √(Real.cosh p.1 - Real.cos p.2.1) *
        (associatedLegendreP (n - 1 / 2) m (Real.cosh p.1) * cos (n * p.2.1) *
          exp (m * p.2.2 * I)) := by
  have hr : 0 < Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) :=
    div_pos (Real.sinh_pos_iff.2 hp) (cosh_sub_cos_pos hp.ne' _)
  have hx := toroidalMap_mem_toroidalDomain hc hp.ne'
  have hn : ‖exp (-p.1 + p.2.1 * I)‖ = Real.exp (-p.1) := by simp [norm_exp]
  have hq : exp (-p.1 + p.2.1 * I) / ‖exp (-p.1 + p.2.1 * I)‖ = exp (p.2.1 * I) := by
    rw [hn, exp_add, ofReal_exp, ofReal_neg, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rw [toroidalHarmonic_def, toroidalCoord_fst, toroidalCoord_snd_fst, toroidalCoord_snd_snd,
    sqrt_mul_cos_mul_exp_eq (toroidalParameter_ne_zero hx)
    (horizontal_ne_zero_of_mem_toroidalDomain hc hx), toroidalParameter_toroidalMap hc hp,
    toroidalMap_horizontal hc, hq, hn, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hr.ne'), Real.log_exp,
    neg_neg, re_exp_mul_I_zpow, exp_mul_I_zpow, exp_ofReal_mul_I_re]

/-- For `c = 0`, where there are no toroidal coordinates, the function is constant. -/
private theorem toroidalHarmonic_zero (n m : ℤ) :
    toroidalHarmonic 0 n m = fun _ ↦ toroidalHarmonic 0 n m 0 := by
  ext x
  simp [toroidalHarmonic_def, toroidalParameter_def, toroidalMeridian_def]

/-- A toroidal harmonic is `C²` on `toroidalDomain c`. -/
private theorem contDiffAt_toroidalHarmonic {x : 𝔼³} (hx : x ∈ toroidalDomain c) :
    ContDiffAt ℝ 2 (toroidalHarmonic c n m) x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [toroidalHarmonic_zero]
    exact contDiffAt_const
  have hunit {f : 𝔼³ → ℂ} (hf : ContDiffAt ℝ 2 f x) (h : f x ≠ 0) (k : ℤ) :
      ContDiffAt ℝ 2 (fun y ↦ (f y / ‖f y‖) ^ k) x :=
    ContDiffAt.zpow (hf.mul ((ofRealCLM.contDiff.contDiffAt.comp x (hf.norm ℝ h)).inv
      (by simpa using h))) (Or.inl (mul_ne_zero h (by simpa using h)))
  have hq := toroidalParameter_ne_zero hx
  have hqc := contDiffAt_toroidalParameter (n := 2) hx
  have hw := horizontal_ne_zero_of_mem_toroidalDomain hc hx
  have hη := toroidalCoord_fst_pos hc hx
  have hcosh : ContDiffAt ℝ 2 (fun y ↦ Real.cosh (-Real.log ‖toroidalParameter c y‖)) x :=
    ((hqc.norm ℝ hq).log (norm_ne_zero_iff.2 hq)).neg.cosh
  have hre (k : ℤ) := reCLM.contDiff.contDiffAt.comp x (hunit hqc hq k)
  have hcos : Real.cosh (-Real.log ‖toroidalParameter c x‖) -
      (toroidalParameter c x / ‖toroidalParameter c x‖).re ≠ 0 := by
    rw [← exp_arg_mul_I hq, exp_ofReal_mul_I_re, ← toroidalCoord_fst]
    exact (cosh_sub_cos_pos hη.ne' _).ne'
  have hsqrt : ContDiffAt ℝ 2 (fun y ↦ √(Real.cosh (-Real.log ‖toroidalParameter c y‖) -
      (toroidalParameter c y / ‖toroidalParameter c y‖).re)) x :=
    (hcosh.sub (by simpa only [zpow_one, Function.comp_def, reCLM_apply] using hre 1)).sqrt hcos
  have hP : ContDiffAt ℝ 2 (fun y ↦ associatedLegendreP (n - 1 / 2) m
      (Real.cosh (-Real.log ‖toroidalParameter c y‖))) x := by
    refine ContDiffAt.comp x (ContDiffAt.restrict_scalars ℝ
      (contDiffAt_associatedLegendreP_cosh ?_)) (ofRealCLM.contDiff.contDiffAt.comp x hcosh)
    rw [← toroidalCoord_fst]
    exact hη.ne'
  have hF := (ofRealCLM.contDiff.contDiffAt.comp x hsqrt).mul
    ((hP.mul (ofRealCLM.contDiff.contDiffAt.comp x (hre n))).mul
      (hunit (contDiffAt_horizontal c x) hw m))
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_toroidalDomain c).mem_nhds hx] with y hy
  rw [toroidalHarmonic_def, toroidalCoord_fst, toroidalCoord_snd_fst, toroidalCoord_snd_snd]
  exact sqrt_mul_cos_mul_exp_eq (toroidalParameter_ne_zero hy)
    (horizontal_ne_zero_of_mem_toroidalDomain hc hy) _ _ _ _

/-- **Toroidal harmonics are harmonic.** For integers `n`, `m`, the function
`(cosh η − cos θ)^{1/2} P^m_{n−1/2}(cosh η) cos (n θ) e^{imφ}`, written in Cartesian coordinates
through toroidal coordinates, is harmonic on the open set of points with `η > 0`: all of space
except the axis `x = y = 0` and the circle `x² + y² = c²`, `z = 0`. (For `c = 0`, where there are no
toroidal coordinates, `toroidalHarmonic c n m` is constant.) -/
theorem harmonicOnNhd_toroidalHarmonic (c : ℝ) (n m : ℤ) :
    HarmonicOnNhd (toroidalHarmonic c n m) (toroidalDomain c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [toroidalHarmonic_zero]
    exact fun x _ ↦ harmonicAt_const _
  have key {x : 𝔼³} (hx : x ∈ toroidalDomain c) : Δ (toroidalHarmonic c n m) x = 0 := by
    have hη := toroidalCoord_fst_pos hc hx
    have hxc := toroidalMap_toroidalCoord hc hx
    rw [← hxc]
    refine laplacian_eq_zero_of_toroidalMap hc (ν := n) (μ := m)
      (Y := fun t ↦ associatedLegendreP (n - 1 / 2) m (Real.cosh t)) (X := fun t ↦ cos (n * t))
      (Z := fun t ↦ exp (m * t * I)) hη.ne' ?_ ?_ ?_ ?_ ?_
    · simpa only [Prod.mk.eta, hxc] using contDiffAt_toroidalHarmonic hx
    · filter_upwards [continuous_fst.continuousAt.eventually_const_lt hη] with p hp
      exact toroidalHarmonic_toroidalMap hc n m hp
    · have h := (contDiffAt_associatedLegendreP_cosh (ν := n - 1 / 2) (μ := m)
        hη.ne').legendreEquation_comp_cosh hη.ne'
        (associatedLegendreP_legendreEquation _ _ (cosh_sub_one_mem_slitPlane hη.ne'))
      exact h.trans (by ring)
    · exact deriv_deriv_cos_mul n _
    · exact deriv_deriv_exp_mul_I m _
  exact fun x hx ↦ ⟨contDiffAt_toroidalHarmonic hx,
    ((isOpen_toroidalDomain c).eventually_mem hx).mono fun y hy ↦ key hy⟩

end TauCeti
