/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Algebra.Field.LinearFractional

/-!
# Toroidal coordinates

The toroidal coordinates (DLMF 14.19.1) with parameter `c` are the map

`(η, θ, φ) ↦ (c sinh η cos φ / D, c sinh η sin φ / D, c sin θ / D)`, `D = cosh η - cos θ`.

In a meridian half plane, with cylindrical radius `ρ` and height `z`, they are the conformal map
`(ρ + i z) / c = (1 + q) / (1 - q)` of the unit disk `|q| < 1` onto the right half plane, with
`q = e^{-η + iθ}`. So `q = (ζ - 1) / (ζ + 1)` for `ζ = (ρ + i z) / c`, which gives explicit inverse
formulas `η = -log |q|`, `θ = arg q`.

For `c ≠ 0` the coordinates with `η > 0` cover space without the `z`-axis (where `η = 0`) and
without the focal circle `z = 0`, `x² + y² = c²` (approached as `η → ∞`), and each such point has
exactly one pair of angles `θ`, `φ` in `(-π, π]`.

## Main definitions

* `TauCeti.toroidalMap`: toroidal coordinates.
* `TauCeti.toroidalDomain c`: space without the `z`-axis and the focal circle.
* `TauCeti.toroidalMeridian`: the normalized position `(ρ + i z) / c` in the meridian half plane.
* `TauCeti.toroidalParameter`: the complex number `e^{-η + iθ}` in Cartesian coordinates.
* `TauCeti.toroidalCoord`: the inverse of toroidal coordinates, with both angles in `(-π, π]`.

## Main statements

* `TauCeti.toroidalMap_bijOn`: toroidal coordinates with `η > 0` and angles in `(-π, π]` are a
  bijection onto `toroidalDomain c`; `TauCeti.toroidalMap_toroidalCoord` and
  `TauCeti.toroidalCoord_toroidalMap` say that `toroidalCoord c` is the inverse.
* `TauCeti.toroidalMap_image`: the image of all `(η, θ, φ)` with `η > 0` is `toroidalDomain c`.
* `TauCeti.toroidalParameter_toroidalMap`: the parameter of the point `(η, θ, φ)`, for all real
  angles.
* `TauCeti.contDiffAt_toroidalParameter`: the parameter is smooth on `toroidalDomain c`.

## References

* NIST *Digital Library of Mathematical Functions*, §14.19(i), <https://dlmf.nist.gov/14.19>:
  14.19.1.
* N. N. Lebedev, *Special Functions and Their Applications*, revised English edition, translated
  and edited by R. A. Silverman, Prentice-Hall, 1965, §8.10, p. 221.
-/

public section

noncomputable section

open Complex Set
open scoped Real

namespace TauCeti

/-- Toroidal coordinates (DLMF 14.19.1): `(η, θ, φ) ↦ (x, y, z)` with
`x + iy = c sinh η e^{iφ} / (cosh η − cos θ)` and `z = c sin θ / (cosh η − cos θ)`. -/
def toroidalMap (c : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * Real.sinh p.1 * Real.cos p.2.2 / (Real.cosh p.1 - Real.cos p.2.1),
    c * Real.sinh p.1 * Real.sin p.2.2 / (Real.cosh p.1 - Real.cos p.2.1),
    c * Real.sin p.2.1 / (Real.cosh p.1 - Real.cos p.2.1)]

theorem toroidalMap_def (c : ℝ) (p : ℝ × ℝ × ℝ) :
    toroidalMap c p = !₂[c * Real.sinh p.1 * Real.cos p.2.2 / (Real.cosh p.1 - Real.cos p.2.1),
      c * Real.sinh p.1 * Real.sin p.2.2 / (Real.cosh p.1 - Real.cos p.2.1),
      c * Real.sin p.2.1 / (Real.cosh p.1 - Real.cos p.2.1)] := (rfl)

/-- The coordinate `x` of `toroidalMap c (η, θ, φ)` is `c sinh η cos φ / (cosh η − cos θ)`. -/
@[simp]
theorem toroidalMap_apply_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    toroidalMap c p 0 =
      c * Real.sinh p.1 * Real.cos p.2.2 / (Real.cosh p.1 - Real.cos p.2.1) := (rfl)

/-- The coordinate `y` of `toroidalMap c (η, θ, φ)` is `c sinh η sin φ / (cosh η − cos θ)`. -/
@[simp]
theorem toroidalMap_apply_one (c : ℝ) (p : ℝ × ℝ × ℝ) :
    toroidalMap c p 1 =
      c * Real.sinh p.1 * Real.sin p.2.2 / (Real.cosh p.1 - Real.cos p.2.1) := (rfl)

/-- The coordinate `z` of `toroidalMap c (η, θ, φ)` is `c sin θ / (cosh η − cos θ)`. -/
@[simp]
theorem toroidalMap_apply_two (c : ℝ) (p : ℝ × ℝ × ℝ) :
    toroidalMap c p 2 = c * Real.sin p.2.1 / (Real.cosh p.1 - Real.cos p.2.1) := (rfl)

/-- The parameter `c` of toroidal coordinates is a scale factor. -/
theorem toroidalMap_eq_smul (c : ℝ) (p : ℝ × ℝ × ℝ) : toroidalMap c p = c • toroidalMap 1 p := by
  ext i; fin_cases i <;> simp <;> ring

/-- Changing the sign of `η` turns the point by the angle `π` around the `z`-axis. -/
theorem toroidalMap_neg (c η θ φ : ℝ) :
    toroidalMap c (-η, θ, φ) = toroidalMap c (η, θ, φ + π) := by
  ext i; fin_cases i <;> simp

/-- Off `η = 0` the denominator `cosh η − cos θ` of toroidal coordinates is positive. -/
theorem cosh_sub_cos_pos {η : ℝ} (hη : η ≠ 0) (θ : ℝ) : 0 < Real.cosh η - Real.cos θ :=
  sub_pos.2 ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.2 hη))

/-- Off `η = 0` the number `e^{−η + iθ}` is not on the unit circle, so it is not `1`. -/
theorem one_sub_exp_ne_zero {η : ℝ} (hη : η ≠ 0) (θ : ℝ) :
    1 - exp (-η + θ * I) ≠ 0 := by
  refine sub_ne_zero.2 fun h ↦ hη ?_
  simpa [norm_exp] using (congrArg norm h).symm

/-- **The meridian half plane in toroidal coordinates**:
`(sinh η + i sin θ) / (cosh η − cos θ) = (1 + q) / (1 − q)` with `q = e^{−η + iθ}`. If `q = 1`,
both denominators vanish and both sides are `0`. -/
theorem sinh_add_sin_mul_I_div_cosh_sub_cos (η θ : ℝ) :
    ((Real.sinh η : ℂ) + Real.sin θ * I) / ((Real.cosh η - Real.cos θ : ℝ) : ℂ) =
      (1 + exp (-η + θ * I)) / (1 - exp (-η + θ * I)) := by
  have h₁ : exp (-η + θ * I) = (cosh η - sinh η) * (cos θ + sin θ * I) := by
    rw [exp_add, exp_mul_I, cosh_sub_sinh]
  by_cases hD : ((Real.cosh η - Real.cos θ : ℝ) : ℂ) = 0
  · have h : Real.cosh η = Real.cos θ := sub_eq_zero.1 (ofReal_eq_zero.1 hD)
    obtain rfl : η = 0 := by
      by_contra hη
      exact (cosh_sub_cos_pos hη θ).ne' (sub_eq_zero.2 h)
    have hcos : Real.cos θ = 1 := by simpa using h.symm
    have hsin : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h₁, ← ofReal_cos, ← ofReal_sin, hcos, hsin]
    simp
  have hq : 1 - exp (-η + θ * I) ≠ 0 := by
    rcases eq_or_ne η 0 with rfl | hη
    · refine sub_ne_zero.2 fun h ↦ hD ?_
      have hcos : 1 = Real.cos θ := by
        simpa [-ofReal_cos, exp_ofReal_mul_I_re] using congrArg re h
      simp [← hcos]
    · exact one_sub_exp_ne_zero hη θ
  rw [div_eq_div_iff hD hq, h₁]
  push_cast
  linear_combination -(cos θ + sin θ * I) * cosh_sq_sub_sinh_sq (η : ℂ) +
    (cosh η - sinh η) * sin_sq_add_cos_sq (θ : ℂ) - (cosh η - sinh η) * sin θ ^ 2 * I_sq

/-- Space without the `z`-axis and without the focal circle `z = 0`, `x² + y² = c²`: the points
that have toroidal coordinates with parameter `c ≠ 0` and `η > 0`. -/
def toroidalDomain (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ x 0 ^ 2 + x 1 ^ 2 ≠ c ^ 2)}

/-- A point lies in `toroidalDomain c` if it is neither on the `z`-axis nor on the focal circle. -/
@[simp]
theorem mem_toroidalDomain {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ toroidalDomain c ↔ (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧ (x 2 ≠ 0 ∨ x 0 ^ 2 + x 1 ^ 2 ≠ c ^ 2) :=
  Iff.rfl

/-- `toroidalDomain c` is open. -/
theorem isOpen_toroidalDomain (c : ℝ) : IsOpen (toroidalDomain c) := by
  have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x i := by fun_prop
  exact ((isOpen_ne_fun (h 0) continuous_const).union (isOpen_ne_fun (h 1) continuous_const)).inter
    ((isOpen_ne_fun (h 2) continuous_const).union
      (isOpen_ne_fun (((h 0).pow 2).add ((h 1).pow 2)) continuous_const))

/-- The normalized position `ζ = (ρ + iz) / c` in the meridian half plane of a point with
Cartesian coordinates `(x, y, z)`: its real part `(x² + y²)^{1/2} / |c|` is nonnegative. -/
def toroidalMeridian (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ‖(x 0 + x 1 * I) / c‖ + (x 2 / c : ℝ) * I

theorem toroidalMeridian_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalMeridian c x = ‖(x 0 + x 1 * I) / c‖ + (x 2 / c : ℝ) * I := (rfl)

@[simp]
theorem toroidalMeridian_re (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (toroidalMeridian c x).re = ‖(x 0 + x 1 * I) / c‖ := by
  simp [toroidalMeridian_def]

@[simp]
theorem toroidalMeridian_im (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (toroidalMeridian c x).im = x 2 / c := by
  simp [toroidalMeridian_def]

/-- The complex number `q = e^{−η + iθ}` of a point with toroidal coordinates `(η, θ, φ)`, in
Cartesian coordinates: `q = (ζ − 1) / (ζ + 1)` with `ζ = toroidalMeridian c x`. -/
def toroidalParameter (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (toroidalMeridian c x - 1) / (toroidalMeridian c x + 1)

theorem toroidalParameter_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalParameter c x = (toroidalMeridian c x - 1) / (toroidalMeridian c x + 1) := (rfl)

/-- The toroidal coordinates `(η, θ, φ)` of a point given by its Cartesian coordinates, with
`θ` and `φ` in `(−π, π]`: `−η + iθ = log q` for `q = toroidalParameter c x`, and `φ` is the
argument of `(x + iy) / c`. They are meaningful on `toroidalDomain c`, for `c ≠ 0`. -/
def toroidalCoord (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (-Real.log ‖toroidalParameter c x‖, arg (toroidalParameter c x), arg ((x 0 + x 1 * I) / c))

theorem toroidalCoord_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalCoord c x = (-Real.log ‖toroidalParameter c x‖, arg (toroidalParameter c x),
      arg ((x 0 + x 1 * I) / c)) := (rfl)

@[simp]
theorem toroidalCoord_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (toroidalCoord c x).1 = -Real.log ‖toroidalParameter c x‖ := (rfl)

@[simp]
theorem toroidalCoord_snd_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (toroidalCoord c x).2.1 = arg (toroidalParameter c x) := (rfl)

@[simp]
theorem toroidalCoord_snd_snd (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (toroidalCoord c x).2.2 = arg ((x 0 + x 1 * I) / c) := (rfl)

variable {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℝ × ℝ}

/-! ### The parameter of a point given by toroidal coordinates -/

/-- The horizontal position of `toroidalMap c (η, θ, φ)` is
`c sinh η / (cosh η − cos θ) · e^{iφ}`. -/
theorem toroidalMap_horizontal (hc : c ≠ 0) (p : ℝ × ℝ × ℝ) :
    (toroidalMap c p 0 + toroidalMap c p 1 * I) / c =
      ((Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) : ℝ) : ℂ) * exp (p.2.2 * I) := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  rw [div_eq_iff hc', exp_mul_I, toroidalMap_apply_zero, toroidalMap_apply_one]
  push_cast
  ring

/-- For `η ≥ 0`, the normalized meridian position of `toroidalMap c (η, θ, φ)` is
`(1 + q) / (1 − q)` with `q = e^{−η + iθ}`. -/
theorem toroidalMeridian_toroidalMap (hc : c ≠ 0) (hp : 0 ≤ p.1) :
    toroidalMeridian c (toroidalMap c p) =
      (1 + exp (-p.1 + p.2.1 * I)) / (1 - exp (-p.1 + p.2.1 * I)) := by
  have hD : 0 ≤ Real.cosh p.1 - Real.cos p.2.1 :=
    sub_nonneg.2 ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  have hz : toroidalMap c p 2 / c = Real.sin p.2.1 / (Real.cosh p.1 - Real.cos p.2.1) := by
    rw [toroidalMap_apply_two, mul_div_assoc, mul_div_cancel_left₀ _ hc]
  rw [← sinh_add_sin_mul_I_div_cosh_sub_cos, toroidalMeridian_def,
    toroidalMap_horizontal hc, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.2 hp) hD), hz]
  push_cast
  ring

private theorem toroidalMeridian_add_one_ne_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    toroidalMeridian c x + 1 ≠ 0 := fun h ↦ by
  have := congrArg re h
  rw [add_re, toroidalMeridian_re, one_re, zero_re] at this
  exact (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos).ne' this

/-- **The parameter in toroidal coordinates**: for `η > 0`, the parameter of
`toroidalMap c (η, θ, φ)` is `e^{−η + iθ}`. -/
theorem toroidalParameter_toroidalMap (hc : c ≠ 0) (hp : 0 < p.1) :
    toroidalParameter c (toroidalMap c p) = exp (-p.1 + p.2.1 * I) := by
  have hq : 1 - exp (-p.1 + p.2.1 * I) ≠ 0 := one_sub_exp_ne_zero hp.ne' _
  exact ((one_add_div_one_sub_eq_iff (sub_ne_zero.mp hq).symm
    (toroidalMeridian_add_one_ne_zero c _)).mp (toroidalMeridian_toroidalMap hc hp.le).symm).symm

/-! ### The parameter on the domain -/

/-- On `toroidalDomain c` the point does not lie on the `z`-axis. -/
theorem horizontal_ne_zero_of_mem_toroidalDomain (hc : c ≠ 0) (hx : x ∈ toroidalDomain c) :
    (x 0 + x 1 * I) / (c : ℂ) ≠ 0 := by
  refine div_ne_zero (fun h ↦ ?_) (ofReal_ne_zero.2 hc)
  have h0 : x 0 = 0 := by simpa using congrArg re h
  have h1 : x 1 = 0 := by simpa using congrArg im h
  exact hx.1.elim (· h0) (· h1)

/-- On `toroidalDomain c` the normalized meridian position lies in the right half plane. -/
theorem toroidalMeridian_re_pos (hc : c ≠ 0) (hx : x ∈ toroidalDomain c) :
    0 < (toroidalMeridian c x).re := by
  rw [toroidalMeridian_re]
  exact norm_pos_iff.2 (horizontal_ne_zero_of_mem_toroidalDomain hc hx)

/-- On `toroidalDomain c` the parameter `e^{−η + iθ}` does not vanish. -/
theorem toroidalParameter_ne_zero (hx : x ∈ toroidalDomain c) :
    toroidalParameter c x ≠ 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [toroidalParameter_def, toroidalMeridian_def]
  refine div_ne_zero (sub_ne_zero.2 fun h ↦ ?_) (toroidalMeridian_add_one_ne_zero c x)
  have hre : ‖(x 0 + x 1 * I) / (c : ℂ)‖ = 1 := by simpa using congrArg re h
  have him : x 2 = 0 := by simpa [hc] using congrArg im h
  refine hx.2.elim (· him) fun h2 ↦ h2 ?_
  rw [norm_div, div_eq_one_iff_eq (by simpa using hc), norm_real, Real.norm_eq_abs,
    norm_add_mul_I] at hre
  rw [← sq_abs c, ← hre, Real.sq_sqrt (by positivity)]

/-- On `toroidalDomain c` the parameter `e^{−η + iθ}` lies in the open unit disk. -/
theorem norm_toroidalParameter_lt_one (hc : c ≠ 0) (hx : x ∈ toroidalDomain c) :
    ‖toroidalParameter c x‖ < 1 := by
  have hre := toroidalMeridian_re_pos hc hx
  rw [toroidalParameter_def, norm_div,
    div_lt_one (norm_pos_iff.2 (toroidalMeridian_add_one_ne_zero c x)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, add_re, sub_im, add_im, one_re, one_im]
  linarith

/-- The normalized horizontal position `(x + iy) / c` is a smooth function of the point. -/
theorem contDiffAt_horizontal {n : WithTop ℕ∞} (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 0 + y 1 * I) / (c : ℂ)) x := by
  have h (i : Fin 3) : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y i : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (by fun_prop)
  exact ((h 0).add ((h 1).mul contDiffAt_const)).div_const _

/-- The parameter `e^{−η + iθ}` is smooth on `toroidalDomain c`. -/
theorem contDiffAt_toroidalParameter {n : WithTop ℕ∞} (hx : x ∈ toroidalDomain c) :
    ContDiffAt ℝ n (toroidalParameter c) x := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine (contDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq (.of_eq (funext fun y ↦ ?_))
    simp [toroidalParameter_def, toroidalMeridian_def]
  have hw := contDiffAt_horizontal (n := n) c x
  have hz₀ : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 / c) x :=
    ContDiffAt.div_const (by fun_prop) c
  have hz : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((y 2 / c : ℝ) : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x hz₀
  have hζ : ContDiffAt ℝ n (toroidalMeridian c) x :=
    (ofRealCLM.contDiff.contDiffAt.comp x
      (hw.norm ℝ (horizontal_ne_zero_of_mem_toroidalDomain hc hx))).add (hz.mul contDiffAt_const)
  have hinv := (hζ.add contDiffAt_const).inv (toroidalMeridian_add_one_ne_zero c x)
  exact (hζ.sub contDiffAt_const).mul hinv

/-! ### The coordinates and their inverse -/

/-- For `c ≠ 0` and `η ≠ 0` the point `(η, θ, φ)` is off the `z`-axis and off the focal circle. -/
theorem toroidalMap_mem_toroidalDomain (hc : c ≠ 0) (hp : p.1 ≠ 0) :
    toroidalMap c p ∈ toroidalDomain c := by
  wlog hp' : 0 < p.1 generalizing p
  · have hneg : toroidalMap c p = toroidalMap c (-p.1, p.2.1, p.2.2 + π) := by
      rw [← toroidalMap_neg, neg_neg]
    exact hneg ▸ this (neg_ne_zero.2 hp) (neg_pos.2 (hp.lt_or_gt.resolve_right hp'))
  have hr : Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) ≠ 0 :=
    (div_pos (Real.sinh_pos_iff.2 hp') (cosh_sub_cos_pos hp _)).ne'
  have hw : (toroidalMap c p 0 + toroidalMap c p 1 * I) / (c : ℂ) ≠ 0 := by
    rw [toroidalMap_horizontal hc]
    exact mul_ne_zero (ofReal_ne_zero.2 hr) (exp_ne_zero _)
  refine ⟨?_, ?_⟩
  · by_contra! h
    simp [h.1, h.2] at hw
  · by_contra! h
    -- On the focal circle the parameter would vanish.
    have hζ : toroidalMeridian c (toroidalMap c p) = 1 := by
      rw [toroidalMeridian_def, h.1, norm_div, norm_add_mul_I, h.2, Real.sqrt_sq_eq_abs,
        norm_real, Real.norm_eq_abs, div_self (abs_ne_zero.2 hc)]
      simp
    have hq := toroidalParameter_toroidalMap hc hp'
    rw [toroidalParameter_def, hζ, sub_self, zero_div] at hq
    exact exp_ne_zero _ hq.symm

/-- `toroidalCoord c` is a left inverse of toroidal coordinates with `η > 0` and angles in
`(−π, π]`. -/
theorem toroidalCoord_toroidalMap (hc : c ≠ 0) (hp : 0 < p.1) (hθ : p.2.1 ∈ Ioc (-π) π)
    (hφ : p.2.2 ∈ Ioc (-π) π) : toroidalCoord c (toroidalMap c p) = p := by
  have hr : 0 < Real.sinh p.1 / (Real.cosh p.1 - Real.cos p.2.1) :=
    div_pos (Real.sinh_pos_iff.2 hp) (cosh_sub_cos_pos hp.ne' _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [toroidalParameter_toroidalMap hc hp, norm_exp]
  · rw [toroidalCoord_snd_fst, toroidalParameter_toroidalMap hc hp, exp_add, exp_mul_I,
      ← ofReal_neg, ← ofReal_exp, arg_mul_cos_add_sin_mul_I (Real.exp_pos _) hθ]
  · rw [toroidalCoord_snd_snd, toroidalMap_horizontal hc, exp_mul_I,
      arg_mul_cos_add_sin_mul_I hr hφ]

/-- On `toroidalDomain c`, `c ≠ 0`, the coordinate `η` is positive. -/
theorem toroidalCoord_fst_pos (hc : c ≠ 0) (hx : x ∈ toroidalDomain c) :
    0 < (toroidalCoord c x).1 := by
  rw [toroidalCoord_fst, Left.neg_pos_iff]
  exact Real.log_neg (norm_pos_iff.2 (toroidalParameter_ne_zero hx))
    (norm_toroidalParameter_lt_one hc hx)

/-- On `toroidalDomain c`, the parameter is `e^{−η + iθ}` in the coordinates `toroidalCoord c`. -/
theorem exp_toroidalCoord (hx : x ∈ toroidalDomain c) :
    exp (-(toroidalCoord c x).1 + (toroidalCoord c x).2.1 * I) = toroidalParameter c x := by
  rw [toroidalCoord_fst, toroidalCoord_snd_fst, ofReal_neg, neg_neg, exp_add, ← ofReal_exp,
    Real.exp_log (norm_pos_iff.2 (toroidalParameter_ne_zero hx)), norm_mul_exp_arg_mul_I]

/-- `toroidalCoord c` is a right inverse of toroidal coordinates on `toroidalDomain c`. -/
theorem toroidalMap_toroidalCoord (hc : c ≠ 0) (hx : x ∈ toroidalDomain c) :
    toroidalMap c (toroidalCoord c x) = x := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  have hp := toroidalCoord_fst_pos hc hx
  have hD := cosh_sub_cos_pos hp.ne' (toroidalCoord c x).2.1
  -- The point and its image have the same meridian position and the same angle `φ`.
  have hζ : toroidalMeridian c (toroidalMap c (toroidalCoord c x)) = toroidalMeridian c x := by
    rw [toroidalMeridian_toroidalMap hc hp.le]
    exact (one_add_div_one_sub_eq_iff (sub_ne_zero.mp (one_sub_exp_ne_zero hp.ne' _)).symm
      (toroidalMeridian_add_one_ne_zero c x)).mpr (exp_toroidalCoord hx)
  have hre := congrArg re hζ
  have him := congrArg im hζ
  rw [toroidalMeridian_im, toroidalMeridian_im, div_left_inj₀ hc] at him
  rw [toroidalMeridian_re, toroidalMeridian_re, toroidalMap_horizontal hc, norm_mul,
    norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (div_pos (Real.sinh_pos_iff.2 hp) hD).le] at hre
  have hw := toroidalMap_horizontal hc (toroidalCoord c x)
  rw [hre, toroidalCoord_snd_snd, norm_mul_exp_arg_mul_I, div_left_inj₀ hc'] at hw
  have h0 := congrArg re hw
  have h1 := congrArg im hw
  simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1, him]

/-- **Toroidal coordinates** (DLMF 14.19.1): for `c ≠ 0`, `toroidalMap c` maps
`(0, ∞) × (−π, π] × (−π, π]` bijectively onto space without the `z`-axis and the focal circle
`z = 0`, `x² + y² = c²`. -/
theorem toroidalMap_bijOn (hc : c ≠ 0) :
    BijOn (toroidalMap c) (Ioi 0 ×ˢ Ioc (-π) π ×ˢ Ioc (-π) π) (toroidalDomain c) :=
  InvOn.bijOn (f' := toroidalCoord c)
    ⟨fun _ hp ↦ toroidalCoord_toroidalMap hc hp.1 hp.2.1 hp.2.2,
      fun _ hx ↦ toroidalMap_toroidalCoord hc hx⟩
    (fun _ hp ↦ toroidalMap_mem_toroidalDomain hc (ne_of_gt hp.1))
    fun _ hx ↦ ⟨toroidalCoord_fst_pos hc hx, arg_mem_Ioc _, arg_mem_Ioc _⟩

/-- For `c ≠ 0`, the points with toroidal coordinates `(η, θ, φ)`, `η > 0`, are those of
`toroidalDomain c`. -/
theorem toroidalMap_image (hc : c ≠ 0) : toroidalMap c '' {p | 0 < p.1} = toroidalDomain c :=
  Subset.antisymm (image_subset_iff.2 fun _ hp ↦ toroidalMap_mem_toroidalDomain hc (ne_of_gt hp))
    fun x hx ↦ ⟨toroidalCoord c x, toroidalCoord_fst_pos hc hx, toroidalMap_toroidalCoord hc hx⟩

end TauCeti
