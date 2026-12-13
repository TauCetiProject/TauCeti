/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.LaurentExpansion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.PowerSeries.Cubic.Basic

/-!
# The formal group of a Weierstrass curve carried to the point `(0, 0)`

Let `W` be a Weierstrass curve over a commutative ring `R` with `a₃ = a₆ = 0`, so that `T = (0, 0)`
lies on `W` and is its own negative. Near the point at infinity `O` the curve has the parameter
`z = -x / y`, and `w = -1 / y` is the power series `w(z) = z³ u(z)` of `WeierstrassCurve.formalW`.
Translation by `T` carries a neighbourhood of `O` to a neighbourhood of `T`, and the coordinates of
the translate `Q + T` of the point `Q` with parameter `z` are the power series

`x(Q + T) = a₄ / x(Q) = a₄ z² u(z)` and
`y(Q + T) = -a₄ (y(Q) + a₁ x(Q)) / x(Q)² = a₄ z (1 - a₁ z) u(z)`,

`WeierstrassCurve.formalTranslateX` and `WeierstrassCurve.formalTranslateY`. The second begins with
`a₄ z`. So when `a₄` is a unit, the coordinate `y` is a parameter of `W` at `T`, and the series
`y(Q + T)` is a formal coordinate (`WeierstrassCurve.formalTranslate`). Transporting the formal
group law `F(z₀, z₁)` of `W` (`WeierstrassCurve.formalGroup`) along it gives the formal group law
`formalTranslate • formalGroup` of `W` carried to `T` by the translation and written in the
parameter `y`. The series `formalTranslate` is an isomorphism of formal group laws from `F` to it,
strict exactly when `a₄ = 1`, and the construction commutes with base change.

For the curve `y² + a₁xy = x³ + x` the coordinate is
`y(Q + T) = z + z⁵ + 2a₁z⁶ + 3a₁²z⁷ + O(z⁸)`, and in the parameter `y` the coordinate `x` is the
cubic series `x(y)` of `TauCeti.existsUnique_cubic_series`: `x(Q + T) = x(y(Q + T))`.

## Main definitions

* `WeierstrassCurve.formalTranslateX`, `WeierstrassCurve.formalTranslateY`: the power series
  `a₄ z² u(z)` and `a₄ z (1 - a₁ z) u(z)`.
* `WeierstrassCurve.formalTranslate`: when `a₄` is a unit, `a₄ z (1 - a₁ z) u(z)` as a formal
  coordinate.

## Main results

* `WeierstrassCurve.equation_formalTranslate`: if `a₃ = a₆ = 0`, the two series satisfy the
  Weierstrass equation of `W`.
* `WeierstrassCurve.subst_formalTranslateY_of_cubic_series`: on `y² + a₁xy = x³ + x`, the cubic
  series `x(y)` evaluated at `y(Q + T)` is `x(Q + T)`.
* `WeierstrassCurve.xCoord_add_laurent_eq_formalTranslateX` and
  `WeierstrassCurve.yCoord_add_laurent_eq_formalTranslateY`: over a field `F` with `a₃ = 0`, the
  translate by `(0, 0)` of the point of `W` over `F⸨X⸩` given by the Laurent expansions of `x`
  and `y` at `O` has coordinates `a₄ z² u(z)` and `a₄ z (1 - a₁ z) u(z)`.
* `WeierstrassCurve.isStrict_smulIso_formalTranslate_iff`: the isomorphism `formalTranslate` from
  the formal group law of `W` to its transport is strict exactly when `a₄ = 1`.
* `WeierstrassCurve.map_formalTranslate_smul_formalGroup`: the transported formal group law
  commutes with base change.
* `WeierstrassCurve.trunc_formalTranslateY`: for `y² + a₁xy = x³ + x`, the coordinate is
  `z + z⁵ + 2a₁z⁶ + 3a₁²z⁷` modulo `z⁸`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.2.3 (the addition
  formulas) and IV.1 (the expansions of `x` and `y` at `O`, and the formal group law).
-/

public section

namespace WeierstrassCurve

open PowerSeries TauCeti

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-! ### The coordinates of the translate by `(0, 0)` -/

/-- The power series `a₄ z² u(z)`, where `w(z) = z³ u(z)` is the `w`-expansion of `W`. When
`a₃ = a₆ = 0`, it is the `x`-coordinate of the translate by `(0, 0)` of the point of `W` with
parameter `z` at the point at infinity
(`WeierstrassCurve.xCoord_add_laurent_eq_formalTranslateX`). -/
noncomputable def formalTranslateX : R⟦X⟧ :=
  C W.a₄ * X ^ 2 * W.formalU

/-- The power series `a₄ z (1 - a₁ z) u(z)`, where `w(z) = z³ u(z)` is the `w`-expansion of `W`.
When `a₃ = a₆ = 0`, it is the `y`-coordinate of the translate by `(0, 0)` of the point of `W` with
parameter `z` at the point at infinity
(`WeierstrassCurve.yCoord_add_laurent_eq_formalTranslateY`). -/
noncomputable def formalTranslateY : R⟦X⟧ :=
  C W.a₄ * X * (1 - C W.a₁ * X) * W.formalU

theorem formalTranslateX_def : W.formalTranslateX = C W.a₄ * X ^ 2 * W.formalU :=
  (rfl)

theorem formalTranslateY_def :
    W.formalTranslateY = C W.a₄ * X * (1 - C W.a₁ * X) * W.formalU :=
  (rfl)

/-- `z · x(Q + T) = a₄ w(z)`: the series `formalTranslateX` is `a₄ w(z) / z`. -/
theorem X_mul_formalTranslateX : X * W.formalTranslateX = C W.a₄ * W.formalW := by
  rw [formalTranslateX_def, formalW_eq_X_pow_mul_formalU]
  ring

/-- `z² · y(Q + T) = a₄ (1 - a₁ z) w(z)`: the series `formalTranslateY` is
`a₄ (1 - a₁ z) w(z) / z²`. -/
theorem X_sq_mul_formalTranslateY :
    X ^ 2 * W.formalTranslateY = C W.a₄ * (1 - C W.a₁ * X) * W.formalW := by
  rw [formalTranslateY_def, formalW_eq_X_pow_mul_formalU]
  ring

@[simp]
theorem constantCoeff_formalTranslateX : constantCoeff W.formalTranslateX = 0 := by
  simp [formalTranslateX_def]

@[simp]
theorem constantCoeff_formalTranslateY : constantCoeff W.formalTranslateY = 0 := by
  simp [formalTranslateY_def]

/-- The linear coefficient of `y(Q + T)` is `a₄`. -/
@[simp]
theorem coeff_one_formalTranslateY : coeff 1 W.formalTranslateY = W.a₄ := by
  rw [formalTranslateY_def, mul_assoc, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  simp

@[simp]
theorem map_formalTranslateX {S : Type*} [CommRing S] (φ : R →+* S) :
    (W.map φ).formalTranslateX = PowerSeries.map φ W.formalTranslateX := by
  simp [formalTranslateX_def]

@[simp]
theorem map_formalTranslateY {S : Type*} [CommRing S] (φ : R →+* S) :
    (W.map φ).formalTranslateY = PowerSeries.map φ W.formalTranslateY := by
  simp [formalTranslateY_def]

/-- **The translate by `(0, 0)` lies on the curve**: if `a₃ = a₆ = 0`, the series
`a₄ z² u(z)` and `a₄ z (1 - a₁ z) u(z)` satisfy the Weierstrass equation of `W`. -/
theorem equation_formalTranslate (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0) :
    (W.baseChange R⟦X⟧).toAffine.Equation W.formalTranslateX W.formalTranslateY := by
  have hw := W.formalW_wEquation
  rw [wEquationRHS_powerSeries, h₃, h₆, map_zero, formalW_eq_X_pow_mul_formalU] at hw
  rw [Affine.equation_iff]
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, h₃, h₆, map_zero,
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    formalTranslateX_def, formalTranslateY_def]
  -- after multiplication by `z³`, the difference of the two sides is `a₄² z² u(z)` times the
  -- `w`-equation `w(z) = z³ + a₁ z w + a₂ z² w + a₄ z w²`
  refine X_pow_mul_cancel (k := 3) ?_
  linear_combination (C W.a₄ ^ 2 * X ^ 2 * W.formalU) * hw

/-- **In the parameter `y` at `(0, 0)`, the coordinate `x` is the cubic series**: on
`y² + a₁xy = x³ + x` (that is, `a₂ = a₃ = a₆ = 0` and `a₄ = 1`), if `f` is a series with zero
constant coefficient and `X² + a₁ f X = f³ + f`, then substituting `y(Q + T)` into `f` gives
`x(Q + T)`. Such an `f` exists and is unique (`TauCeti.existsUnique_cubic_series`). -/
theorem subst_formalTranslateY_of_cubic_series (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 1)
    (h₆ : W.a₆ = 0) {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (he : X ^ 2 + C W.a₁ * f * X = f ^ 3 + f) :
    f.subst W.formalTranslateY = W.formalTranslateX := by
  have hs := HasSubst.of_constantCoeff_zero' W.constantCoeff_formalTranslateY
  have hxy := (Affine.equation_iff ..).1 (W.equation_formalTranslate h₃ h₆)
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, h₂, h₃, h₄, h₆, map_zero,
    map_one, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at hxy
  refine TauCeti.eq_of_cubic_series (a := W.a₁) ?_ W.constantCoeff_formalTranslateX
    W.constantCoeff_formalTranslateY ?_ (by linear_combination hxy)
  · exact constantCoeff_subst_eq_zero W.constantCoeff_formalTranslateY _ hf
  · simpa only [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C, ← C_apply] using
      congrArg (fun g : R⟦X⟧ ↦ g.subst W.formalTranslateY) he

/-! ### The translate of the formal point over the Laurent series -/

section Laurent

open LaurentSeries HahnSeries

variable {F : Type*} [Field F] [DecidableEq F⸨X⸩] {W : WeierstrassCurve F}

-- Both coordinates at once: the `x`-coordinate is `a₄ / x(Q)` and the `y`-coordinate is
-- `-(y(Q) + a₁ x(Q)) x(Q + T) / x(Q)`, by the translation formulas for a point of order two.
private theorem coords_add_laurent (h₃ : W.a₃ = 0)
    (h : (W.baseChange F⸨X⸩).toAffine.Nonsingular
      (W.laurentExpansion (AdjoinRoot.of W.toAffine.polynomial Polynomial.X))
      (W.laurentExpansion (AdjoinRoot.root W.toAffine.polynomial)))
    (hT : (W.baseChange F⸨X⸩).toAffine.Nonsingular 0 0) :
    (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).xCoord = W.formalTranslateX ∧
      (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).yCoord = W.formalTranslateY := by
  set v : F⸨X⸩ := ofPowerSeries ℤ F ((formalU W).invOfUnit 1)
  set u : F⸨X⸩ := ofPowerSeries ℤ F (formalU W)
  set z : F⸨X⸩ := single 1 1
  set zi : F⸨X⸩ := single (-1) 1
  have huv : u * v = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit _ _ (by simp), map_one]
  have hz : z * zi = 1 := by simp [z, zi, single_mul_single]
  have hx : W.laurentExpansion (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) =
      zi ^ 2 * v := by
    rw [laurentExpansion_of_X]
    congr 1
    rw [single_pow]
    norm_num
  have hy : W.laurentExpansion (AdjoinRoot.root W.toAffine.polynomial) = -(zi ^ 3 * v) := by
    rw [laurentExpansion_root, ← neg_mul]
    congr 1
    rw [single_pow, ← single_neg]
    norm_num
  have hX : (W.formalTranslateX : F⸨X⸩) = HahnSeries.C W.a₄ * z ^ 2 * u := by
    simp [formalTranslateX_def, z, u]
  have hY : (W.formalTranslateY : F⸨X⸩) =
      HahnSeries.C W.a₄ * z * (1 - HahnSeries.C W.a₁ * z) * u := by
    simp [formalTranslateY_def, z, u]
  have hne : W.laurentExpansion (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) ≠ 0 := by
    rw [hx]
    intro h0
    have : z ^ 2 * u * (zi ^ 2 * v) = 1 := by
      linear_combination (z * zi + 1) * u * v * hz + huv
    simp [h0] at this
  have hψ : (W.baseChange F⸨X⸩).toAffine.polynomialY.evalEval 0 0 = 0 := by
    simp [Affine.evalEval_polynomialY, h₃]
  have hxc := Affine.Point.xCoord_add_sub_mul_sub hT hψ h hne
  have hyc := Affine.Point.yCoord_add_sub_mul_sub hT hψ h
  simp only [sub_zero, Affine.evalEval_polynomialX] at hxc hyc
  generalize (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).xCoord = a at hxc hyc ⊢
  generalize (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).yCoord = b at hxc hyc ⊢
  rw [hx] at hne hxc hyc
  rw [hy] at hyc
  simp only [baseChange, map_a₁, map_a₂, map_a₄, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ofPowerSeries_C,
    mul_zero, zero_pow two_ne_zero, zero_add, zero_sub, neg_neg] at hxc hyc
  have ha : a = HahnSeries.C W.a₄ * z ^ 2 * u := mul_right_cancel₀ hne <| by
    linear_combination hxc - HahnSeries.C W.a₄ * (z * zi + 1) * u * v * hz -
      HahnSeries.C W.a₄ * huv
  refine ⟨ha.trans hX.symm, hY ▸ mul_right_cancel₀ hne ?_⟩
  rw [ha] at hyc
  linear_combination hyc + HahnSeries.C W.a₄ * zi ^ 2 * z * u * v * hz

/-- **`a₄ z² u(z)` is the `x`-coordinate of the translate by `(0, 0)`**: over a field `F`, if
`a₃ = 0` and `(0, 0)` is a nonsingular point of `W`, then the sum of `(0, 0)` and the point of `W`
over `F⸨X⸩` whose coordinates are the Laurent expansions `z⁻² u(z)⁻¹` and `-z⁻³ u(z)⁻¹` of `x` and
`y` at the point at infinity has `x`-coordinate `formalTranslateX`. -/
theorem xCoord_add_laurent_eq_formalTranslateX (h₃ : W.a₃ = 0)
    (h : (W.baseChange F⸨X⸩).toAffine.Nonsingular
      (W.laurentExpansion (AdjoinRoot.of W.toAffine.polynomial Polynomial.X))
      (W.laurentExpansion (AdjoinRoot.root W.toAffine.polynomial)))
    (hT : (W.baseChange F⸨X⸩).toAffine.Nonsingular 0 0) :
    (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).xCoord = W.formalTranslateX :=
  (coords_add_laurent h₃ h hT).1

/-- **`a₄ z (1 - a₁ z) u(z)` is the `y`-coordinate of the translate by `(0, 0)`**: over a field
`F`, if `a₃ = 0` and `(0, 0)` is a nonsingular point of `W`, then the sum of `(0, 0)` and the point
of `W` over `F⸨X⸩` whose coordinates are the Laurent expansions `z⁻² u(z)⁻¹` and `-z⁻³ u(z)⁻¹` of
`x` and `y` at the point at infinity has `y`-coordinate `formalTranslateY`. -/
theorem yCoord_add_laurent_eq_formalTranslateY (h₃ : W.a₃ = 0)
    (h : (W.baseChange F⸨X⸩).toAffine.Nonsingular
      (W.laurentExpansion (AdjoinRoot.of W.toAffine.polynomial Polynomial.X))
      (W.laurentExpansion (AdjoinRoot.root W.toAffine.polynomial)))
    (hT : (W.baseChange F⸨X⸩).toAffine.Nonsingular 0 0) :
    (Affine.Point.some _ _ h + Affine.Point.some _ _ hT).yCoord = W.formalTranslateY :=
  (coords_add_laurent h₃ h hT).2

end Laurent

/-! ### The formal group law in the parameter `y` at `(0, 0)` -/

/-- When `a₄` is a unit, the series `a₄ z (1 - a₁ z) u(z)` of `y(Q + T)` as a formal coordinate.
Transporting the formal group law of `W` along it, `W.formalTranslate h • W.formalGroup` is the
formal group law of `W` carried to `(0, 0)` by the translation and written in the parameter `y`. -/
noncomputable def formalTranslate (h : IsUnit W.a₄) : FormalCoordinate R where
  toPowerSeries := W.formalTranslateY
  constantCoeff_toPowerSeries := W.constantCoeff_formalTranslateY
  isUnit_coeff_one := by rwa [coeff_one_formalTranslateY]

@[simp]
theorem toPowerSeries_formalTranslate (h : IsUnit W.a₄) :
    (W.formalTranslate h).toPowerSeries = W.formalTranslateY :=
  (rfl)

@[simp]
theorem linearCoeff_formalTranslate (h : IsUnit W.a₄) :
    FormalCoordinate.linearCoeff (W.formalTranslate h) = h.unit :=
  Units.ext <| by simp

/-- The formal coordinate `formalTranslate` commutes with base change. -/
theorem map_formalTranslate {S : Type*} [CommRing S] (φ : R →+* S) (h : IsUnit W.a₄) :
    FormalCoordinate.map φ (W.formalTranslate h) =
      (W.map φ).formalTranslate (W.map_a₄ φ ▸ h.map φ) :=
  FormalCoordinate.ext <| by
    rw [FormalCoordinate.toPowerSeries_map, toPowerSeries_formalTranslate,
      toPowerSeries_formalTranslate, map_formalTranslateY]

/-- **The formal group law at `(0, 0)` commutes with base change**: the base change along `φ` of
the formal group law of `W` transported along `formalTranslate` is the transported formal group
law of `W.map φ`. -/
theorem map_formalTranslate_smul_formalGroup {S : Type*} [CommRing S] (φ : R →+* S)
    (h : IsUnit W.a₄) :
    (W.formalTranslate h • W.formalGroup).map φ =
      (W.map φ).formalTranslate (W.map_a₄ φ ▸ h.map φ) • (W.map φ).formalGroup := by
  rw [FormalGroup.map_smul, map_formalTranslate, map_formalGroup]

/-- The isomorphism `formalTranslate` from the formal group law of `W` to its transport is strict
exactly when `a₄ = 1`. -/
theorem isStrict_smulIso_formalTranslate_iff (h : IsUnit W.a₄) :
    (FormalGroup.smulIso (W.formalTranslate h) W.formalGroup).IsStrict ↔ W.a₄ = 1 := by
  rw [FormalGroup.isStrict_smulIso_iff, linearCoeff_formalTranslate, ← Units.val_eq_one,
    IsUnit.unit_spec]

/-! ### The curve `y² + a₁xy = x³ + x` -/

variable {W}

-- The coefficients `w₄, …, w₉` of the `w`-expansion of `y² + a₁xy = x³ + x`, from the recurrence
-- `wₙ = a₁ wₙ₋₁ + ∑ wᵢ wₙ₋₁₋ᵢ` that `formalWCoeff_recurrence` takes on this curve.
private theorem formalWCoeff_four_to_nine (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 1)
    (h₆ : W.a₆ = 0) :
    formalWCoeff W 4 = W.a₁ ∧ formalWCoeff W 5 = W.a₁ ^ 2 ∧ formalWCoeff W 6 = W.a₁ ^ 3 ∧
      formalWCoeff W 7 = W.a₁ ^ 4 + 1 ∧ formalWCoeff W 8 = W.a₁ ^ 5 + 3 * W.a₁ ∧
        formalWCoeff W 9 = W.a₁ ^ 6 + 6 * W.a₁ ^ 2 := by
  have hw (n : ℕ) (hn : 3 < n) : formalWCoeff W n = W.a₁ * formalWCoeff W (n - 1) +
      ∑ i ∈ Finset.range n, formalWCoeff W i * formalWCoeff W (n - 1 - i) := by
    rw [formalWCoeff_recurrence W hn, h₂, h₃, h₄, h₆]
    rw [PowerSeries.selfConvTwo_def _ (n - 1), Nat.sub_add_cancel (by omega : 1 ≤ n)]
    ring
  have w0 := formalWCoeff_zero W
  have w1 := formalWCoeff_one W
  have w2 := formalWCoeff_two W
  have w3 := formalWCoeff_three W
  have w4 : formalWCoeff W 4 = W.a₁ := by
    rw [hw 4 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3]
    ring
  have w5 : formalWCoeff W 5 = W.a₁ ^ 2 := by
    rw [hw 5 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3, w4]
    ring
  have w6 : formalWCoeff W 6 = W.a₁ ^ 3 := by
    rw [hw 6 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3, w4,
      w5]
    ring
  have w7 : formalWCoeff W 7 = W.a₁ ^ 4 + 1 := by
    rw [hw 7 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3, w4,
      w5, w6]
    ring
  have w8 : formalWCoeff W 8 = W.a₁ ^ 5 + 3 * W.a₁ := by
    rw [hw 8 (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3, w4,
      w5, w6, w7]
    ring
  refine ⟨w4, w5, w6, w7, w8, ?_⟩
  rw [hw 9 (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, w0, w1, w2, w3, w4,
    w5, w6, w7, w8]
  ring

/-- **The coordinate `y` at `(0, 0)` on `y² + a₁xy = x³ + x`**: if `a₂ = a₃ = a₆ = 0` and
`a₄ = 1`, then `y(Q + T) = z + z⁵ + 2a₁z⁶ + 3a₁²z⁷ + O(z⁸)`. In particular `y(Q + T)` and the
parameter `z` agree up to degree four. -/
theorem trunc_formalTranslateY (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 1)
    (h₆ : W.a₆ = 0) :
    trunc 8 W.formalTranslateY = Polynomial.X + Polynomial.X ^ 5 +
      Polynomial.C (2 * W.a₁) * Polynomial.X ^ 6 +
        Polynomial.C (3 * W.a₁ ^ 2) * Polynomial.X ^ 7 := by
  obtain ⟨w4, w5, w6, w7, w8, w9⟩ := formalWCoeff_four_to_nine h₂ h₃ h₄ h₆
  -- `X ^ 1` rather than `X`, so that `coeff_X_pow_mul'` applies at numeral indices
  have hY : W.formalTranslateY = X ^ 1 * W.formalU - C W.a₁ * (X ^ 2 * W.formalU) := by
    rw [formalTranslateY_def, h₄, map_one]
    ring
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  ext n
  rw [coeff_trunc]
  split_ifs with hn
  · interval_cases n <;>
      simp only [hY, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_formalU, formalUCoeff_apply,
        Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        Polynomial.coeff_monomial, Finsupp.single_apply, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, formalWCoeff_three W, w4, w5, w6, w7, w8,
        w9] <;>
      ring
  · have h1 : 1 ≠ n := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : 6 ≠ n := by omega
    have h7 : 7 ≠ n := by omega
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_monomial, h1, h5, h6, h7]

end WeierstrassCurve
