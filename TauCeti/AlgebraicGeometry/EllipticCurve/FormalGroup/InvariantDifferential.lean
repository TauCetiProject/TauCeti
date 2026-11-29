/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.RingTheory.Derivation.Localization

/-!
# The invariant differential, logarithm, and exponential of a Weierstrass formal group

In the coordinates `z = -x / y`, `w = -1 / y` at the point at infinity, the invariant differential
`ω = dx / (2y + a₁x + a₃)` of a Weierstrass curve becomes

`ω = dz / (1 - a₁z - a₂z² - 2a₃w - 2a₄zw - 3a₆w²)`,

where `w = w(z)` is the `w`-expansion. The denominator is `formalInvariantDifferentialDenom`; it
is minus the partial derivative in `w` of the `w`-equation, and it has constant coefficient `1`.

The main result is that this expansion of `ω` is the normalised invariant differential of the
formal group law `Ê` of the curve
(`invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom`):

`P(z) · (1 - a₁z - a₂z² - 2a₃w - 2a₄zw - 3a₆w²) = 1`,

where `P(T) dT` is the invariant differential of `Ê`, so `P(T) = F_X(0, T)⁻¹`. Equivalently, the
partial derivative of the group law in its first variable at `X = 0` is the denominator
(`subst_pderiv_formalGroup`). The expansion begins `ω = (1 + a₁z + (a₁² + a₂)z² + ⋯) dz`.

Over a `ℚ`-algebra the formal logarithm of `Ê` is therefore the integral of the expansion of `ω`
(`derivative_log_formalGroup_mul_formalInvariantDifferentialDenom`), and it begins
`log(z) = z + (a₁ / 2) z² + ((a₁² + a₂) / 3) z³ + ⋯`. Over a `ℚ`-algebra this logarithm is the
strict isomorphism `FormalGroup.logIso` from `Ê` to the additive formal group law.
The derivative of its inverse, the formal exponential, is the same denominator evaluated at
the exponential (`derivative_exp_formalGroup`).

## Main definitions

* `WeierstrassCurve.formalInvariantDifferentialDenom`: the series
  `1 - a₁z - a₂z² - 2a₃w(z) - 2a₄zw(z) - 3a₆w(z)²`.

## Main results

* `WeierstrassCurve.derivative_formalW_mul_formalInvariantDifferentialDenom`: the differentiated
  `w`-equation identifies the tangent slope through the same denominator.
* `WeierstrassCurve.inv_evalEval_polynomialY_smul_derivation_div`: for any derivation `D` on a
  field and any solution `(q, w)` of the `w`-equation, `(2y + a₁x + a₃)⁻¹ • D x` at the point
  `(x, y) = (q / w, -1 / w)` is `D q` scaled by the inverse of the denominator at `(q, w)`. Division
  is the totalized division of a field, so this is an identity for every `(q, w)`, including
  `w = 0`; for `w ≠ 0` it is the change of coordinates from `(x, y)` to `(z, w)` in `ω`.
* `WeierstrassCurve.inv_smul_derivation_div_subst_formalW_of_neg_two_add_ne_zero` and
  `WeierstrassCurve.inv_mul_derivation_div_subst_formalW`: the same identity with a series parameter
  `q` (totalized division, so also for `q = 0`) under `-2 + a₁q + a₃w(q) ≠ 0`, and in particular
  over a ring with `2 ≠ 0` in a fraction field of the series ring.
* `WeierstrassCurve.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom`: the
  invariant differential of `Ê` times the denominator is `1`.
* `WeierstrassCurve.subst_pderiv_formalGroup`: `F_X(0, T)` is the denominator.
* `WeierstrassCurve.coeff_one_invariantDifferential_formalGroup` and
  `WeierstrassCurve.coeff_two_invariantDifferential_formalGroup`: the invariant differential
  begins `1 + a₁T + (a₁² + a₂)T²`.
* `WeierstrassCurve.derivative_log_formalGroup_mul_formalInvariantDifferentialDenom`: over a
  `ℚ`-algebra, the derivative of the formal logarithm of `Ê` times the denominator is `1`.
* `WeierstrassCurve.coeff_two_log_formalGroup` and `WeierstrassCurve.coeff_three_log_formalGroup`:
  the logarithm begins `T + (a₁ / 2)T² + ((a₁² + a₂) / 3)T³`.
* `WeierstrassCurve.derivative_exp_formalGroup`: over a `ℚ`-algebra, the derivative of the
  formal exponential of `Ê` is the Weierstrass denominator composed with that exponential.

## Implementation notes

The invariance of `ω` is the additivity of `dx / (2y + a₁x + a₃)` along the addition law, for an
arbitrary derivation (`WeierstrassCurve.Affine.Point.inv_smul_derivation_xCoord_add`). It is
applied to the partial derivative in the first variable, extended to the fraction field of the
two-variable series ring, at the points with parameters `X 0`, `X 1` and `F(X 0, X 1)` of the
universal curve over that field. Their sum relation is the one the associativity proof of the
group law uses. This gives `F_X(X, Y) · G(X) = G(F(X, Y))` for the denominator `G`, and setting
`X = 0` gives `F_X(0, Y) = G(Y)`. The universal curve is used because the argument needs a field
of fractions; the identity is carried to every curve over every commutative ring by
specialisation.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1, IV.4 and IV.5.
-/

public section

open MvPowerSeries

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-! ### The denominator of the invariant differential -/

/-- The series `1 - a₁z - a₂z² - 2a₃w(z) - 2a₄zw(z) - 3a₆w(z)²`, the denominator of the invariant
differential `ω = dz / (1 - a₁z - ⋯)` in the coordinate `z = -x / y` at the point at infinity. It
is minus the partial derivative in `w` of the `w`-equation, evaluated at `w = w(z)`. -/
noncomputable def formalInvariantDifferentialDenom : PowerSeries R :=
  1 - W.a₁ • PowerSeries.X - W.a₂ • PowerSeries.X ^ 2 - (2 * W.a₃) • formalW W -
    (2 * W.a₄) • (PowerSeries.X * formalW W) - (3 * W.a₆) • formalW W ^ 2

/-- The defining formula for `formalInvariantDifferentialDenom`. -/
theorem formalInvariantDifferentialDenom_def :
    W.formalInvariantDifferentialDenom =
      1 - W.a₁ • PowerSeries.X - W.a₂ • PowerSeries.X ^ 2 - (2 * W.a₃) • formalW W -
        (2 * W.a₄) • (PowerSeries.X * formalW W) - (3 * W.a₆) • formalW W ^ 2 :=
  (rfl)

/-- The derivative of the `w`-expansion satisfies the differentiated Weierstrass equation,
with the invariant-differential denominator as its coefficient. -/
theorem derivative_formalW_mul_formalInvariantDifferentialDenom :
    PowerSeries.derivative W.formalW * W.formalInvariantDifferentialDenom =
    3 * PowerSeries.X ^ 2 + W.a₁ • W.formalW +
      (2 * W.a₂) • (PowerSeries.X * W.formalW) + W.a₄ • W.formalW ^ 2 := by
  have h := congrArg PowerSeries.derivative W.formalW_wEquation
  rw [wEquationRHS_powerSeries] at h
  simp only [map_add, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, Derivation.leibniz_pow, smul_eq_mul, mul_one] at h
  rw [formalInvariantDifferentialDenom_def]
  simp only [PowerSeries.smul_eq_C_mul, map_mul, map_ofNat]
  linear_combination h

/-- The denominator read at a substitutable series `a`: the same expression in `a` and `w(a)`. -/
theorem subst_formalInvariantDifferentialDenom {τ S : Type*} [CommRing S] [Algebra R S]
    {a : MvPowerSeries τ S} (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a W.formalInvariantDifferentialDenom =
      1 - W.a₁ • a - W.a₂ • a ^ 2 - (2 * W.a₃) • PowerSeries.subst a (formalW W) -
        (2 * W.a₄) • (a * PowerSeries.subst a (formalW W)) -
        (3 * W.a₆) • PowerSeries.subst a (formalW W) ^ 2 := by
  have h := PowerSeries.subst_X ha (R := R)
  rw [formalInvariantDifferentialDenom, ← PowerSeries.coe_substAlgHom ha] at *
  simp only [map_sub, map_one, map_smul, map_mul, map_pow, h]

/-- The denominator commutes with base change. -/
@[simp]
theorem map_formalInvariantDifferentialDenom {S : Type*} [CommRing S] (φ : R →+* S) :
    (W.map φ).formalInvariantDifferentialDenom =
      PowerSeries.map φ W.formalInvariantDifferentialDenom := by
  simp [formalInvariantDifferentialDenom, map_formalW, PowerSeries.smul_eq_C_mul, map_ofNat]

/-- The denominator below degree three: `w(z)` starts in degree three, so only
`1 - a₁z - a₂z²` contributes there. -/
private theorem coeff_formalInvariantDifferentialDenom_of_lt {n : ℕ} (hn : n < 3) :
    PowerSeries.coeff n W.formalInvariantDifferentialDenom =
      PowerSeries.coeff n
        (1 - W.a₁ • PowerSeries.X - W.a₂ • PowerSeries.X ^ 2 : PowerSeries R) := by
  have hw : formalW W = PowerSeries.X ^ 3 * formalU W := formalW_eq_X_pow_mul_formalU W
  have hzw : PowerSeries.X * formalW W = PowerSeries.X ^ 3 * (PowerSeries.X * formalU W) := by
    rw [hw]; ring
  have hww : formalW W ^ 2 = PowerSeries.X ^ 3 * (PowerSeries.X ^ 3 * formalU W ^ 2) := by
    rw [hw]; ring
  rw [formalInvariantDifferentialDenom, hzw, hww, hw]
  simp [PowerSeries.coeff_X_pow_mul', show ¬3 ≤ n by omega]

/-- The denominator has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_formalInvariantDifferentialDenom :
    PowerSeries.constantCoeff W.formalInvariantDifferentialDenom = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_formalInvariantDifferentialDenom_of_lt W (by norm_num)]
  simp

/-- The linear coefficient of the denominator is `-a₁`. -/
@[simp]
theorem coeff_one_formalInvariantDifferentialDenom :
    PowerSeries.coeff 1 W.formalInvariantDifferentialDenom = -W.a₁ := by
  rw [coeff_formalInvariantDifferentialDenom_of_lt W (by norm_num)]
  simp [PowerSeries.coeff_X_pow]

/-- The quadratic coefficient of the denominator is `-a₂`. -/
@[simp]
theorem coeff_two_formalInvariantDifferentialDenom :
    PowerSeries.coeff 2 W.formalInvariantDifferentialDenom = -W.a₂ := by
  rw [coeff_formalInvariantDifferentialDenom_of_lt W (by norm_num)]
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X]

/-! ### The invariant differential in the coordinates `(z, w)` -/

/-- Evaluating `2y + a₁x + a₃` at `(q / w, -1 / w)` clears the denominator `w` when `w ≠ 0`. -/
theorem evalEval_polynomialY_div {K : Type*} [Field K] [Algebra R K] (W : WeierstrassCurve R)
    (q : K) {w : K} (hw : w ≠ 0) :
    (W⁄K).toAffine.polynomialY.evalEval (q / w) (-1 / w) =
      (-2 + algebraMap R K W.a₁ * q + algebraMap R K W.a₃ * w) / w := by
  rw [Affine.evalEval_polynomialY]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  field_simp

/-- **The invariant differential in the coordinates `z = -x / y`, `w = -1 / y`.** Let `D` be a
derivation over `R` on a field `K`, and let `(q, w)` solve the `w`-equation of `W`, so that
`(x, y) = (q / w, -1 / w)` is a point of `W⁄K` when `w ≠ 0`. If `2y + a₁x + a₃` and the denominator
`1 - a₁q - a₂q² - 2a₃w - 2a₄qw - 3a₆w²` do not vanish, then
`(2y + a₁x + a₃)⁻¹ • D x = (1 - a₁q - a₂q² - 2a₃w - 2a₄qw - 3a₆w²)⁻¹ • D q`. The hypothesis on
`2y + a₁x + a₃` is stated in the cleared form `-2 + a₁q + a₃w ≠ 0`, which is equivalent to it
when `w ≠ 0`. -/
theorem inv_evalEval_polynomialY_smul_derivation_div {K M : Type*} [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M]
    (D : Derivation R K M) {q w : K} (heq : w = wEquationRHS W q w)
    (hG : 1 - algebraMap R K W.a₁ * q - algebraMap R K W.a₂ * q ^ 2 -
      2 * algebraMap R K W.a₃ * w - 2 * algebraMap R K W.a₄ * (q * w) -
      3 * algebraMap R K W.a₆ * w ^ 2 ≠ 0)
    (hu : -2 + algebraMap R K W.a₁ * q + algebraMap R K W.a₃ * w ≠ 0) :
    ((W⁄K).toAffine.polynomialY.evalEval (q / w) (-1 / w))⁻¹ • D (q / w) =
      (1 - algebraMap R K W.a₁ * q - algebraMap R K W.a₂ * q ^ 2 -
        2 * algebraMap R K W.a₃ * w - 2 * algebraMap R K W.a₄ * (q * w) -
        3 * algebraMap R K W.a₆ * w ^ 2)⁻¹ • D q := by
  rw [wEquationRHS_def] at heq
  by_cases hw : w = 0
  · subst hw
    obtain rfl : q = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by simpa using heq.symm)
    simp
  have hd := congrArg D heq
  have hD (r : R) : D (algebraMap R K r) = 0 := D.map_algebraMap r
  rw [W.evalEval_polynomialY_div q hw, D.leibniz_div]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hD, smul_zero, add_zero] at hd ⊢
  generalize algebraMap R K W.a₁ = a₁ at *
  generalize algebraMap R K W.a₂ = a₂ at *
  generalize algebraMap R K W.a₃ = a₃ at *
  generalize algebraMap R K W.a₄ = a₄ at *
  generalize algebraMap R K W.a₆ = a₆ at *
  generalize hg : 1 - a₁ * q - a₂ * q ^ 2 - 2 * a₃ * w - 2 * a₄ * (q * w) - 3 * a₆ * w ^ 2 = g
    at *
  -- differentiating the `w`-equation expresses `D w` through `D q`
  have hDw : D w = ((3 * q ^ 2 + a₁ * w + 2 * a₂ * q * w + a₄ * w ^ 2) / g) • D q := by
    have : g • D w = (3 * q ^ 2 + a₁ * w + 2 * a₂ * q * w + a₄ * w ^ 2) • D q := by
      rw [← hg]
      linear_combination (norm := module) hd
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hG, one_smul]
  rw [hDw, smul_smul, smul_smul, ← sub_smul, smul_smul]
  congr 1
  field_simp
  subst hg
  linear_combination 3 * heq

/-! ### Points with series parameters

Over a domain `R`, a series `q` in `R⟦σ⟧` with vanishing constant coefficient is the parameter of
the point `(q / w(q), -1 / w(q))` of `W` over a fraction field `KK` of `R⟦σ⟧`. At such a point the
invariant differential is `D q / G(q)` for every derivation `D`, where `G` is the denominator. -/

section SeriesParameter

variable {σ KK : Type*} [Field KK] [Algebra R KK] [Algebra (MvPowerSeries σ R) KK]
  [IsScalarTower R (MvPowerSeries σ R) KK]

omit [Algebra R KK] [IsScalarTower R (MvPowerSeries σ R) KK] in
/-- The denominator at a parameter `q` has constant coefficient `1`, so it is a unit and its image
in `KK` does not vanish. -/
private theorem algebraMap_subst_formalInvariantDifferentialDenom_ne_zero
    {q : MvPowerSeries σ R} (hq : constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ R) KK
      (PowerSeries.subst q W.formalInvariantDifferentialDenom) ≠ 0 := by
  have hmul : PowerSeries.subst q W.formalInvariantDifferentialDenom *
      PowerSeries.subst q (PowerSeries.invOfUnit W.formalInvariantDifferentialDenom 1) = 1 := by
    rw [← PowerSeries.subst_mul (.of_constantCoeff_zero hq),
      PowerSeries.mul_invOfUnit _ _ W.constantCoeff_formalInvariantDifferentialDenom,
      ← PowerSeries.coe_substAlgHom (.of_constantCoeff_zero hq), map_one]
  exact left_ne_zero_of_mul_eq_one
    (by simpa only [map_mul, map_one] using congrArg (algebraMap (MvPowerSeries σ R) KK) hmul)

/-- The denominator at a parameter `q`, written out in `KK`. -/
private theorem algebraMap_subst_formalInvariantDifferentialDenom {q : MvPowerSeries σ R}
    (hq : constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q W.formalInvariantDifferentialDenom) =
      1 - algebraMap R KK W.a₁ * algebraMap (MvPowerSeries σ R) KK q -
        algebraMap R KK W.a₂ * algebraMap (MvPowerSeries σ R) KK q ^ 2 -
        2 * algebraMap R KK W.a₃ *
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) -
        2 * algebraMap R KK W.a₄ * (algebraMap (MvPowerSeries σ R) KK q *
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))) -
        3 * algebraMap R KK W.a₆ *
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) ^ 2 := by
  rw [subst_formalInvariantDifferentialDenom _ (PowerSeries.HasSubst.of_constantCoeff_zero hq)]
  simp only [Algebra.smul_def, map_sub, map_one, map_mul, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply R (MvPowerSeries σ R) KK]

/-- When `2 ≠ 0` in `R`, `-2 + a₁q + a₃w(q)` has constant coefficient `-2`, so it does not
vanish. -/
private theorem neg_two_add_ne_zero [IsFractionRing (MvPowerSeries σ R) KK] (h2 : (2 : R) ≠ 0)
    {q : MvPowerSeries σ R} (hq : constantCoeff q = 0) :
    -2 + algebraMap R KK W.a₁ * algebraMap (MvPowerSeries σ R) KK q +
      algebraMap R KK W.a₃ *
        algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) ≠ 0 := by
  have hw0 : constantCoeff (PowerSeries.subst q (formalW W)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hq _ (constantCoeff_formalW _)
  have h : (-2 + W.a₁ • q + W.a₃ • PowerSeries.subst q (formalW W) : MvPowerSeries σ R) ≠ 0 :=
    fun h ↦ h2 (by simpa [hq, hw0, map_ofNat] using congrArg constantCoeff h)
  simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R (MvPowerSeries σ R) KK,
    map_ofNat] using
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries σ R) KK)).2 h

/-- `(q, w(q))` solves the `w`-equation in `KK`. -/
private theorem algebraMap_subst_formalW_eq_wEquationRHS {q : MvPowerSeries σ R}
    (hq : constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) =
      wEquationRHS W (algebraMap (MvPowerSeries σ R) KK q)
        (algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))) := by
  rw [← algebraMap_wEquationRHS,
    ← subst_formalW_wEquation _ (PowerSeries.HasSubst.of_constantCoeff_zero hq)]

/-- **The invariant differential at a point with a series parameter** under explicit non-vanishing
of `-2 + a₁q + a₃w(q)` (covering characteristic `2` as well). Put `(x, y) = (q / w(q), -1 / w(q))`
in `KK` with totalized division; every `R`-derivation `D : Derivation R KK M` satisfies
`(2y + a₁x + a₃)⁻¹ • D x = G(q)⁻¹ • D q`, where `G` is `formalInvariantDifferentialDenom`. -/
theorem inv_smul_derivation_div_subst_formalW_of_neg_two_add_ne_zero
    {M : Type*} [AddCommGroup M] [Module R M] [Module KK M]
    (D : Derivation R KK M) {q : MvPowerSeries σ R} (hq : constantCoeff q = 0)
    (hu : -2 + algebraMap R KK W.a₁ * algebraMap (MvPowerSeries σ R) KK q +
      algebraMap R KK W.a₃ *
        algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) ≠ 0) :
    ((W⁄KK).toAffine.polynomialY.evalEval
        (algebraMap (MvPowerSeries σ R) KK q /
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)))
        (-1 / algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))))⁻¹ •
        D (algebraMap (MvPowerSeries σ R) KK q /
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))) =
      (algebraMap (MvPowerSeries σ R) KK
        (PowerSeries.subst q W.formalInvariantDifferentialDenom))⁻¹ •
        D (algebraMap (MvPowerSeries σ R) KK q) := by
  have hG0 := W.algebraMap_subst_formalInvariantDifferentialDenom_ne_zero (KK := KK) hq
  rw [W.algebraMap_subst_formalInvariantDifferentialDenom hq] at hG0 ⊢
  exact W.inv_evalEval_polynomialY_smul_derivation_div D
    (W.algebraMap_subst_formalW_eq_wEquationRHS hq) hG0 hu

/-- **The invariant differential at a point with a series parameter.** Over a ring `R` in which
`2 ≠ 0`, put `(x, y) = (q / w(q), -1 / w(q))` for the parameter `q`, with totalized division
(this is an affine point exactly when `q ≠ 0`; the identity also holds for `q = 0`). Every
derivation `D` satisfies `(2y + a₁x + a₃)⁻¹ · D x = G(q)⁻¹ · D q`, where
`G = 1 - a₁z - a₂z² - 2a₃w - 2a₄zw - 3a₆w²` is `formalInvariantDifferentialDenom`. -/
theorem inv_mul_derivation_div_subst_formalW [IsFractionRing (MvPowerSeries σ R) KK]
    (h2 : (2 : R) ≠ 0) (D : Derivation R KK KK)
    {q : MvPowerSeries σ R} (hq : constantCoeff q = 0) :
    ((W⁄KK).toAffine.polynomialY.evalEval
        (algebraMap (MvPowerSeries σ R) KK q /
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)))
        (-1 / algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))))⁻¹ *
        D (algebraMap (MvPowerSeries σ R) KK q /
          algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W))) =
      (algebraMap (MvPowerSeries σ R) KK
        (PowerSeries.subst q W.formalInvariantDifferentialDenom))⁻¹ *
        D (algebraMap (MvPowerSeries σ R) KK q) := by
  simpa only [smul_eq_mul] using
    W.inv_smul_derivation_div_subst_formalW_of_neg_two_add_ne_zero D hq
      (W.neg_two_add_ne_zero h2 hq)

end SeriesParameter

/-! ### The universal curve

The comparison is made for the universal curve over `ℤ[A₁, ⋯, A₆]`, where the two-variable series
ring is a domain with a fraction field on which the points with series parameters live. -/

section Universal

/-- The two-variable series ring over the universal coefficient ring `ℤ[A₁, ⋯, A₆]`. -/
private abbrev UnivSeries := MvPowerSeries (Fin 2) (MvPolynomial Coeff ℤ)

/-- The fraction field of `UnivSeries`. -/
private abbrev UnivField := FractionRing UnivSeries

/-- The curve on which the points with series parameters live is the base change of the universal
curve to `UnivField`. -/
private theorem fracCurve_eq_baseChange :
    fracCurve Universal.curve (Fin 2) UnivField = Universal.curve⁄UnivField := by
  rw [fracCurve_def, ← IsScalarTower.algebraMap_eq]
  rfl

/-- The point with series parameter `q` is the affine point `(q / w(q), -1 / w(q))`. -/
private theorem coords_thetaPoint (hΔ : (fracCurve Universal.curve (Fin 2) UnivField).Δ ≠ 0)
    {q : UnivSeries} (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    Universal.curve.thetaPoint hΔ hq hq0 ≠ 0 ∧
      Affine.Point.xCoord (Universal.curve.thetaPoint hΔ hq hq0) =
        algebraMap UnivSeries UnivField q /
          algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve)) ∧
      Affine.Point.yCoord (Universal.curve.thetaPoint hΔ hq hq0) =
        -1 / algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve)) := by
  have h : (fracCurve Universal.curve (Fin 2) UnivField).toAffine.Nonsingular
      (algebraMap UnivSeries UnivField q /
        algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve)))
      (-1 / algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve))) := by
    have hΔ' := hΔ
    rw [fracCurve_eq_baseChange] at hΔ' ⊢
    refine chord_point_nonsingular _ ?_
      (algebraMap_subst_formalW_ne_zero Universal.curve hq hq0) hΔ'
    simpa [wEquationRHS_def, WeierstrassCurve.baseChange] using
      Universal.curve.algebraMap_subst_formalW_eq_wEquationRHS hq
  rw [thetaPoint_eq_some Universal.curve hΔ hq hq0 h]
  exact ⟨Affine.Point.some_ne_zero h, Affine.Point.xCoord_some h, Affine.Point.yCoord_some h⟩

/-- `2y + a₁x + a₃` does not vanish at the point `(q / w(q), -1 / w(q))`. -/
private theorem evalEval_polynomialY_div_ne_zero {q : UnivSeries} (hq : constantCoeff q = 0)
    (hq0 : q ≠ 0) :
    (Universal.curve⁄UnivField).toAffine.polynomialY.evalEval
        (algebraMap UnivSeries UnivField q /
          algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve)))
        (-1 / algebraMap UnivSeries UnivField (PowerSeries.subst q (formalW Universal.curve))) ≠
      0 := by
  have hw := algebraMap_subst_formalW_ne_zero Universal.curve (KK := UnivField) hq hq0
  rw [Universal.curve.evalEval_polynomialY_div _ hw]
  exact div_ne_zero (Universal.curve.neg_two_add_ne_zero two_ne_zero hq) hw

/-- **The invariance of `ω` for the universal curve**: `F_X(X, Y) · G(X) = G(F(X, Y))`. -/
private theorem pderiv_mul_subst_formalInvariantDifferentialDenom_universal :
    pderiv 0 (formalGroup Universal.curve).toPowerSeries *
        PowerSeries.subst (X 0 : UnivSeries) Universal.curve.formalInvariantDifferentialDenom =
      PowerSeries.subst (formalGroup Universal.curve).toPowerSeries
        Universal.curve.formalInvariantDifferentialDenom := by
  classical
  -- the partial derivative in the first variable, extended to the fraction field
  let D : Derivation (MvPolynomial Coeff ℤ) UnivField UnivField :=
    Derivation.extendOfIsLocalization (nonZeroDivisors UnivSeries)
      ((Algebra.linearMap UnivSeries UnivField).compDer (pderiv 0))
  have hD (a : UnivSeries) : D (algebraMap UnivSeries UnivField a) =
      algebraMap UnivSeries UnivField (pderiv 0 a) := by
    simp [D, Derivation.extendOfIsLocalization_algebraMap]
  have hF : (formalGroup Universal.curve).toPowerSeries =
      subst (pairSubstitution (X 0 : UnivSeries) (X 1)) (formalAdd Universal.curve) := by
    rw [formalGroup_toPowerSeries, rename_eq_subst]
    congr 1
    funext i
    rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp
  rw [hF]
  have hΔ := fracCurve_Δ_ne_zero Universal.curve (σ := Fin 2) (KK := UnivField)
    Universal.curve_Δ_ne_zero
  have hχ := hasSubst_coordSpecialize (O := MvPolynomial Coeff ℤ) (0 : Fin 2)
  have hc₀ : constantCoeff (X 0 : UnivSeries) = 0 := constantCoeff_X _
  have hc₁ : constantCoeff (X 1 : UnivSeries) = 0 := constantCoeff_X _
  have h₀ : (X 0 : UnivSeries) ≠ 0 := nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h₁ : (X 1 : UnivSeries) ≠ 0 := nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have hχ₀ := subst_coordSpecialize_X_self (O := MvPolynomial Coeff ℤ) (0 : Fin 2)
  have hχ₁ := subst_coordSpecialize_X_of_ne (O := MvPolynomial Coeff ℤ) (i := (0 : Fin 2))
    (j := 1) (by simp)
  have hFc := constantCoeff_subst_pair_formalAdd Universal.curve hc₀ hc₁
  have hF0 := subst_pair_formalAdd_ne_zero Universal.curve hχ hc₀ hc₁ hχ₀ hχ₁
  -- the three points with parameters `X 0`, `X 1` and `F(X 0, X 1)`, and their sum relation
  obtain ⟨-, hPx, hPy⟩ := coords_thetaPoint hΔ hc₀ h₀
  obtain ⟨-, hQx, hQy⟩ := coords_thetaPoint hΔ hc₁ h₁
  obtain ⟨-, hSx, hSy⟩ := coords_thetaPoint hΔ hFc hF0
  have e := thetaPoint_add_of_subst_separates Universal.curve (KK := UnivField) hΔ hχ hc₀ hc₁
    h₀ h₁ hχ₀ hχ₁ hFc hF0
  generalize Universal.curve.thetaPoint hΔ hc₀ h₀ = P at hPx hPy e
  generalize Universal.curve.thetaPoint hΔ hc₁ h₁ = Q at hQx hQy e
  generalize Universal.curve.thetaPoint hΔ hFc hF0 = S at hSx hSy e
  -- move them to `Universal.curve⁄UnivField`, the curve the derivation lemmas are stated on
  revert P Q S
  rw [fracCurve_eq_baseChange]
  intro P hPx hPy Q hQx hQy S hSx hSy e
  -- additivity of `dx / (2y + a₁x + a₃)` along `P + Q = S`
  have key := Affine.Point.inv_smul_derivation_xCoord_add D
    (fun _ ↦ hPx ▸ hPy ▸ evalEval_polynomialY_div_ne_zero hc₀ h₀)
    (fun _ ↦ hQx ▸ hQy ▸ evalEval_polynomialY_div_ne_zero hc₁ h₁)
    (e ▸ hSx ▸ hSy ▸ evalEval_polynomialY_div_ne_zero hFc hF0)
  rw [e, hPx, hPy, hQx, hQy, hSx, hSy, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Universal.curve.inv_mul_derivation_div_subst_formalW two_ne_zero D hc₀,
    Universal.curve.inv_mul_derivation_div_subst_formalW two_ne_zero D hc₁,
    Universal.curve.inv_mul_derivation_div_subst_formalW two_ne_zero D hFc] at key
  simp only [hD, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by simp), map_one,
    _root_.map_zero, mul_one, mul_zero, add_zero] at key
  apply IsFractionRing.injective UnivSeries UnivField
  rw [map_mul, (inv_mul_eq_iff_eq_mul₀
    (Universal.curve.algebraMap_subst_formalInvariantDifferentialDenom_ne_zero hFc)).1 key]
  field_simp [Universal.curve.algebraMap_subst_formalInvariantDifferentialDenom_ne_zero
    (KK := UnivField) hc₀]

/-- For the universal curve, `F_X(0, T)` is the denominator: set `X = 0` in the invariance. -/
private theorem subst_pderiv_formalGroup_universal :
    subst ![0, PowerSeries.X] (pderiv 0 (formalGroup Universal.curve).toPowerSeries) =
      Universal.curve.formalInvariantDifferentialDenom := by
  have hF := (formalGroup Universal.curve).zero_constantCoeff
  have ha : HasSubst (![0, PowerSeries.X] : Fin 2 → PowerSeries (MvPolynomial Coeff ℤ)) :=
    HasSubst.zero_X
  have h := congrArg (subst (![0, PowerSeries.X] : Fin 2 → PowerSeries (MvPolynomial Coeff ℤ)))
    pderiv_mul_subst_formalInvariantDifferentialDenom_universal
  rw [subst_mul ha, subst_powerSeriesSubst ha (PowerSeries.HasSubst.X _),
    subst_powerSeriesSubst ha (PowerSeries.HasSubst.of_constantCoeff_zero hF),
    (formalGroup Universal.curve).zero_add PowerSeries.HasSubst.X', PowerSeries.X_subst] at h
  simpa [subst_X ha, PowerSeries.subst_zero_eq_C_constantCoeff] using h

end Universal

/-! ### The invariant differential of the formal group -/

/-- **The invariant differential of the formal group of a Weierstrass curve is the expansion of
`ω = dx / (2y + a₁x + a₃)`** in the coordinate `z` at the point at infinity:
`P(z) · (1 - a₁z - a₂z² - 2a₃w - 2a₄zw - 3a₆w²) = 1`, where `P(T) dT` is the normalised invariant
differential of `Ê` (Silverman IV.4). No ellipticity is needed. -/
theorem invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom :
    (formalGroup W).invariantDifferential * W.formalInvariantDifferentialDenom = 1 := by
  have h := (formalGroup Universal.curve).invariantDifferential_mul_subst_pderiv
  rw [subst_pderiv_formalGroup_universal] at h
  have := congrArg (PowerSeries.map W.specialize) h
  rw [map_mul, map_one, FormalGroup.map_invariantDifferential, map_specialize_formalGroup,
    ← map_formalInvariantDifferentialDenom] at this
  simpa using this

/-- **The partial derivative of the group law at `X = 0`**: `F_X(0, T)` is the denominator
`1 - a₁T - a₂T² - 2a₃w(T) - 2a₄Tw(T) - 3a₆w(T)²`. -/
theorem subst_pderiv_formalGroup :
    subst ![0, PowerSeries.X] (pderiv 0 (formalGroup W).toPowerSeries) =
      W.formalInvariantDifferentialDenom := by
  have h₁ := (formalGroup W).invariantDifferential_mul_subst_pderiv
  have h₂ := W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  linear_combination W.formalInvariantDifferentialDenom * h₁ -
    subst ![0, PowerSeries.X] (pderiv 0 (formalGroup W).toPowerSeries) * h₂

/-- The invariant differential of `Ê` has linear coefficient `a₁`. -/
@[simp]
theorem coeff_one_invariantDifferential_formalGroup :
    PowerSeries.coeff 1 (formalGroup W).invariantDifferential = W.a₁ := by
  have h := congrArg (PowerSeries.coeff 1)
    W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h
  linear_combination h

/-- The invariant differential of `Ê` has quadratic coefficient `a₁² + a₂`. -/
@[simp]
theorem coeff_two_invariantDifferential_formalGroup :
    PowerSeries.coeff 2 (formalGroup W).invariantDifferential = W.a₁ ^ 2 + W.a₂ := by
  have h := congrArg (PowerSeries.coeff 2)
    W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h
  linear_combination h

/-! ### The formal logarithm and exponential -/

section LogarithmExponential

variable [Algebra ℚ R]

/-- **The formal logarithm of `Ê` is the integral of `ω`**: over a `ℚ`-algebra its derivative times
the denominator `1 - a₁z - a₂z² - 2a₃w - 2a₄zw - 3a₆w²` is `1` (Silverman IV.5). -/
theorem derivative_log_formalGroup_mul_formalInvariantDifferentialDenom :
    PowerSeries.derivative (formalGroup W).log * W.formalInvariantDifferentialDenom = 1 := by
  rw [FormalGroup.derivative_log]
  exact W.invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom

/-- The quadratic coefficient of the formal logarithm of `Ê` is `a₁ / 2`. -/
@[simp]
theorem coeff_two_log_formalGroup :
    PowerSeries.coeff 2 (formalGroup W).log = (2 : ℚ)⁻¹ • W.a₁ := by
  rw [FormalGroup.coeff_log]
  simp

/-- The cubic coefficient of the formal logarithm of `Ê` is `(a₁² + a₂) / 3`. -/
@[simp]
theorem coeff_three_log_formalGroup :
    PowerSeries.coeff 3 (formalGroup W).log = (3 : ℚ)⁻¹ • (W.a₁ ^ 2 + W.a₂) := by
  rw [FormalGroup.coeff_log]
  simp

/-- Over a `ℚ`-algebra, the derivative of the formal exponential of `Ê` is the invariant
differential denominator evaluated at that exponential (Silverman, *The Arithmetic of Elliptic
Curves*, IV.4–5). -/
theorem derivative_exp_formalGroup (W : WeierstrassCurve R) :
    PowerSeries.derivative (formalGroup W).exp =
      PowerSeries.subst (formalGroup W).exp W.formalInvariantDifferentialDenom := by
  rw [FormalGroup.derivative_exp, W.subst_pderiv_formalGroup]

end LogarithmExponential

end WeierstrassCurve
