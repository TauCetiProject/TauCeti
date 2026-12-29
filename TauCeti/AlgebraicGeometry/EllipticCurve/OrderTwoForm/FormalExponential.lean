/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Translation
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
public import TauCeti.RingTheory.PowerSeries.Cubic.Parametrization
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import TauCeti.RingTheory.MvPowerSeries.InverseFunction
import TauCeti.RingTheory.PowerSeries.Cubic.Basic

/-!
# The normalized parametrization of `y² + axy = x³ + x` is the formal exponential

Let `W` be the curve `y² + axy = x³ + x` (`WeierstrassCurve.orderTwoForm a`) over a commutative
ring `R`, `Ê` its formal group law in the parameter `ξ = -x / y` at the point at infinity
(`WeierstrassCurve.formalGroup`), `λ(ξ)` the expansion of `-1 / y` (`WeierstrassCurve.formalW`),
and `𝔶(ξ) = (1 - aξ) λ(ξ) / ξ²` the expansion of the coordinate `y` of the translate by the point
`(0, 0)` (`WeierstrassCurve.formalTranslateY`), with `x(Q + T) = λ(ξ) / ξ`
(`WeierstrassCurve.formalTranslateX`). Write `Ê^y = 𝔶 • Ê` for the formal group law of `W` in the
parameter `y` at `(0, 0)`.

The pair of series `(x, y)` of `TauCeti.IsNormalizedCubicParametrization a x y` (no constant terms,
`y² + axy = x³ + x` and `y' = 1 + 3x² - ay`) is the expansion at `(0, 0)` of the coordinates in a
parameter `z` in which the invariant differential is `dz`. Over a `ℚ`-algebra it is unique, and
this file identifies it with the formal group: if `ξ̂ = exp_Ê` is the formal exponential of `Ê`,
then `x = λ(ξ̂) / ξ̂`, `y = 𝔶(ξ̂)` and `ξ̂ · (y + ax) = x`, and `y` is the formal exponential of
`Ê^y`, so `y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))`. The identity characterizes `Ê^y` among bivariate
power series. Over any commutative ring, substitution of `y`
carries the invariant derivation `D = (1 + 3𝔵(Z)² - aZ) d/dZ` of `Ê^y` to `d/dz`, where `𝔵` is
the series with `x = 𝔵(y)` on the curve.

The proof does not divide power series. Along the translation by `(0, 0)` the invariant
differential `dy / (1 + 3x² - ay)` pulls back to the invariant differential of `Ê`, written in
`ξ`; as `exp_Ê' = (D_Ê ξ) ∘ exp_Ê` for the invariant derivation `D_Ê` of `Ê`, the pair
`(x(Q + T), y(Q + T))` evaluated at `exp_Ê` is a normalized parametrization, and uniqueness
identifies it with `(x, y)`.

## Main results

* `WeierstrassCurve.derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom`:
  `𝔶'(ξ) · (1 - aξ - 2ξλ(ξ)) = 1 + 3 x(Q + T)² - a𝔶(ξ)`, over any commutative ring.
* `WeierstrassCurve.isNormalizedCubicParametrization_subst_exp_formalGroup`: over a `ℚ`-algebra,
  `(x(Q + T), 𝔶)` evaluated at `exp_Ê` is the normalized parametrization.
* `TauCeti.IsNormalizedCubicParametrization.eq_subst_exp_formalGroup`: hence every normalized
  parametrization is `(x, y) = (λ(ξ̂) / ξ̂, 𝔶(ξ̂))` with `ξ̂ = exp_Ê`, and
  `TauCeti.IsNormalizedCubicParametrization.exp_formalGroup_mul_add`: `ξ̂ · (y + ax) = x`.
* `TauCeti.IsNormalizedCubicParametrization.eq_exp`: `y` is the formal exponential of `Ê^y`;
  `TauCeti.IsNormalizedCubicParametrization.subst_X_add_X`: `y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))`.
* `TauCeti.IsNormalizedCubicParametrization.subst_X_add_X_eq_subst_iff`: the addition identity
  characterizes the formal group law in the parameter `y`.
* `TauCeti.IsNormalizedCubicParametrization.derivative_subst`: `(G(y))' = (D G)(y)`, over any
  commutative ring.
* `WeierstrassCurve.invariantDerivation_formalTranslate_smul_formalGroup`: the invariant derivation
  of `Ê^y` is `(1 + 3𝔵(Z)² - aZ) d/dZ`, over any commutative ring.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1, IV.4 and IV.5.
-/

public section

namespace WeierstrassCurve

open PowerSeries

variable {R : Type*} [CommRing R]

/-- **The invariant differential at `(0, 0)` pulls back to that of the formal group**: on
`y² + axy = x³ + x`, the translates `x(Q + T) = λ(ξ) / ξ` and `y(Q + T) = (1 - aξ) λ(ξ) / ξ²` of the
coordinates by the point `T = (0, 0)` satisfy
`y(Q + T)' · (1 - aξ - 2ξλ(ξ)) = 1 + 3 x(Q + T)² - a y(Q + T)`, where
`dξ / (1 - aξ - 2ξλ(ξ))` is the invariant differential in the parameter `ξ` at the point at
infinity. This holds over every commutative ring. -/
theorem derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom (a : R) :
    derivative (orderTwoForm a).formalTranslateY *
        (orderTwoForm a).formalInvariantDifferentialDenom =
      1 + 3 * (orderTwoForm a).formalTranslateX ^ 2 - C a * (orderTwoForm a).formalTranslateY := by
  have hY := (orderTwoForm a).X_sq_mul_formalTranslateY
  have hX := (orderTwoForm a).X_mul_formalTranslateX
  have hdY := congrArg derivative hY
  have hw' := (orderTwoForm a).derivative_formalW_mul_formalInvariantDifferentialDenom
  have hwe := (orderTwoForm a).formalW_wEquation
  have hD := (orderTwoForm a).formalInvariantDifferentialDenom_def
  rw [wEquationRHS_powerSeries] at hwe
  simp only [orderTwoForm_a₁, orderTwoForm_a₂, orderTwoForm_a₃, orderTwoForm_a₄,
    orderTwoForm_a₆, map_one, map_zero, one_mul, zero_mul, mul_zero, mul_one, zero_smul,
    one_smul, smul_eq_C_mul, sub_zero, add_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, derivative_C, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    map_ofNat, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, zero_sub] at hY hX hdY hw' hwe hD
  rw [hD] at hw' ⊢
  -- after multiplication by `ξ⁴` both sides are polynomials in `ξ`, `λ`, `λ'`, `x(Q + T)` and
  -- `y(Q + T)`; they agree modulo the `w`-equation `λ = ξ³ + aξλ + ξλ²`, its derivative, and
  -- `ξ x(Q + T) = λ`, `ξ² y(Q + T) = (1 - aξ) λ`
  refine X_pow_mul_cancel (k := 4) ?_
  linear_combination X ^ 2 * (1 - C a * X - 2 * (X * (orderTwoForm a).formalW)) * hdY +
    (1 - C a * X) * X ^ 2 * hw' +
    (C a * X ^ 2 - 2 * X * (1 - C a * X - 2 * (X * (orderTwoForm a).formalW))) * hY -
    3 * X ^ 2 * (X * (orderTwoForm a).formalTranslateX + (orderTwoForm a).formalW) * hX +
    X * (3 * C a * X - 2) * hwe

/-- **The translate by `(0, 0)` at the formal exponential is the normalized parametrization**:
over a `ℚ`-algebra, with `ξ̂ = exp_Ê` the formal exponential of the formal group law `Ê` of
`y² + axy = x³ + x`, the series `x(Q + T)` and `y(Q + T)` evaluated at `ξ̂` have no constant term,
lie on the curve and satisfy `y' = 1 + 3x² - ay`. -/
theorem isNormalizedCubicParametrization_subst_exp_formalGroup [Algebra ℚ R] (a : R) :
    TauCeti.IsNormalizedCubicParametrization a
      ((orderTwoForm a).formalTranslateX.subst (orderTwoForm a).formalGroup.exp)
      ((orderTwoForm a).formalTranslateY.subst (orderTwoForm a).formalGroup.exp) := by
  have he₀ := (orderTwoForm a).formalGroup.constantCoeff_exp
  have he := HasSubst.of_constantCoeff_zero' he₀
  have heq := (orderTwoForm a).equation_formalTranslate (orderTwoForm_a₃ a) (orderTwoForm_a₆ a)
  rw [baseChange, map_orderTwoForm, orderTwoForm_equation_iff, PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at heq
  refine ⟨constantCoeff_subst_eq_zero he₀ _ (constantCoeff_formalTranslateX _),
    constantCoeff_subst_eq_zero he₀ _ (constantCoeff_formalTranslateY _), ?_, ?_⟩
  · simpa only [subst_add he, subst_mul he, subst_pow he, subst_C, ← C_apply] using
      congrArg (subst (orderTwoForm a).formalGroup.exp) heq
  -- the chain rule with `ξ̂' = (D_Ê ξ) ∘ ξ̂`, where `D_Ê ξ = 1 - aξ - 2ξλ(ξ)` is the denominator of
  -- the invariant differential of `Ê`
  · rw [derivative_subst he, FormalGroup.derivative_exp, subst_pderiv_formalGroup,
      ← subst_mul he, derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom]
    simp [← coe_substAlgHom he, map_ofNat, C_eq_algebraMap]

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open PowerSeries WeierstrassCurve

variable {R : Type*} [CommRing R] [Algebra ℚ R] {a : R} {x y : R⟦X⟧}

/-- **The normalized parametrization of `y² + axy = x³ + x` in terms of the formal group**: over
a `ℚ`-algebra, if `(x, y)` is the normalized parametrization and `ξ̂ = exp_Ê` is the formal
exponential of the formal group law `Ê` of the curve, then `x = λ(ξ̂) / ξ̂` and `y = 𝔶(ξ̂)`, the
translates of the coordinates by `(0, 0)` evaluated at `ξ̂`. -/
theorem eq_subst_exp_formalGroup (h : IsNormalizedCubicParametrization a x y) :
    (x, y) = ((orderTwoForm a).formalTranslateX.subst (orderTwoForm a).formalGroup.exp,
      (orderTwoForm a).formalTranslateY.subst (orderTwoForm a).formalGroup.exp) :=
  have : HasUniqueDiv R := .of_module_rat R
  h.eq (isNormalizedCubicParametrization_subst_exp_formalGroup a)

/-- **The exponential of `Ê` is `x / (y + ax)`**: over a `ℚ`-algebra, if `(x, y)` is the
normalized parametrization of `y² + axy = x³ + x`, the formal exponential `ξ̂` of its formal group
law `Ê` satisfies `ξ̂ · (y + ax) = x`. As `y + ax = z + O(z²)`, this determines `ξ̂`. -/
theorem exp_formalGroup_mul_add (h : IsNormalizedCubicParametrization a x y) :
    (orderTwoForm a).formalGroup.exp * (y + C a * x) = x := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.eq_subst_exp_formalGroup
  have he := HasSubst.of_constantCoeff_zero' (orderTwoForm a).formalGroup.constantCoeff_exp
  -- `ξ · (y(Q + T) + a x(Q + T)) = x(Q + T)`, evaluated at `ξ̂`
  have hX : X * ((orderTwoForm a).formalTranslateY + C a * (orderTwoForm a).formalTranslateX) =
      (orderTwoForm a).formalTranslateX := by
    rw [formalTranslateX_def, formalTranslateY_def, orderTwoForm_a₁]
    ring
  simpa only [subst_mul he, subst_add he, subst_C, ← C_apply, subst_X he] using
    congrArg (subst (orderTwoForm a).formalGroup.exp) hX

/-- **The normalized parametrization is the formal exponential**: over a `ℚ`-algebra, if `(x, y)`
is the normalized parametrization of `y² + axy = x³ + x`, then `y` is the formal exponential of
the formal group law `Ê^y = 𝔶 • Ê` of the curve in the parameter `y` at `(0, 0)`. -/
theorem eq_exp (h : IsNormalizedCubicParametrization a x y) :
    y = ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
      (orderTwoForm a).formalGroup).exp := by
  rw [(Prod.mk.inj h.eq_subst_exp_formalGroup).2, FormalGroup.exp_smul]
  simp [rescale_one]

/-- **The addition law in the parameter `y`**: over a `ℚ`-algebra, if `(x, y)` is the normalized
parametrization of `y² + axy = x³ + x`, then `y(z₀ + z₁) = Ê^y(y(z₀), y(z₁))` for the formal group
law `Ê^y` of the curve in the parameter `y` at `(0, 0)`. -/
theorem subst_X_add_X (h : IsNormalizedCubicParametrization a x y) :
    y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.subst (fun i ↦ y.toMvPowerSeries i)
        ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
          (orderTwoForm a).formalGroup).toPowerSeries := by
  rw [h.eq_exp]
  simpa only [FormalGroup.expHom_toPowerSeries, FormalGroup.𝔾ₐ_toPowerSeries] using
    (FormalGroup.expHom _).hom

/-- Over a rational algebra, the only bivariate series satisfying the addition identity for a
normalized parametrization of `y² + axy = x³ + x` is the formal group law in the parameter `y`. -/
theorem subst_X_add_X_eq_subst_iff (h : IsNormalizedCubicParametrization a x y)
    (G : MvPowerSeries (Fin 2) R) :
    y.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) =
        MvPowerSeries.subst (fun i ↦ y.toMvPowerSeries i) G ↔
      G = ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
        (orderTwoForm a).formalGroup).toPowerSeries := by
  constructor
  · intro hG
    have heq := hG.symm.trans h.subst_X_add_X
    rw [h.eq_exp] at heq
    let F := (orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
      (orderTwoForm a).formalGroup
    have hexp := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) F.constantCoeff_exp
    have hlog := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) F.constantCoeff_log
    have hcancel (i : Fin 2) :
        MvPowerSeries.substAlgHom (R := R) hlog (F.exp.toMvPowerSeries i) = MvPowerSeries.X i := by
      rw [MvPowerSeries.coe_substAlgHom,
        PowerSeries.subst_toMvPowerSeries_toMvPowerSeries F.constantCoeff_log,
        F.subst_log_exp, PowerSeries.toMvPowerSeries_X]
    exact MvPowerSeries.substAlgHom_injective_of_substAlgHom_apply_eq_X hexp hlog hcancel
      (by simpa only [MvPowerSeries.coe_substAlgHom] using heq)
  · rintro rfl
    exact h.subst_X_add_X

end TauCeti.IsNormalizedCubicParametrization

namespace WeierstrassCurve

open PowerSeries

variable {R : Type*} [CommRing R]

/-- **The invariant derivation of the formal group law in the parameter `y`**: let `𝔵` be a
series without constant term with `Z² + a𝔵Z = 𝔵³ + 𝔵`, the expansion of `x` in the parameter `y`
at `(0, 0)` of `y² + axy = x³ + x` (it exists and is unique,
`TauCeti.existsUnique_cubic_series`). Then the invariant derivation of the formal group law
`Ê^y = 𝔶 • Ê` of the curve in the parameter `y` is `(1 + 3𝔵(Z)² - aZ) d/dZ`: its invariant
differential is `dZ / (1 + 3𝔵(Z)² - aZ)`, the expansion of `dx / (2y + ax)`. This holds over
every commutative ring. -/
theorem invariantDerivation_formalTranslate_smul_formalGroup {a : R} {f : R⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : X ^ 2 + C a * f * X = f ^ 3 + f) (g : R⟦X⟧) :
    ((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
        (orderTwoForm a).formalGroup).invariantDerivation g =
      (1 + 3 * f ^ 2 - C a * X) * derivative g := by
  set φ := (orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a)
  set G := φ • (orderTwoForm a).formalGroup
  -- the invariant differential of `Ê^y` pulls back along `𝔶` to that of `Ê`: `P_G(𝔶) 𝔶' = P_Ê`
  have hω := (FormalGroup.smulIso φ (orderTwoForm a).formalGroup).toHom
    |>.subst_invariantDifferential_mul_derivative
  rw [FormalGroup.smulIso_toHom_toPowerSeries, toPowerSeries_formalTranslate,
    coeff_one_formalTranslateY, orderTwoForm_a₄, one_smul] at hω
  -- `(1 + 3𝔵² - aZ)(𝔶) = 1 + 3 x(Q + T)² - a𝔶 = 𝔶' · D_Ê`
  have hQ : subst (orderTwoForm a).formalTranslateY (1 + 3 * f ^ 2 - C a * X) =
      derivative (orderTwoForm a).formalTranslateY *
        (orderTwoForm a).formalInvariantDifferentialDenom := by
    rw [derivative_formalTranslateY_orderTwoForm_mul_formalInvariantDifferentialDenom,
      ← subst_formalTranslateY_of_cubic_series _ (orderTwoForm_a₂ a) (orderTwoForm_a₃ a)
        (orderTwoForm_a₄ a) (orderTwoForm_a₆ a) hf₀ (by simpa using hf)]
    simp [← coe_substAlgHom (.of_constantCoeff_zero' (constantCoeff_formalTranslateY _)),
      substAlgHom_X, map_ofNat, C_eq_algebraMap]
  -- so `P_G · (1 + 3𝔵² - aZ) = 1`, as substitution of `𝔶` is injective
  have hP : G.invariantDifferential * (1 + 3 * f ^ 2 - C a * X) = 1 := by
    apply φ.substAlgEquiv.injective
    rw [map_mul, map_one, TauCeti.FormalCoordinate.substAlgEquiv_apply,
      TauCeti.FormalCoordinate.substAlgEquiv_apply, toPowerSeries_formalTranslate, hQ,
      ← mul_assoc, hω, invariantDifferential_formalGroup_mul_formalInvariantDifferentialDenom]
  rw [FormalGroup.invariantDerivation_apply, left_inv_eq_right_inv
    ((mul_comm _ _).trans G.invariantDifferential_mul_subst_pderiv) hP]

end WeierstrassCurve

namespace TauCeti.IsNormalizedCubicParametrization

open PowerSeries WeierstrassCurve

variable {R : Type*} [CommRing R] {a : R} {x y : R⟦X⟧}

/-- **Substitution of `y` carries the invariant derivation to `d/dz`**: if `(x, y)` is a
normalized parametrization of `y² + axy = x³ + x`, then `(G(y))' = (D G)(y)` for every series `G`,
where `D` is the invariant derivation of the formal group law `Ê^y` of the curve in the parameter
`y` at `(0, 0)` (`WeierstrassCurve.invariantDerivation_formalTranslate_smul_formalGroup` computes
it). This holds over every commutative ring. -/
theorem derivative_subst (h : IsNormalizedCubicParametrization a x y) (g : R⟦X⟧) :
    derivative (g.subst y) =
      (((orderTwoForm a).formalTranslate (isUnit_orderTwoForm_a₄ a) •
          (orderTwoForm a).formalGroup).invariantDerivation g).subst y := by
  obtain ⟨f, ⟨hf₀, hf⟩, -⟩ := existsUnique_cubic_series a
  have hy := HasSubst.of_constantCoeff_zero' h.constantCoeff_y
  -- `x = f(y)`: both have no constant term and solve the cubic with `y`
  have hx : x = f.subst y :=
    eq_of_cubic_series h.constantCoeff_x
      (by simp [constantCoeff_subst_of_constantCoeff_zero' h.constantCoeff_y, hf₀])
      h.constantCoeff_y h.equation (cubic_equation_subst hy hf)
  have hQ : (1 + 3 * f ^ 2 - C a * X).subst y = 1 + 3 * (f.subst y) ^ 2 - C a * y := by
    simp [← coe_substAlgHom hy, substAlgHom_X, map_ofNat, C_eq_algebraMap]
  -- the chain rule, with `y' = 1 + 3x² - ay`
  rw [invariantDerivation_formalTranslate_smul_formalGroup hf₀ hf, subst_mul hy, hQ,
    PowerSeries.derivative_subst hy, h.derivative_y, hx, mul_comm]

end TauCeti.IsNormalizedCubicParametrization
