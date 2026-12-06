/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.RingTheory.Derivation.FirstOrder
public import TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The polynomial `sl₂` action with its Cartan correction

For `w : R`, the three first-order operators on `R[y]` are `e = ∂y`,
`h = -2y ∂y + w` and `f = -y² ∂y + wy`. Their full bracket relations define a
representation of the canonical matrix Lie algebra `sl (Fin 2) R`.

The Cartan correction is the rank-one formula of Frenkel, *Langlands Correspondence
for Loop Groups*, §5.2. The horizontal formulas appear in Fedor K. Popov's formal
source, VOA/Examples/WakimotoCharged.lean at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. Leonardo Rastelli is credited for the
informal mathematics; Fedor K. Popov for the formal source.
-/

public section

namespace TauCeti.Sl2

open Polynomial
attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

private noncomputable def polynomialH (w : R) : Module.End R R[X] :=
  -(2 : R) • (LinearMap.mulLeft R X * derivative) + w • 1

private noncomputable def polynomialF (w : R) : Module.End R R[X] :=
  -(LinearMap.mulLeft R (X ^ 2) * derivative) + w • LinearMap.mulLeft R X

private theorem polynomialH_apply (w : R) (p : R[X]) :
    polynomialH w p = -(2 : R) • (X * derivative p) + w • p := by
  simp only [polynomialH, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, LinearMap.mulLeft_apply, one_apply_eq_self]

private theorem polynomialF_apply (w : R) (p : R[X]) :
    polynomialF w p = -(X ^ 2 * derivative p) + w • (X * p) := by
  simp only [polynomialF, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, LinearMap.mulLeft_apply]

private theorem lie_derivative_polynomialF (w : R) :
    ⁅(derivative : Module.End R R[X]), polynomialF w⁆ = polynomialH w := by
  refine LinearMap.ext fun p ↦ ?_
  have hx := congrArg (fun D : Module.End R R[X] ↦ D p)
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) X)
  have hxx := congrArg (fun D : Module.End R R[X] ↦ D (derivative p))
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) (X ^ 2))
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply] at hx hxx
  -- At hx, the bundled derivative linear map is evaluated at p; at hxx it is evaluated at ∂p.
  change derivative (X * p) - X * derivative p = derivative X * p at hx
  change derivative (X ^ 2 * derivative p) - X ^ 2 * derivative (derivative p) =
    derivative (X ^ 2) * derivative p at hxx
  simp only [derivative_X, one_mul] at hx
  simp only [derivative_X_pow] at hxx
  norm_num only [Nat.reduceSub, pow_one] at hxx
  simp only [map_ofNat] at hxx
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    polynomialF_apply, polynomialH_apply, map_add, map_neg]
  simp only [derivative_smul]
  simp only [smul_eq_C_mul, map_ofNat, map_neg]
  linear_combination -hxx + C w * hx

private theorem lie_polynomialH_derivative (w : R) :
    ⁅polynomialH w, (derivative : Module.End R R[X])⁆ =
      (2 : R) • (derivative : Module.End R R[X]) := by
  refine LinearMap.ext fun p ↦ ?_
  have hx := congrArg (fun D : Module.End R R[X] ↦ D (derivative p))
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) X)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply] at hx
  -- The bundled derivative linear map in hx is the polynomial derivative evaluated at ∂p.
  change derivative (X * derivative p) - X * derivative (derivative p) =
    derivative X * derivative p at hx
  simp only [derivative_X, one_mul] at hx
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, polynomialH_apply, map_add]
  simp only [derivative_smul]
  simp only [smul_eq_C_mul, map_neg, map_ofNat]
  linear_combination 2 * hx

private theorem lie_polynomialH_polynomialF (w : R) :
    ⁅polynomialH w, polynomialF w⁆ = -((2 : R) • polynomialF w) := by
  refine LinearMap.ext fun p ↦ ?_
  have hx := congrArg (fun D : Module.End R R[X] ↦ D p)
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) X)
  have hxd := congrArg (fun D : Module.End R R[X] ↦ D (derivative p))
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) X)
  have hxx := congrArg (fun D : Module.End R R[X] ↦ D (derivative p))
    (Derivation.lie_mulLeft (Polynomial.derivative' : Derivation R R[X] R[X]) (X ^ 2))
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.mulLeft_apply] at hx hxd hxx
  -- The derivative linear map is evaluated at p in hx and at ∂p in hxd and hxx.
  change derivative (X * p) - X * derivative p = derivative X * p at hx
  change derivative (X * derivative p) - X * derivative (derivative p) =
    derivative X * derivative p at hxd
  change derivative (X ^ 2 * derivative p) - X ^ 2 * derivative (derivative p) =
    derivative (X ^ 2) * derivative p at hxx
  simp only [derivative_X, one_mul] at hx hxd
  simp only [derivative_X_pow] at hxx
  norm_num only [Nat.reduceSub, pow_one] at hxx
  simp only [map_ofNat] at hxx
  simp only [Ring.lie_def, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, polynomialF_apply, polynomialH_apply,
    map_add, map_neg]
  simp only [derivative_smul]
  simp only [smul_eq_C_mul, map_ofNat, map_neg]
  linear_combination 2 * X * hxx - 2 * X ^ 2 * hxd - 2 * C w * X * hx

/-- The first-order polynomial action with Cartan correction `w`, on the canonical `sl₂`. -/
noncomputable def polynomialAction (w : R) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Module.End R R[X] :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis R)
    (TauCeti.lie_slFinTwoBasis_zero_one R)
    (TauCeti.lie_slFinTwoBasis_two_zero R)
    (TauCeti.lie_slFinTwoBasis_two_one R)
    ((derivative : Module.End R R[X])) (polynomialF w) (polynomialH w)
    (lie_derivative_polynomialF w) (lie_polynomialH_derivative w)
    (lie_polynomialH_polynomialF w)

/-- The basis `(e,f,h)` acts by the three first-order polynomial formulas. -/
theorem polynomialAction_basis_apply (w : R) (i : Fin 3) (p : R[X]) :
    polynomialAction w (TauCeti.slFinTwoBasis R i) p =
      ![derivative p, -(X ^ 2 * derivative p) + w • (X * p),
        -(2 : R) • (X * derivative p) + w • p] i := by
  rw [polynomialAction, TauCeti.lieHomOfSl2Basis_apply]
  fin_cases i <;> simp [polynomialF_apply, polynomialH_apply]

/-- The raising matrix acts by the polynomial derivative. -/
@[simp]
theorem polynomialAction_e_apply (w : R) (p : R[X]) :
    polynomialAction w
      (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : R)) p = derivative p := by
  simpa using polynomialAction_basis_apply w (0 : Fin 3) p

/-- The lowering matrix acts by the quadratic vector field with Cartan correction. -/
@[simp]
theorem polynomialAction_f_apply (w : R) (p : R[X]) :
    polynomialAction w
      (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : R)) p =
      -(X ^ 2 * derivative p) + w • (X * p) := by
  simpa using polynomialAction_basis_apply w (1 : Fin 3) p

/-- The Cartan matrix acts by minus twice the Euler operator plus its weight. -/
@[simp]
theorem polynomialAction_h_apply (w : R) (p : R[X]) :
    polynomialAction w
      (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R)) p =
      -(2 : R) • (X * derivative p) + w • p := by
  simpa using polynomialAction_basis_apply w (2 : Fin 3) p

end TauCeti.Sl2
