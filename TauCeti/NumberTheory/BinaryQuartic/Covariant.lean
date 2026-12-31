/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Action
public import TauCeti.RingTheory.Derivation.Hessian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Cremona–Fisher covariants of a binary quartic

For a binary quartic `g = a x⁴ + b x³y + c x²y² + d xy³ + e y⁴` over a commutative ring, the
Cremona–Fisher covariants are the quartic

`g₄ = (3b² − 8ac)x⁴ + 4(bc − 6ad)x³y + 2(2c² − 24ae − 3bd)x²y² + 4(cd − 6be)xy³ + (3d² − 8ce)y⁴`

and the sextic

`g₆ = (b³ + 8a²d − 4abc)x⁶ + 2(16a²e + 2abd − 4ac² + b²c)x⁵y + 5(8abe + b²d − 4acd)x⁴y²
  + 20(b²e − ad²)x³y³ − 5(8ade + bd² − 4bce)x²y⁴ − 2(16ae² + 2bde − 4c²e + cd²)xy⁵
  − (d³ + 8be² − 4cde)y⁶`.

The Hessian `g_xx g_yy − g_xy²` of `g` is `−3 g₄`. Together with `g` and the
invariants `I`, `J` they satisfy the syzygy `27 g₆² = g₄³ − 48 I g² g₄ − 64 J g³`. On the curve
`z² = g(x, y)` this is the equation `Y² = X³ − 27 I X − 27 J` of the curve `E_{I,J}` at
`(X, Y) = (3 g₄/(4z²), 27 g₆/(8z³))`, which is how the covariants give the 2-covering map of the
curve onto its Jacobian.

The quartic covariant is again a binary quartic, `TauCeti.BinaryQuartic.g₄`, and the sextic
covariant is the binary form `TauCeti.BinaryQuartic.g₆` of degree six in `MvPolynomial (Fin 2) R`.
Both are covariants for row-vector substitution, `g₄(g((x, y)M)) = (det M)² g₄(g)((x, y)M)` and
`g₆(g((x, y)M)) = (det M)³ g₆(g)((x, y)M)`, for every matrix `M`. For the twisted action
`γ ⋆ g = (det γ)⁻² (γ · g)` this makes `g₄` equivariant, and `g₆` picks up the factor
`(det γ)⁻³`. All identities hold over every commutative ring.

Over a ring without zero divisors, a common zero of `g` and `g₆` in `ℙ¹` forces `Δ(g) = 0`:
moving the zero to `(1 : 0)`, `g₆(1, 0) = b³ + 8a²d − 4abc` becomes `b³`, so `(1 : 0)` is a
double root of the transformed quartic.

## Main definitions

* `TauCeti.BinaryQuartic.g₄`: the quartic covariant of a binary quartic.
* `TauCeti.BinaryQuartic.g₆`: the sextic covariant of a binary quartic, a binary form of degree
  six.

## Main results

* `TauCeti.BinaryQuartic.coeff_g₆`: the seven coefficients of the sextic covariant.
* `TauCeti.BinaryQuartic.g₄_subst`, `TauCeti.BinaryQuartic.g₆_subst`: covariance for every
  matrix substitution, with weights two and three.
* `TauCeti.BinaryQuartic.g₄_twistedSMul`, `TauCeti.BinaryQuartic.g₆_twistedSMul`: covariance for
  the twisted action.
* `TauCeti.BinaryQuartic.three_mul_toMvPolynomial_g₄`: the Hessian relation
  `3 g₄ = −(g_xx g_yy − g_xy²)`.
* `TauCeti.BinaryQuartic.syzygy`: the syzygy `27 g₆² = g₄³ − 48 I g² g₄ − 64 J g³`.
* `TauCeti.BinaryQuartic.eval_g₆_ne_zero`: without zero divisors, if `Δ(g) ≠ 0` then `g₆` does
  not vanish at the zeros of `g` in `ℙ¹`.
* `TauCeti.BinaryQuartic.g₆_ne_zero`: without zero divisors, if `Δ(g) ≠ 0` then `g₆ ≠ 0`.
* `TauCeti.BinaryQuartic.eq_of_seminvariants_eq`: without zero divisors and with `2` and `3`
  nonzero, a quartic with `g(1, 0) ≠ 0` is determined by its first two coefficients, the
  seminvariants `g₄(1, 0)` and `g₆(1, 0)`, and the invariant `I`.

## References

* J. E. Cremona, T. A. Fisher, *On the equivalence of binary quartics*, J. Symbolic Comput. 44
  (2009), 673–682, §1 and Lemma 5.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.BinaryQuartic

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The quartic covariant -/

/-- The **quartic covariant** of a binary quartic `g = (a, b, c, d, e)`,
`g₄ = (3b² − 8ac)x⁴ + 4(bc − 6ad)x³y + 2(2c² − 24ae − 3bd)x²y² + 4(cd − 6be)xy³ + (3d² − 8ce)y⁴`.
The Hessian of `g` is `−3 g₄` (`BinaryQuartic.three_mul_toMvPolynomial_g₄`). -/
def g₄ (f : BinaryQuartic R) : BinaryQuartic R :=
  ![3 * f 1 ^ 2 - 8 * f 0 * f 2,
    4 * (f 1 * f 2 - 6 * f 0 * f 3),
    2 * (2 * f 2 ^ 2 - 24 * f 0 * f 4 - 3 * f 1 * f 3),
    4 * (f 2 * f 3 - 6 * f 1 * f 4),
    3 * f 3 ^ 2 - 8 * f 2 * f 4]

/-- The five coefficients of the quartic covariant. -/
theorem g₄_def (f : BinaryQuartic R) :
    g₄ f =
      ![3 * f 1 ^ 2 - 8 * f 0 * f 2,
        4 * (f 1 * f 2 - 6 * f 0 * f 3),
        2 * (2 * f 2 ^ 2 - 24 * f 0 * f 4 - 3 * f 1 * f 3),
        4 * (f 2 * f 3 - 6 * f 1 * f 4),
        3 * f 3 ^ 2 - 8 * f 2 * f 4] :=
  (rfl)

/-- The seminvariant `g₄(1, 0) = 3b² − 8ac`, the leading coefficient of the quartic
covariant. -/
@[simp]
theorem eval_g₄_one_zero (f : BinaryQuartic R) :
    eval (g₄ f) 1 0 = 3 * f 1 ^ 2 - 8 * f 0 * f 2 := by
  simp [eval_def, g₄_def]

/-- The quartic covariant commutes with base change of the coefficients. -/
@[simp]
theorem g₄_comp (φ : R →+* S) (f : BinaryQuartic R) : g₄ (φ ∘ f) = φ ∘ g₄ f := by
  funext i
  fin_cases i <;> simp [g₄_def, map_ofNat]

/-- The quartic covariant is homogeneous of degree two in the coefficients. -/
@[simp]
theorem g₄_smul (r : R) (f : BinaryQuartic R) : g₄ (r • f) = r ^ 2 • g₄ f := by
  funext i
  fin_cases i <;> simp [g₄_def] <;> ring

/-- **Covariance of `g₄`**: for every matrix `M`, `g₄(g((x, y)M)) = (det M)² g₄(g)((x, y)M)`. -/
@[simp]
theorem g₄_subst (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuartic R) :
    g₄ (subst M f) = M.det ^ 2 • subst M (g₄ f) := by
  funext i
  fin_cases i <;> simp [g₄_def, subst_def, eval_def, det_fin_two] <;> ring

/-- Covariance of `g₄` for the ordinary `GL₂` action. -/
@[simp]
theorem g₄_smul_generalLinearGroup (γ : GL (Fin 2) R) (f : BinaryQuartic R) :
    g₄ (γ • f) = (GeneralLinearGroup.det γ : R) ^ 2 • γ • g₄ f := by
  rw [smul_eq_subst, g₄_subst, smul_eq_subst, GeneralLinearGroup.val_det_apply]

/-- **Covariance of `g₄` for the twisted action**: `g₄(γ ⋆ g) = γ ⋆ g₄(g)`, that is
`g₄(γ ⋆ g)(x, y) = (det γ)⁻² g₄(g)((x, y)γ)`. -/
@[simp]
theorem g₄_twistedSMul (γ : GL (Fin 2) R) (f : BinaryQuartic R) :
    g₄ (twistedSMul γ f) = twistedSMul γ (g₄ f) := by
  rw [twistedSMul_def, twistedSMul_def, g₄_smul, g₄_smul_generalLinearGroup, smul_smul,
    pow_two (_ ^ 2), mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]

/-- **The Hessian relation** `3 g₄ = −(g_xx g_yy − g_xy²)` between the quartic covariant and the
Hessian determinant of `g`, an identity of binary forms over every commutative ring. -/
theorem three_mul_toMvPolynomial_g₄ (f : BinaryQuartic R) :
    3 * toMvPolynomial (g₄ f) = -(hessian pderiv (toMvPolynomial f)).det := by
  simp only [det_fin_two, hessian_apply, toMvPolynomial_def, eval_def, g₄_def,
    Function.comp_apply, pow_succ, pow_zero, one_mul, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_C, pderiv_X_self, pderiv_X_of_ne one_ne_zero, pderiv_X_of_ne zero_ne_one, mul_zero,
    add_zero, zero_add, mul_one, cons_val_zero, cons_val_one, cons_val, map_sub, map_mul,
    map_ofNat]
  ring

/-! ### The sextic covariant -/

/-- The **sextic covariant** of a binary quartic `g = (a, b, c, d, e)`, the binary form
`g₆ = (b³ + 8a²d − 4abc)x⁶ + 2(16a²e + 2abd − 4ac² + b²c)x⁵y + 5(8abe + b²d − 4acd)x⁴y²
+ 20(b²e − ad²)x³y³ − 5(8ade + bd² − 4bce)x²y⁴ − 2(16ae² + 2bde − 4c²e + cd²)xy⁵
− (d³ + 8be² − 4cde)y⁶`
of degree six (`BinaryQuartic.g₆_isHomogeneous`), with `x = X 0` and `y = X 1`. -/
noncomputable def g₆ (f : BinaryQuartic R) : MvPolynomial (Fin 2) R :=
  C (f 1 ^ 3 + 8 * f 0 ^ 2 * f 3 - 4 * f 0 * f 1 * f 2) * X 0 ^ 6 +
    C (2 * (16 * f 0 ^ 2 * f 4 + 2 * f 0 * f 1 * f 3 - 4 * f 0 * f 2 ^ 2 + f 1 ^ 2 * f 2)) *
      X 0 ^ 5 * X 1 +
    C (5 * (8 * f 0 * f 1 * f 4 + f 1 ^ 2 * f 3 - 4 * f 0 * f 2 * f 3)) * X 0 ^ 4 * X 1 ^ 2 +
    C (20 * (f 1 ^ 2 * f 4 - f 0 * f 3 ^ 2)) * X 0 ^ 3 * X 1 ^ 3 -
    C (5 * (8 * f 0 * f 3 * f 4 + f 1 * f 3 ^ 2 - 4 * f 1 * f 2 * f 4)) * X 0 ^ 2 * X 1 ^ 4 -
    C (2 * (16 * f 0 * f 4 ^ 2 + 2 * f 1 * f 3 * f 4 - 4 * f 2 ^ 2 * f 4 + f 2 * f 3 ^ 2)) *
      X 0 * X 1 ^ 5 -
    C (f 3 ^ 3 + 8 * f 1 * f 4 ^ 2 - 4 * f 2 * f 3 * f 4) * X 1 ^ 6

/-- The seven coefficients of the sextic covariant. -/
theorem g₆_def (f : BinaryQuartic R) :
    g₆ f =
      C (f 1 ^ 3 + 8 * f 0 ^ 2 * f 3 - 4 * f 0 * f 1 * f 2) * X 0 ^ 6 +
        C (2 * (16 * f 0 ^ 2 * f 4 + 2 * f 0 * f 1 * f 3 - 4 * f 0 * f 2 ^ 2 + f 1 ^ 2 * f 2)) *
          X 0 ^ 5 * X 1 +
        C (5 * (8 * f 0 * f 1 * f 4 + f 1 ^ 2 * f 3 - 4 * f 0 * f 2 * f 3)) * X 0 ^ 4 * X 1 ^ 2 +
        C (20 * (f 1 ^ 2 * f 4 - f 0 * f 3 ^ 2)) * X 0 ^ 3 * X 1 ^ 3 -
        C (5 * (8 * f 0 * f 3 * f 4 + f 1 * f 3 ^ 2 - 4 * f 1 * f 2 * f 4)) * X 0 ^ 2 * X 1 ^ 4 -
        C (2 * (16 * f 0 * f 4 ^ 2 + 2 * f 1 * f 3 * f 4 - 4 * f 2 ^ 2 * f 4 + f 2 * f 3 ^ 2)) *
          X 0 * X 1 ^ 5 -
        C (f 3 ^ 3 + 8 * f 1 * f 4 ^ 2 - 4 * f 2 * f 3 * f 4) * X 1 ^ 6 :=
  (rfl)

/-- The coefficient of `x^(6-i) y^i` in the sextic covariant. -/
@[simp]
theorem coeff_g₆ (f : BinaryQuartic R) (i : Fin 7) :
    (g₆ f).coeff (Finsupp.single 0 6 - Finsupp.single 0 i.val + Finsupp.single 1 i.val) =
      ![f 1 ^ 3 + 8 * f 0 ^ 2 * f 3 - 4 * f 0 * f 1 * f 2,
        2 * (16 * f 0 ^ 2 * f 4 + 2 * f 0 * f 1 * f 3 - 4 * f 0 * f 2 ^ 2 + f 1 ^ 2 * f 2),
        5 * (8 * f 0 * f 1 * f 4 + f 1 ^ 2 * f 3 - 4 * f 0 * f 2 * f 3),
        20 * (f 1 ^ 2 * f 4 - f 0 * f 3 ^ 2),
        -(5 * (8 * f 0 * f 3 * f 4 + f 1 * f 3 ^ 2 - 4 * f 1 * f 2 * f 4)),
        -(2 * (16 * f 0 * f 4 ^ 2 + 2 * f 1 * f 3 * f 4 - 4 * f 2 ^ 2 * f 4 + f 2 * f 3 ^ 2)),
        -(f 3 ^ 3 + 8 * f 1 * f 4 ^ 2 - 4 * f 2 * f 3 * f 4)] i := by
  simp only [g₆_def, X_pow_eq_monomial]
  simp only [X, C_mul_monomial, monomial_mul_monomial]
  fin_cases i <;> simp [coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]

/-- The sextic covariant evaluated at a point `x = (x₀, x₁)`. -/
theorem eval_g₆ (f : BinaryQuartic R) (x : Fin 2 → R) :
    MvPolynomial.eval x (g₆ f) =
      (f 1 ^ 3 + 8 * f 0 ^ 2 * f 3 - 4 * f 0 * f 1 * f 2) * x 0 ^ 6 +
        2 * (16 * f 0 ^ 2 * f 4 + 2 * f 0 * f 1 * f 3 - 4 * f 0 * f 2 ^ 2 + f 1 ^ 2 * f 2) *
          x 0 ^ 5 * x 1 +
        5 * (8 * f 0 * f 1 * f 4 + f 1 ^ 2 * f 3 - 4 * f 0 * f 2 * f 3) * x 0 ^ 4 * x 1 ^ 2 +
        20 * (f 1 ^ 2 * f 4 - f 0 * f 3 ^ 2) * x 0 ^ 3 * x 1 ^ 3 -
        5 * (8 * f 0 * f 3 * f 4 + f 1 * f 3 ^ 2 - 4 * f 1 * f 2 * f 4) * x 0 ^ 2 * x 1 ^ 4 -
        2 * (16 * f 0 * f 4 ^ 2 + 2 * f 1 * f 3 * f 4 - 4 * f 2 ^ 2 * f 4 + f 2 * f 3 ^ 2) *
          x 0 * x 1 ^ 5 -
        (f 3 ^ 3 + 8 * f 1 * f 4 ^ 2 - 4 * f 2 * f 3 * f 4) * x 1 ^ 6 := by
  simp [g₆_def]

/-- The seminvariant `g₆(1, 0) = b³ + 8a²d − 4abc`, the leading coefficient of the sextic
covariant. -/
@[simp]
theorem eval_g₆_one_zero (f : BinaryQuartic R) :
    MvPolynomial.eval ![1, 0] (g₆ f) = f 1 ^ 3 + 8 * f 0 ^ 2 * f 3 - 4 * f 0 * f 1 * f 2 := by
  simp [eval_g₆]

/-- The sextic covariant is a binary form of degree six. -/
theorem g₆_isHomogeneous (f : BinaryQuartic R) : (g₆ f).IsHomogeneous 6 := by
  rw [g₆_def]
  refine ((((((isHomogeneous_C_mul_X_pow _ _ _).add ?_).add ?_).add ?_).sub ?_).sub ?_).sub
    (isHomogeneous_C_mul_X_pow _ _ _)
  · exact (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X _ _)
  · exact (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
  · exact (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
  · exact (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
  · exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X_pow _ _)

/-- The sextic covariant commutes with base change of the coefficients. -/
@[simp]
theorem g₆_comp (φ : R →+* S) (f : BinaryQuartic R) : g₆ (φ ∘ f) = map φ (g₆ f) := by
  simp [g₆_def, map_ofNat]

/-- The sextic covariant is homogeneous of degree three in the coefficients. -/
@[simp]
theorem g₆_smul (r : R) (f : BinaryQuartic R) : g₆ (r • f) = r ^ 3 • g₆ f := by
  simp only [g₆_def, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_add, map_sub, map_mul,
    map_pow, map_ofNat]
  ring

/-- **Covariance of `g₆`**: for every matrix `M`, `g₆(g((x, y)M)) = (det M)³ g₆(g)((x, y)M)`. -/
@[simp]
theorem g₆_subst (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuartic R) :
    g₆ (subst M f) = M.det ^ 3 • polynomialAction M (g₆ f) := by
  simp only [g₆_def, subst_def, eval_def, det_fin_two, smul_eq_C_mul, map_add, map_sub, map_mul,
    map_pow, map_ofNat, polynomialAction_X, Fin.sum_univ_two, algHom_C, algebraMap_eq,
    cons_val_zero, cons_val_one, cons_val]
  ring

/-- Covariance of `g₆` for the ordinary `GL₂` action. -/
@[simp]
theorem g₆_smul_generalLinearGroup (γ : GL (Fin 2) R) (f : BinaryQuartic R) :
    g₆ (γ • f) =
      (GeneralLinearGroup.det γ : R) ^ 3 • polynomialAction (γ : Matrix _ _ R) (g₆ f) := by
  rw [smul_eq_subst, g₆_subst, GeneralLinearGroup.val_det_apply]

/-- **Covariance of `g₆` for the twisted action**: `g₆(γ ⋆ g)(x, y) = (det γ)⁻³ g₆(g)((x, y)γ)`. -/
@[simp]
theorem g₆_twistedSMul (γ : GL (Fin 2) R) (f : BinaryQuartic R) :
    g₆ (twistedSMul γ f) =
      (((GeneralLinearGroup.det γ)⁻¹ : Rˣ) : R) ^ 3 •
        polynomialAction (γ : Matrix _ _ R) (g₆ f) := by
  rw [twistedSMul_def, g₆_smul, g₆_smul_generalLinearGroup, smul_smul, pow_right_comm,
    pow_two, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]

/-! ### The syzygy -/

/-- **The syzygy** `27 g₆² = g₄³ − 48 I g² g₄ − 64 J g³` between a binary quartic `g`, its
covariants and its invariants, an identity of binary forms of degree twelve over every
commutative ring. -/
theorem syzygy (f : BinaryQuartic R) :
    27 * g₆ f ^ 2 =
      toMvPolynomial (g₄ f) ^ 3 - 48 * C (invI f) * toMvPolynomial f ^ 2 * toMvPolynomial (g₄ f) -
        64 * C (invJ f) * toMvPolynomial f ^ 3 := by
  simp only [g₆_def, g₄_def, toMvPolynomial_def, eval_def, invI_def, invJ_def,
    Function.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat, cons_val_zero,
    cons_val_one, cons_val]
  ring

/-- The syzygy `27 g₆(x, y)² = g₄(x, y)³ − 48 I g(x, y)² g₄(x, y) − 64 J g(x, y)³` at a point. -/
theorem syzygy_eval (f : BinaryQuartic R) (x y : R) :
    27 * MvPolynomial.eval ![x, y] (g₆ f) ^ 2 =
      eval (g₄ f) x y ^ 3 - 48 * invI f * eval f x y ^ 2 * eval (g₄ f) x y -
        64 * invJ f * eval f x y ^ 3 := by
  simpa using congrArg (MvPolynomial.eval ![x, y]) (syzygy f)

/-! ### Determination by the seminvariants -/

/-- Over a ring without zero divisors in which `2` and `3` are nonzero, a binary quartic with
nonzero leading coefficient `a` is determined by `a`, `b`, the seminvariants `3b² - 8ac` and
`b³ + 8a²d - 4abc`, and the invariant `I`. -/
theorem eq_of_seminvariants_eq [NoZeroDivisors R] [NeZero (2 : R)] [NeZero (3 : R)]
    {f g : BinaryQuartic R} (hf : f 0 ≠ 0) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h4 : g₄ f 0 = g₄ g 0)
    (h6 : MvPolynomial.eval ![1, 0] (g₆ f) = MvPolynomial.eval ![1, 0] (g₆ g))
    (hI : invI f = invI g) : f = g := by
  have : Nontrivial R := ⟨_, _, hf⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have h8 : (8 : R) ≠ 0 := by rw [show (8 : R) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have h12 : (12 : R) ≠ 0 := by
    rw [show (12 : R) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) three_ne_zero
  simp only [g₄_def, cons_val_zero, ← h0, ← h1] at h4
  have hc : f 2 = g 2 := mul_left_cancel₀ (mul_ne_zero h8 hf) (by linear_combination -h4)
  rw [eval_g₆_one_zero, eval_g₆_one_zero, ← h0, ← h1, ← hc] at h6
  have hd : f 3 = g 3 :=
    mul_left_cancel₀ (mul_ne_zero h8 (pow_ne_zero 2 hf)) (by linear_combination h6)
  rw [invI_def, invI_def, ← h0, ← h1, ← hc, ← hd] at hI
  have he : f 4 = g 4 := mul_left_cancel₀ (mul_ne_zero h12 hf) (by linear_combination hI)
  funext i
  fin_cases i
  exacts [h0, h1, hc, hd, he]

/-! ### Common zeros of `g` and `g₆` -/

/-- Over a ring without zero divisors, `g₆` does not vanish at a zero of `g` in `ℙ¹` when
`Δ(g) ≠ 0`. -/
theorem eval_g₆_ne_zero [NoZeroDivisors R] {f : BinaryQuartic R} (hf : f.disc ≠ 0) {x y : R}
    (hxy : x ≠ 0 ∨ y ≠ 0) (h : eval f x y = 0) : MvPolynomial.eval ![x, y] (g₆ f) ≠ 0 := by
  intro h₆
  -- A matrix with first row `(x, y)` and nonzero determinant.
  obtain ⟨M, hM0, hM1, hdet⟩ : ∃ M : Matrix (Fin 2) (Fin 2) R, M 0 0 = x ∧ M 0 1 = y ∧
      M.det ≠ 0 := by
    rcases hxy with hx | hy
    · exact ⟨!![x, y; 0, 1], rfl, rfl, by simpa [det_fin_two] using hx⟩
    · exact ⟨!![x, y; 1, 0], rfl, rfl, by simpa [det_fin_two] using hy⟩
  set f' := subst M f
  have h0 : f' 0 = 0 := by simpa [f', subst_def, hM0, hM1] using h
  have h1 : f' 1 = 0 := by
    have h₆' : MvPolynomial.eval ![1, 0] (g₆ f') = 0 := by
      have hv : Mᵀ *ᵥ ![1, 0] = ![x, y] := by
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, hM0, hM1]
      simp only [f', g₆_subst, smul_eval, eval_polynomialAction, hv, h₆, mul_zero]
    simpa [h0] using h₆'
  have hdisc : f'.disc = 0 := by simp [disc_def, h0, h1]
  rw [disc_subst] at hdisc
  exact hf ((mul_eq_zero.mp hdisc).resolve_left (pow_ne_zero _ hdet))

/-- Over a ring without zero divisors, the sextic covariant of a binary quartic of nonzero
discriminant is a nonzero form. -/
theorem g₆_ne_zero [NoZeroDivisors R] {f : BinaryQuartic R} (hf : f.disc ≠ 0) : g₆ f ≠ 0 := by
  have : Nontrivial R := ⟨_, _, hf⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let L := AlgebraicClosure (FractionRing R)
  let φ : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))
  have hfL : disc (φ ∘ f) ≠ 0 := by rwa [disc_comp, map_ne_zero_iff φ hφ]
  -- Over the algebraically closed field `L` the form has a zero in `ℙ¹`, where `g₆` is nonzero.
  obtain ⟨x, y, hxy, h⟩ : ∃ x y : L, (x ≠ 0 ∨ y ≠ 0) ∧ eval (φ ∘ f) x y = 0 := by
    by_cases h0 : (φ ∘ f) 0 = 0
    · exact ⟨1, 0, .inl one_ne_zero, by simpa [eval_def] using h0⟩
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (dehomogenize (φ ∘ f))
        (Polynomial.degree_ne_of_natDegree_ne
          (by rw [natDegree_dehomogenize_eq_four h0]; exact four_ne_zero))
      exact ⟨x, 1, .inr one_ne_zero, by rwa [Polynomial.IsRoot, eval_dehomogenize] at hx⟩
  intro h6
  exact eval_g₆_ne_zero hfL hxy h (by rw [g₆_comp, h6, map_zero, map_zero])

end TauCeti.BinaryQuartic
