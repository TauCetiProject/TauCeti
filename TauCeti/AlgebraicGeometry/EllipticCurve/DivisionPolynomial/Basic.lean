/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula

/-!
# Identities among the division polynomials

Two identities the Nagell–Lutz route needs and Mathlib lacks — one univariate, one bivariate —
and the consumer the univariate one exists for, followed by three evaluations of `Ψ₃` that
reduce a Weierstrass curve to Tate normal form, Mathlib's projective doubling formula `dblXYZ`
at `[x : y : 1]` written through `ψ₂` and `Ψ₃`, and the transformation of `Ψ₂Sq` and `Ψ₃` under a
change of variables.

Mathlib gives the univariate polynomials `Φₙ` in two registers. `Φ_three` and `Φ_four` are stated
through the division polynomials `Ψ₃`, `preΨ₄` and `Ψ₂Sq`; `Φ_two` is stated through the
`b`-invariants, as `X ^ 4 - C b₄ * X ^ 2 - C (2 * b₆) * X - C b₈`. This file supplies the `n = 2`
member of the first register, which Mathlib does not have, together with the one evaluation
identity that the same Nagell–Lutz route needs and Mathlib likewise lacks: what `ψ₂` reduces to on
a curve in characteristic-≠-2 normal form.

## Main results

* `WeierstrassCurve.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃`: `Φ₂ = X · Ψ₂Sq - Ψ₃`.
* `WeierstrassCurve.eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff`: its consumer — the factorisation
  `Ψ₃(x) = (x - x') · Ψ₂Sq(x)` holds exactly when the cleared doubling relation
  `x' · ΨSq₂(x) = Φ₂(x)` does.
* `WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF`: `ψ₂(x, y) = 2y` whenever `a₁ = a₃ = 0`. The
  two-division polynomial is `2y + a₁x + a₃`, so Mathlib's `IsCharNeTwoNF` collapses it.
* `WeierstrassCurve.Ψ₂Sq_of_isCharNeTwoNF` and `WeierstrassCurve.eval_Ψ₂Sq_of_isCharNeTwoNF`:
  `Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` whenever `a₁ = a₃ = 0`.
* `WeierstrassCurve.eval_Ψ₃`: `Ψ₃(x) = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈`, the value of `Ψ₃` at a
  point through the `b`-invariants.
* `WeierstrassCurve.variableChange_b₈_eq_eval_Ψ₃`: after a change of variables `C`, the invariant
  `b₈` is `u⁻⁸ Ψ₃(r)`.
* `WeierstrassCurve.a₂_mul_ψ₂_sq_eq_eval_Ψ₃`: if `(x, y)` lies on `W` and
  `sψ₂ = a₄ + 2a₂x - a₁y + 3x²`, where `ψ₂ = 2y + a₁x + a₃`, then
  `(a₂ - sa₁ + 3x - s²) ψ₂² = Ψ₃(x)`. The factor `a₂ - sa₁ + 3x - s²` is the coefficient `a₂` of
  `W` after the change of variables `(1, x, s, y)`.
* `WeierstrassCurve.Projective.dblXYZ_some`: the cleared form of the same computation in projective
  coordinates. If `(x, y)` lies on `W`, Mathlib's doubling formula at `[x : y : 1]` is
  `ψ₂³ • [x : -y - a₁x - a₃ : 1] - Ψ₃(x) • [ψ₂ : W_X - a₁ψ₂ : 0]`, where `W_X` is the partial
  derivative of the Weierstrass equation in `x`. So, when `ψ₂` is a unit, twice `(x, y)` is
  `-(x, y)` exactly when `Ψ₃(x) = 0`.
* `WeierstrassCurve.eval_variableChange_Ψ₂Sq`: after a change of variables `C`, the polynomial
  `Ψ₂Sq` becomes `u⁻⁶ Ψ₂Sq(u²x + r)`.
* `WeierstrassCurve.eval_variableChange_Ψ₃`: after a change of variables `C`, the polynomial
  `Ψ₃` becomes `u⁻⁸ Ψ₃(u²x + r)`.
* `WeierstrassCurve.mem_rootSet_Ψ₃_of_smul_eq`: over a domain, a change of variables `C` fixing
  `W` maps each root `x` of `Ψ₃` to the root `u⁻²(x - r)`.
* `WeierstrassCurve.eval_baseChange_Ψ₂Sq`: the value of `Ψ₂Sq` at the image of `x` under base
  change is the image of `Ψ₂Sq(x)`.

Everything here except `mem_rootSet_Ψ₃_of_smul_eq`, which needs a domain to speak of roots,
holds over an arbitrary commutative ring, with no ellipticity and no division. Of
the first three, the first has no hypothesis at all; the second is an equivalence of equations
between ring elements; the third's hypothesis is Mathlib's `IsCharNeTwoNF` instance, which is a
condition on the curve's coefficients rather than on a point. The first two are statements about
univariate polynomials and mention no point at all; the third evaluates the bivariate `ψ₂`, but at
an arbitrary `(x, y)` — it does not ask that the pair lie on the curve.

The next three evaluate `Ψ₃` and `ψ₂` at a point and are what reduces a Weierstrass curve to Tate
normal form (`TauCeti/AlgebraicGeometry/EllipticCurve/TateNormalForm.lean`): once the point is
moved to `(0, 0)` with horizontal tangent, `b₈ = a₂a₃²`, so the normalisation `a₂ = a₃` is read off
`Ψ₃`. Of these three, only `a₂_mul_ψ₂_sq_eq_eval_Ψ₃` asks that the point lie on the curve.

`Projective.dblXYZ_some` is not part of that route. It is the projective doubling formula at an
affine point of the curve, and it is what identifies the sections of the projective model killed
by `3` over an arbitrary base ring
(`TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/MulBy/ThreeTorsion.lean`).

The change-of-variables formula for `Ψ₂Sq` is what the real period of a Weierstrass curve over `ℝ`,
an integral of `Ψ₂Sq(x)^(-1/2)`, needs in order to scale by `|u|` under a change of variables
(`TauCeti/AlgebraicGeometry/EllipticCurve/RealPeriod/Basic.lean`). The one for `Ψ₃` transports the
condition that a point has order `3` along a change of variables
(`TauCeti/AlgebraicGeometry/EllipticCurve/LevelThreeNormalForm.lean`), and shows that the
automorphisms of a curve permute the roots of `Ψ₃` (`mem_rootSet_Ψ₃_of_smul_eq`, used by
`WeierstrassCurve.autGroupToPermRootSetΨ₃` in `TauCeti/AlgebraicGeometry/EllipticCurve/Aut.lean`).
The base-change evaluation of `Ψ₂Sq` computes, over the base, its value at a coordinate defined
there (`DivisionPolynomial/Torsion/Discriminant.lean`, `QuadraticTwist/MarkedPoint.lean`).

Declarations here are stated in the root `WeierstrassCurve` namespace, not under `TauCeti`,
because they extend Mathlib's own division-polynomial API and mention nothing of this
repository's, so that dot notation such as `W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃` elaborates.

## Use in Nagell–Lutz

The discriminant half of the Nagell–Lutz theorem is its `κ² ∣ 4Δ` form,
`evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ` in `DivisionPolynomial/Torsion/Discriminant.lean`. The
`Φ 2` identity is the step that turns the doubling formula for the `x`-coordinate into the
factorisation `Ψ₃(x) = (x - x')·Ψ₂Sq(x)` that argument runs on, and
`evalEval_ψ₂_of_isCharNeTwoNF` is what turns `ψ₂` into `2y` once the model is short
(`DivisionPolynomial/ShortNagellLutz.lean`). The rest of that route is the point-level doubling
formula in `DivisionPolynomial/Descent.lean` and the integrality theorem
`isInteger_or_order_two_of_torsion`. Nothing in this file assumes them: every declaration here is
an identity among polynomials, their evaluations, or Mathlib's projective formulas.

## Provenance

The `Φ 2` identity and the factorisation of `Ψ₃` are ported from AINTLIB
(`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at `dev/modular-curves @ 9fec8eba7652`, from its
`projects/NagellLutz`. The other declarations of this file are not from that source.

The `Φ 2` identity is **unnamed** in the source. It appears only as the inner `show` of the
`eval`-level wrapper `Phi2_eval_eq`, in two files and with byte-identical proofs:
`LutzNagell/LutzNagellTheorem/PIDMain.lean:305` and
`LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean:89`. Naming it at polynomial level is the
adaptation; the proof follows the source's.

The factorisation is also unnamed there: it is the anonymous
`have hPsi3_eq : eval x Ψ₃ = (x - x') * eval x Ψ₂Sq := by linarith` inside
`kappa_sq_dvd_four_Psi3` (`GeneralDiscriminant.lean:153`), stated over `ℚ` after both `eval`-level
wrappers have fired. `PIDMain.lean:390` carries a variant of the same step with `κ₀ ^ 2` already
substituted for `Ψ₂Sq(x)`. Here it is stated over any commutative ring, since nothing in it needs a
field, and as an equivalence with the doubling relation rather than reconstructing that relation.

The source's two `eval`-level wrappers themselves are deliberately not ported. `Phi2_eval_eq` is
the `Φ 2` identity followed by `eval_sub, eval_mul, eval_X`, and `PsiSq_two_eval_eq` is Mathlib's
`ΨSq_two` under `eval`; neither earns a declaration once the polynomial identity has one.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- **`Φ 2` through the division polynomials**: `Φ₂ = X · Ψ₂Sq - Ψ₃`.

The index-`2` companion to Mathlib's `Φ_three` and `Φ_four`, which are stated in the division
polynomials where `Φ_two` is stated in the `b`-invariants. It is the shape the `x`-coordinate of a
doubled point is read in, that coordinate being `Φ₂/ΨSq₂`. -/
theorem Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃ : W.Φ 2 = X * W.Ψ₂Sq - W.Ψ₃ := by
  -- `Φ n = X * ΨSq n - preΨ (n + 1) * preΨ (n - 1) * (if Even n then 1 else Ψ₂Sq)`; at `n = 2` the
  -- three division polynomials involved are `ΨSq 2 = Ψ₂Sq`, `preΨ 3 = Ψ₃` and `preΨ 1 = 1`.
  rw [WeierstrassCurve.Φ, ΨSq_two]
  simp only [Int.reduceAdd, preΨ_three, Int.reduceSub, preΨ_one, mul_one, even_two, ↓reduceIte]

/-- **`Ψ₃` factorises through the doubling formula**: `Ψ₃(x) = (x - x') · Ψ₂Sq(x)` if and only if
`x'` and `x` satisfy the `x`-coordinate doubling relation in its cleared form
`x' · ΨSq₂(x) = Φ₂(x)`.

The doubling relation is an equation between ring elements rather than the quotient
`x' = Φ₂(x)/ΨSq₂(x)`, so this holds over an arbitrary commutative ring, with no division and no
hypothesis that `ΨSq₂(x)` is a non-zero-divisor. -/
theorem eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff {x x' : R} :
    (W.Ψ₃).eval x = (x - x') * (W.Ψ₂Sq).eval x ↔ x' * (W.ΨSq 2).eval x = (W.Φ 2).eval x := by
  rw [ΨSq_two, W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃, eval_sub, eval_mul, eval_X]
  constructor <;> intro h <;> linear_combination h

/-- **In characteristic-≠-2 normal form, `ψ₂` is `2y`.** The two-division polynomial is
`2y + a₁x + a₃`, so `a₁ = a₃ = 0` collapses it — and that collapse is what turns the long model's
order-two exception into the classical `y = 0`.

No `a₂ = 0` is needed, so this applies to every model `y² = x³ + a₂x² + a₄x + a₆`; short models
are covered through Mathlib's `isCharNeTwoNF_of_isShortNF`. -/
@[simp] lemma evalEval_ψ₂_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : R) :
    W.ψ₂.evalEval x y = 2 * y := by
  simp [WeierstrassCurve.ψ₂, Affine.polynomialY, evalEval]

/-- **In characteristic-≠-2 normal form, `Ψ₂Sq` is four times the cubic**:
`Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` whenever `a₁ = a₃ = 0`, since then `b₂ = 4a₂`, `b₄ = 2a₄` and
`b₆ = 4a₆`. -/
theorem Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] :
    W.Ψ₂Sq = C 4 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [Ψ₂Sq, b₂_of_isCharNeTwoNF, b₄_of_isCharNeTwoNF, b₆_of_isCharNeTwoNF]
  simp only [map_mul, map_ofNat]
  ring

/-- `Ψ₂Sq(x) = 4 (x³ + a₂x² + a₄x + a₆)` for a model in characteristic-≠-2 normal form. -/
@[simp] theorem eval_Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x : R) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp [W.Ψ₂Sq_of_isCharNeTwoNF]

/-- The `3`-division polynomial `Ψ₃ = 3X⁴ + b₂X³ + 3b₄X² + 3b₆X + b₈` at a point. -/
theorem eval_Ψ₃ (x : R) :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp [Ψ₃]

/-- After a change of variables `C`, the invariant `b₈` is `u⁻⁸ Ψ₃(r)`. -/
theorem variableChange_b₈_eq_eval_Ψ₃ (C : VariableChange R) :
    (C • W).b₈ = C.u⁻¹ ^ 8 * W.Ψ₃.eval C.r := by
  rw [variableChange_b₈, eval_Ψ₃]
  ring

/-- If `(x, y)` lies on `W` and `sψ₂ = a₄ + 2a₂x - a₁y + 3x²`, where `ψ₂ = 2y + a₁x + a₃`, then
`(a₂ - sa₁ + 3x - s²) ψ₂² = Ψ₃(x)`. The factor `a₂ - sa₁ + 3x - s²` is the coefficient `a₂` of `W`
after the change of variables `(u, r, s, t) = (1, x, s, y)`, and the hypothesis on `s` says that
this change of variables makes `a₄` vanish. -/
theorem a₂_mul_ψ₂_sq_eq_eval_Ψ₃ {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y)
    {s : R} (hs : s * (2 * y + W.a₁ * x + W.a₃) = W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) :
    (W.a₂ - s * W.a₁ + 3 * x - s ^ 2) * (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.Ψ₃.eval x := by
  rw [Affine.equation_iff] at h
  rw [eval_Ψ₃, b₂, b₄, b₆, b₈]
  linear_combination (-W.a₁ * (2 * y + W.a₁ * x + W.a₃) - (s * (2 * y + W.a₁ * x + W.a₃) +
    (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2))) * hs + (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * h

/-- **The projective doubling formula at an affine point, through `Ψ₃`.** If `(x, y)` lies on
`W`, then Mathlib's doubling formula `dblXYZ` at the point representative `[x : y : 1]` is

`ψ₂³ • [x : -y - a₁x - a₃ : 1] - Ψ₃(x) • [ψ₂ : W_X - a₁ψ₂ : 0]`,

where `ψ₂ = 2y + a₁x + a₃` and `W_X = a₁y - (3x² + 2a₂x + a₄)` are the two partial derivatives of
the Weierstrass equation at `(x, y)`. The first term is `ψ₂³` times the representative of
`-(x, y)`. -/
theorem Projective.dblXYZ_some {W : WeierstrassCurve R} {x y : R} (h : W.toAffine.Equation x y) :
    W.toProjective.dblXYZ ![x, y, 1] =
      W.ψ₂.evalEval x y ^ 3 • ![x, W.toAffine.negY x y, 1] +
        (-W.Ψ₃.eval x) • ![W.ψ₂.evalEval x y,
          W.toAffine.polynomialX.evalEval x y - W.a₁ * W.ψ₂.evalEval x y, 0] := by
  have hE : W.toProjective.Equation ![x, y, 1] := (Projective.equation_some _ _).mpr h
  have hX := Projective.dblX_eq' hE
  have hY := Projective.negDblY_eq' hE
  have h' := (Affine.equation_iff' x y).mp h
  simp only [Projective.eval_polynomialX, Projective.negY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hX hY
  simp only [ψ₂, Affine.evalEval_polynomialY, Affine.evalEval_polynomialX, eval_Ψ₃, b₂, b₄, b₆, b₈]
  -- `(-(a₁² + 4a₂) - 12x) · h'` exhibits `W_X² - a₁W_Xψ₂ - a₂ψ₂² - 3xψ₂²` as `-Ψ₃(x)` on the
  -- curve, and `dblX_eq'`, `negDblY_eq'` give the coordinates of `dblXYZ` through that combination
  ext i
  fin_cases i
  · simp [Projective.dblXYZ]
    linear_combination hX + (2 * y + W.a₁ * x + W.a₃) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblY, Projective.dblZ, Projective.negY]
    linear_combination -hY - W.a₁ * hX + (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) -
      W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * ((-(W.a₁ ^ 2 + 4 * W.a₂) - 12 * x) * h')
  · simp [Projective.dblXYZ, Projective.dblZ, Projective.negY]
    ring

/-- After a change of variables `C`, the polynomial `Ψ₂Sq`, which agrees with `(2y + a₁x + a₃)²`
on the curve, transforms as `Ψ₂Sq'(x) = u⁻⁶ Ψ₂Sq(u²x + r)`. -/
theorem eval_variableChange_Ψ₂Sq (C : VariableChange R) (x : R) :
    (C • W).Ψ₂Sq.eval x = C.u⁻¹ ^ 6 * W.Ψ₂Sq.eval (C.u ^ 2 * x + C.r) := by
  -- write `x` as `u⁻² (u² x)`, after which both sides are the same polynomial in `u² x`
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_C, eval_X, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, ← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- After a change of variables `C`, the `3`-division polynomial transforms as
`Ψ₃'(x) = u⁻⁸ Ψ₃(u²x + r)`. -/
theorem eval_variableChange_Ψ₃ (C : VariableChange R) (x : R) :
    (C • W).Ψ₃.eval x = C.u⁻¹ ^ 8 * W.Ψ₃.eval (C.u ^ 2 * x + C.r) := by
  -- write `x` as `u⁻² (u² x)`, after which both sides are the same polynomial in `u² x`
  conv_lhs => rw [← (C.u ^ 2).inv_mul_cancel_left x]
  simp only [eval_Ψ₃, variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_b₈,
    ← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- **A change of variables fixing `W` permutes the roots of `Ψ₃`.** Over a domain, if
`C • W = W` then `C` maps each root `x` of the `3`-division polynomial of `W` to the root
`u⁻²(x - r)`: apply `eval_variableChange_Ψ₃` to `C⁻¹`, which also fixes `W`. -/
theorem mem_rootSet_Ψ₃_of_smul_eq [IsDomain R] {C : VariableChange R} (hC : C • W = W) {x : R}
    (hx : x ∈ W.Ψ₃.rootSet R) : ((C.u⁻¹ : Rˣ) : R) ^ 2 * (x - C.r) ∈ W.Ψ₃.rootSet R := by
  rw [mem_rootSet, coe_aeval_eq_eval] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h := W.eval_variableChange_Ψ₃ C⁻¹ x
  rw [inv_smul_eq_iff.mpr hC.symm, hx.2] at h
  have hx' : ((C⁻¹.u : Rˣ) : R) ^ 2 * x + C⁻¹.r = ((C.u⁻¹ : Rˣ) : R) ^ 2 * (x - C.r) := by
    simp only [VariableChange.inv_def]
    ring
  rw [hx'] at h
  exact (IsUnit.mul_right_eq_zero (by simp)).mp h.symm

/-- The value of `Ψ₂Sq` at the image of `x` commutes with base change. -/
@[simp]
theorem eval_baseChange_Ψ₂Sq (A : Type*) [CommRing A] [Algebra R A] (x : R) :
    (W.baseChange A).Ψ₂Sq.eval (algebraMap R A x) = algebraMap R A (W.Ψ₂Sq.eval x) := by
  rw [baseChange, map_Ψ₂Sq, eval_map, eval₂_at_apply]

end WeierstrassCurve
