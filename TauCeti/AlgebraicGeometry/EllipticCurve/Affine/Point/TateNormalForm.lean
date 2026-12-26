/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Multiples
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Pointed curves in Tate normal form

Over a field `F`, let `(W, P)` be a Weierstrass curve with a marked point `P` such that
`2 • P ≠ 0` and `3 • P ≠ 0`. Then `P = (x, y)` is affine, the `2`-division polynomial `ψ₂` does
not vanish at `(x, y)` and the `3`-division polynomial `Ψ₃` does not vanish at `x`, so a change of
variables carries `(W, P)` to the Tate normal form `Y² + aXY + bY = X³ + bX²` with the point
`(0, 0)` (`WeierstrassCurve.toTateNormalForm`). The coefficients are

`a = Ψ₃(x) ψ₂(x, y)⁻³ (a₁ + 2 s)`  and  `b = Ψ₃(x)³ ψ₂(x, y)⁻⁸`,

where `s = (a₄ + 2 a₂ x - a₁ y + 3 x²) / ψ₂(x, y)` is the slope of the tangent line at `(x, y)`
(`TauCeti.PointedWeierstrassCurve.tateNormalFormCoeffs`). Two pointed Tate normal forms are
isomorphic only when they are equal, so these coefficients are invariants of the isomorphism class
of `(W, P)`, and they classify it.

For `N ≥ 4` a point of exact order `N` satisfies both conditions. Hence the isomorphism classes of
elliptic curves over `F` with a point of exact order `N` are in bijection with the pairs `(a, b)`
for which the Tate normal form is elliptic and `(0, 0)` has exact order `N`
(`TauCeti.PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm`). Read in the coordinates
`A = a`, `B = b` of `Spec ℤ[A, B][Δ⁻¹]`, these pairs describe the `F`-points of the fine moduli
scheme `Y₁(N)` (`TauCeti.AlgebraicGeometry.UniversalTate.yOnePointsEquiv`), and the bijection is
the field-valued form of its universal property.

## Main definitions

* `TauCeti.PointedWeierstrassCurve.tateNormalForm a hb`: the Tate normal form
  `Y² + aXY + bY = X³ + bX²` with the point `(0, 0)`, for `b ≠ 0`.
* `TauCeti.PointedWeierstrassCurve.tateNormalFormCoeffs`: the coefficients `(a, b)` of the Tate
  normal form of a pointed curve.
* `TauCeti.PointedWeierstrassCurve.tateNormalFormExactOrder F N`: the pairs `(a, b)` whose Tate
  normal form is elliptic with `(0, 0)` of exact order `N`.
* `TauCeti.PointedWeierstrassCurve.exactOrderOfTateNormalForm`: the elliptic curve with a point of
  exact order `N` given by such a pair.
* `TauCeti.PointedWeierstrassCurve.tateNormalFormScale`: the unit `ψ₂³ / Ψ₃` of the change of
  variables to Tate normal form.
* `TauCeti.PointedWeierstrassCurve.exactOrderQuotientEquivTateNormalForm`: for `N ≥ 4`, the
  bijection from the isomorphism classes of elliptic curves with a point of exact order `N` to
  these pairs.

## Main results

* `TauCeti.PointedWeierstrassCurve.exists_smul_eq_tateNormalForm`: a pointed curve with
  `2 • P ≠ 0` and `3 • P ≠ 0` is isomorphic to the Tate normal form with its coefficients.
* `TauCeti.PointedWeierstrassCurve.existsUnique_smul_eq_tateNormalForm`: the change of variables
  to the Tate normal form is unique.
* `TauCeti.PointedWeierstrassCurve.smul_tateNormalForm_eq_iff`: the only change of variables between
  two pointed Tate normal forms is the identity, between equal ones.
* `TauCeti.PointedWeierstrassCurve.exists_smul_tateNormalForm_eq_iff`: two pointed Tate normal forms
  are isomorphic exactly when their coefficients agree.
* `TauCeti.PointedWeierstrassCurve.tateNormalFormCoeffs_smul`: the coefficients are invariant under
  changes of variables.
* `TauCeti.PointedWeierstrassCurve.j_tateNormalForm`: the Tate normal form has the `j`-invariant of
  the curve.
* `TauCeti.PointedWeierstrassCurve.hasWeight_tateNormalFormScale`: the scale has weight one under
  changes of variables.
* `TauCeti.PointedWeierstrassCurve.hasWeight_iff_exists_eq_tateNormalFormScale_zpow_mul`: for
  `N ≥ 4`, a rule of weight `k` on elliptic curves with a point of exact order `N` is the `k`-th
  power of the scale times an arbitrary function of the coefficients.
* `TauCeti.exists_two_nsmul_tateNormalForm_zero`, `TauCeti.exists_three_nsmul_tateNormalForm_zero`:
  on the Tate normal form, `2 • (0, 0) = (-b, b(a - 1))` and `3 • (0, 0) = (1 - a, a - 1 - b)`.
* `TauCeti.exists_three_nsmul_tateNormalForm_zero_rs`, …,
  `TauCeti.exists_seven_nsmul_tateNormalForm_zero_rs`: the multiples `n • (0, 0)` for
  `3 ≤ n ≤ 7` in Reichert's coordinates `(r, s)`, with `a = 1 + s - rs` and `b = rs - r²s`
  (`TauCeti.exists_rs_of_ne_zero`).
* `TauCeti.exists_rs_of_seven_lt_addOrderOf_tateNormalForm`,
  `TauCeti.exists_rs_of_mem_tateNormalFormExactOrder`: if `(0, 0)` has order greater than `7`, then
  the Tate normal form has Reichert's coordinates `(r, s)` with `r, s ∉ {0, 1}` and `r ≠ s`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 8.13.
* D. S. Kubert, *Universal bounds on the torsion of elliptic curves*, Proc. London Math. Soc. (3)
  33 (1976), 193–237.
* M. A. Reichert, *Explicit determination of nontrivial torsion structures of elliptic curves over
  quadratic number fields*, Math. Comp. 46 (1986), 637–658 (the coordinates `(r, s)`).
-/

public section

namespace TauCeti

namespace PointedWeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R]

/-- The **pointed Tate normal form**: the curve `Y² + aXY + bY = X³ + bX²` with the point
`(0, 0)`, which is nonsingular since `b ≠ 0`. -/
noncomputable def tateNormalForm (a : R) {b : R} (hb : b ≠ 0) : PointedWeierstrassCurve R :=
  ⟨WeierstrassCurve.tateNormalForm a b,
    .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)⟩

theorem tateNormalForm_def (a : R) {b : R} (hb : b ≠ 0) :
    tateNormalForm a hb = ⟨WeierstrassCurve.tateNormalForm a b,
      .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)⟩ :=
  (rfl)

@[simp]
theorem tateNormalForm_curve (a : R) {b : R} (hb : b ≠ 0) :
    (tateNormalForm a hb).curve = WeierstrassCurve.tateNormalForm a b :=
  (rfl)

/-- Pointed Tate normal forms are equal exactly when their coefficients are. -/
@[simp]
theorem tateNormalForm_inj {a a' b b' : R} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    tateNormalForm a hb = tateNormalForm a' hb' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hbb⟩ ↦ by subst ha hbb; rfl⟩
  have h := congrArg PointedWeierstrassCurve.curve h
  exact ⟨by simpa using congrArg WeierstrassCurve.a₁ h,
    by simpa using congrArg WeierstrassCurve.a₂ h⟩

end CommRing

section Field

variable {F : Type*} [Field F]

/-- The **coefficients of the Tate normal form** of a pointed curve `(W, (x, y))`:
`a = Ψ₃(x) ψ₂(x, y)⁻³ (a₁ + 2 s)` and `b = Ψ₃(x)³ ψ₂(x, y)⁻⁸`, where
`s = (a₄ + 2 a₂ x - a₁ y + 3 x²) / ψ₂(x, y)`. When `2 • P ≠ 0` and `3 • P ≠ 0` the pointed curve is
isomorphic to the Tate normal form with these coefficients
(`PointedWeierstrassCurve.exists_smul_eq_tateNormalForm`). The value `(0, 0)` at the point at
infinity carries no meaning. -/
noncomputable def tateNormalFormCoeffs : PointedWeierstrassCurve F → F × F
  | ⟨W, .some x y _⟩ =>
    (W.Ψ₃.eval x * (W.ψ₂.evalEval x y)⁻¹ ^ 3 *
        (W.a₁ + 2 * ((W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * (W.ψ₂.evalEval x y)⁻¹)),
      W.Ψ₃.eval x ^ 3 * (W.ψ₂.evalEval x y)⁻¹ ^ 8)
  | ⟨_, .zero⟩ => (0, 0)

@[simp]
theorem tateNormalFormCoeffs_mk_some {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    tateNormalFormCoeffs ⟨W, .some x y h⟩ =
      (W.Ψ₃.eval x * (W.ψ₂.evalEval x y)⁻¹ ^ 3 *
          (W.a₁ + 2 * ((W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) * (W.ψ₂.evalEval x y)⁻¹)),
        W.Ψ₃.eval x ^ 3 * (W.ψ₂.evalEval x y)⁻¹ ^ 8) :=
  (rfl)

@[simp]
theorem tateNormalFormCoeffs_mk_zero (W : WeierstrassCurve F) :
    tateNormalFormCoeffs ⟨W, 0⟩ = (0, 0) :=
  (rfl)

/-- The coefficients of a pointed Tate normal form are its own coefficients `(a, b)`. -/
@[simp]
theorem tateNormalFormCoeffs_tateNormalForm (a : F) {b : F} (hb : b ≠ 0) :
    (tateNormalForm a hb).tateNormalFormCoeffs = (a, b) := by
  rw [tateNormalForm_def, tateNormalFormCoeffs_mk_some,
    WeierstrassCurve.eval_Ψ₃_tateNormalForm_zero, WeierstrassCurve.evalEval_ψ₂_tateNormalForm_zero]
  simp only [WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
    WeierstrassCurve.tateNormalForm_a₄, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

/-- **Rigidity of the pointed Tate normal form**: the only change of variables between two pointed
Tate normal forms is the identity, and it relates them only when their coefficients agree. -/
@[simp]
theorem smul_tateNormalForm_eq_iff {C : WeierstrassCurve.VariableChange F} {a a' b b' : F}
    (hb : b ≠ 0) (hb' : b' ≠ 0) :
    C • tateNormalForm a hb = tateNormalForm a' hb' ↔ C = 1 ∧ a = a' ∧ b = b' := by
  refine ⟨fun hC ↦ ?_, fun ⟨hC, ha, hbb⟩ ↦ by subst hC ha hbb; exact one_smul _ _⟩
  have hC' := hC
  rw [tateNormalForm_def, tateNormalForm_def, smul_mk_some_eq_mk_some_iff] at hC'
  obtain ⟨hC', hr, ht⟩ := hC'
  simp only [mul_zero, zero_add] at hr ht
  have hψ₂ : IsUnit ((WeierstrassCurve.tateNormalForm a b).ψ₂.evalEval 0 0) := by
    simpa using hb.isUnit
  have hΨ₃ : IsUnit ((WeierstrassCurve.tateNormalForm a b).Ψ₃.eval 0) := by
    simpa using (hb.isUnit.pow 3)
  -- both `C` and the identity are the change of variables to Tate normal form at `(0, 0)`
  have h₁ : C = 1 :=
    (WeierstrassCurve.eq_toTateNormalForm hψ₂ hΨ₃ hr ht hC').trans
      (WeierstrassCurve.eq_toTateNormalForm hψ₂ hΨ₃ rfl rfl (one_smul _ _)).symm
  rw [h₁, one_smul, tateNormalForm_inj] at hC
  exact ⟨h₁, hC⟩

/-- Two pointed Tate normal forms are isomorphic exactly when their coefficients agree. -/
theorem exists_smul_tateNormalForm_eq_iff {a a' b b' : F} (hb : b ≠ 0) (hb' : b' ≠ 0) :
    (∃ C : WeierstrassCurve.VariableChange F, C • tateNormalForm a hb = tateNormalForm a' hb') ↔
      a = a' ∧ b = b' := by
  simp

/-- The coefficients vanish when the marked point is killed by `2` or by `3`. -/
private theorem tateNormalFormCoeffs_eq_zero [DecidableEq F] {X : PointedWeierstrassCurve F}
    (h : 2 • X.point = 0 ∨ 3 • X.point = 0) : X.tateNormalFormCoeffs = (0, 0) := by
  obtain ⟨W, _ | ⟨x, y, hxy⟩⟩ := X
  · rw [← WeierstrassCurve.Affine.Point.zero_def, tateNormalFormCoeffs_mk_zero]
  rcases h with h | h
  · simp [(WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero W hxy).mpr h]
  · simp [(WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W hxy).mpr h]

/-! ### The scale of the change of variables to Tate normal form -/

/-- The **scale of the Tate normal form** of a pointed curve `(W, (x, y))`:
`ψ₂(x, y)³ / Ψ₃(x)`. When `2 • P ≠ 0` and `3 • P ≠ 0` it is the unit `u` of the change of variables
to Tate normal form (`PointedWeierstrassCurve.val_u_eq_tateNormalFormScale`), and otherwise it is
`0`. As a function of the pointed curve it is a rule of weight one
(`PointedWeierstrassCurve.hasWeight_tateNormalFormScale`): it is the value at the differential
`dx / (2y + a₁x + a₃)` of the rule which takes the value `1` at this differential of a Tate normal
form. -/
noncomputable def tateNormalFormScale : PointedWeierstrassCurve F → F
  | ⟨W, .some x y _⟩ => W.ψ₂.evalEval x y ^ 3 / W.Ψ₃.eval x
  | ⟨_, .zero⟩ => 0

@[simp]
theorem tateNormalFormScale_mk_some {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    tateNormalFormScale ⟨W, .some x y h⟩ = W.ψ₂.evalEval x y ^ 3 / W.Ψ₃.eval x :=
  (rfl)

@[simp]
theorem tateNormalFormScale_mk_zero (W : WeierstrassCurve F) : tateNormalFormScale ⟨W, 0⟩ = 0 :=
  (rfl)

/-- A pointed Tate normal form has scale `1`. -/
@[simp]
theorem tateNormalFormScale_tateNormalForm (a : F) {b : F} (hb : b ≠ 0) :
    (tateNormalForm a hb).tateNormalFormScale = 1 := by
  rw [tateNormalForm_def, tateNormalFormScale_mk_some,
    WeierstrassCurve.eval_Ψ₃_tateNormalForm_zero, WeierstrassCurve.evalEval_ψ₂_tateNormalForm_zero,
    div_self (pow_ne_zero 3 hb)]

/-- **The scale of the Tate normal form has weight one**: a change of variables `C` multiplies it
by `C.u⁻¹`. -/
theorem hasWeight_tateNormalFormScale :
    WeierstrassCurve.HasWeight 1 (tateNormalFormScale : PointedWeierstrassCurve F → F) := by
  refine WeierstrassCurve.hasWeight_iff.mpr ?_
  rintro C ⟨W, P⟩
  obtain ⟨Q, hQ⟩ := exists_eq_mk (smul_curve C ⟨W, P⟩)
  have hP : P = 0 ↔ Q = 0 := by
    have h := smul_point_eq_zero_iff C ⟨W, P⟩
    rw [hQ] at h
    exact h.symm
  rw [hQ]
  obtain _ | ⟨x, y, h⟩ := P
  · obtain rfl := hP.mp WeierstrassCurve.Affine.Point.zero_def.symm
    rw [← WeierstrassCurve.Affine.Point.zero_def, tateNormalFormScale_mk_zero,
      tateNormalFormScale_mk_zero, mul_zero]
  obtain _ | ⟨x', y', h'⟩ := Q
  · exact absurd (hP.mpr WeierstrassCurve.Affine.Point.zero_def.symm)
      (WeierstrassCurve.Affine.Point.some_ne_zero h)
  obtain ⟨-, rfl, rfl⟩ := (smul_mk_some_eq_mk_some_iff C h h').mp hQ
  have hu := C.u.ne_zero
  rw [tateNormalFormScale_mk_some, tateNormalFormScale_mk_some,
    _root_.WeierstrassCurve.eval_variableChange_Ψ₃, WeierstrassCurve.ψ₂, WeierstrassCurve.ψ₂,
    WeierstrassCurve.Affine.variableChange_evalEval_polynomialY]
  simp only [zpow_neg, zpow_one, Units.val_inv_eq_inv_val]
  field_simp

/-- A change of variables `C` multiplies the scale of the Tate normal form by `C.u⁻¹`. -/
@[simp]
theorem tateNormalFormScale_smul (C : WeierstrassCurve.VariableChange F)
    (X : PointedWeierstrassCurve F) :
    (C • X).tateNormalFormScale = (C.u : F)⁻¹ * X.tateNormalFormScale := by
  simpa using hasWeight_tateNormalFormScale.apply_smul C X

/-- The unit of a change of variables to a pointed Tate normal form is the scale. -/
theorem val_u_eq_tateNormalFormScale {C : WeierstrassCurve.VariableChange F}
    {X : PointedWeierstrassCurve F} {a b : F} {hb : b ≠ 0} (hC : C • X = tateNormalForm a hb) :
    (C.u : F) = X.tateNormalFormScale := by
  simpa using (hasWeight_tateNormalFormScale.apply_of_smul_eq hC).symm

/-- The scale vanishes exactly when the marked point is killed by `2` or by `3`. -/
theorem tateNormalFormScale_eq_zero_iff [DecidableEq F] {X : PointedWeierstrassCurve F} :
    X.tateNormalFormScale = 0 ↔ 2 • X.point = 0 ∨ 3 • X.point = 0 := by
  obtain ⟨W, _ | ⟨x, y, h⟩⟩ := X
  · rw [← WeierstrassCurve.Affine.Point.zero_def]
    simp
  · rw [tateNormalFormScale_mk_some, div_eq_zero_iff, pow_eq_zero_iff three_ne_zero,
      WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero W h,
      WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W h]

variable [DecidableEq F]

/-- **Every pointed curve with `2 • P ≠ 0` and `3 • P ≠ 0` has a Tate normal form**: it is
isomorphic to the pointed Tate normal form with the coefficients
`PointedWeierstrassCurve.tateNormalFormCoeffs`, whose second coefficient is nonzero. -/
theorem exists_smul_eq_tateNormalForm (X : PointedWeierstrassCurve F) (h₂ : 2 • X.point ≠ 0)
    (h₃ : 3 • X.point ≠ 0) :
    ∃ (hb : X.tateNormalFormCoeffs.2 ≠ 0) (C : WeierstrassCurve.VariableChange F),
      C • X = tateNormalForm X.tateNormalFormCoeffs.1 hb := by
  obtain ⟨W, _ | ⟨x, y, h⟩⟩ := X
  · rw [← WeierstrassCurve.Affine.Point.zero_def] at h₂
    exact absurd (nsmul_zero 2) h₂
  have hψ₂ : W.ψ₂.evalEval x y ≠ 0 :=
    (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero W h).not.mpr h₂
  have hΨ₃ : W.Ψ₃.eval x ≠ 0 := (WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W h).not.mpr h₃
  refine ⟨by simp [hψ₂, hΨ₃], WeierstrassCurve.toTateNormalForm hψ₂.isUnit hΨ₃.isUnit, ?_⟩
  rw [tateNormalForm_def, smul_mk_some_eq_mk_some_iff,
    WeierstrassCurve.toTateNormalForm_smul hψ₂.isUnit hΨ₃.isUnit h.1]
  simp [Units.val_inv_eq_inv_val]

/-- **The change of variables to Tate normal form is unique**: for a pointed curve with
`2 • P ≠ 0` and `3 • P ≠ 0`, exactly one change of variables carries it to its Tate normal form. -/
theorem existsUnique_smul_eq_tateNormalForm (X : PointedWeierstrassCurve F)
    (h₂ : 2 • X.point ≠ 0) (h₃ : 3 • X.point ≠ 0) :
    ∃ hb : X.tateNormalFormCoeffs.2 ≠ 0, ∃! C : WeierstrassCurve.VariableChange F,
      C • X = tateNormalForm X.tateNormalFormCoeffs.1 hb := by
  obtain ⟨hb, C, hC⟩ := exists_smul_eq_tateNormalForm X h₂ h₃
  refine ⟨hb, C, hC, fun C' hC' ↦ ?_⟩
  have h : (C' * C⁻¹) • (C • X) = C' • X := by rw [mul_smul, inv_smul_smul]
  rw [hC, hC'] at h
  exact mul_inv_eq_one.mp ((smul_tateNormalForm_eq_iff hb hb).mp h).1

omit [DecidableEq F] in
/-- **The coefficients of the Tate normal form are isomorphism invariants**: a change of variables
does not change them. -/
@[simp]
theorem tateNormalFormCoeffs_smul (C : WeierstrassCurve.VariableChange F)
    (X : PointedWeierstrassCurve F) : (C • X).tateNormalFormCoeffs = X.tateNormalFormCoeffs := by
  classical
  by_cases h : 2 • X.point = 0 ∨ 3 • X.point = 0
  · rw [tateNormalFormCoeffs_eq_zero h,
      tateNormalFormCoeffs_eq_zero (by simpa only [nsmul_smul_point_eq_zero_iff] using h)]
  rw [not_or] at h
  obtain ⟨hb, C₁, hC₁⟩ := exists_smul_eq_tateNormalForm X h.1 h.2
  obtain ⟨hb', C₂, hC₂⟩ := exists_smul_eq_tateNormalForm (C • X)
    ((nsmul_smul_point_eq_zero_iff C X 2).not.mpr h.1)
    ((nsmul_smul_point_eq_zero_iff C X 3).not.mpr h.2)
  have h := (exists_smul_tateNormalForm_eq_iff hb' hb).mp
    ⟨C₁ * C⁻¹ * C₂⁻¹, by rw [← hC₂, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul, hC₁]⟩
  exact Prod.ext h.1 h.2

omit [DecidableEq F] in
/-- **The Tate normal form has the same `j`-invariant.** If the Tate normal form of a pointed
elliptic curve `(E, P)` is elliptic, then `P` is killed neither by `2` nor by `3`, as otherwise its
coefficients are `(0, 0)` and `Y² = X³` is singular. So the Tate normal form is a change of
variables of `E` (`PointedWeierstrassCurve.exists_smul_eq_tateNormalForm`) and has the
`j`-invariant of `E`. -/
theorem j_tateNormalForm (X : PointedWeierstrassCurve F) [X.curve.IsElliptic]
    [(WeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1
      X.tateNormalFormCoeffs.2).IsElliptic] :
    (WeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 X.tateNormalFormCoeffs.2).j =
      X.curve.j := by
  classical
  have h₂₃ (h : 2 • X.point = 0 ∨ 3 • X.point = 0) : False := by
    have hb := WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ
      (WeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 X.tateNormalFormCoeffs.2).isUnit_Δ
    rw [tateNormalFormCoeffs_eq_zero h] at hb
    exact not_isUnit_zero hb
  obtain ⟨_, C, hC⟩ :=
    exists_smul_eq_tateNormalForm X (fun h ↦ h₂₃ (.inl h)) (fun h ↦ h₂₃ (.inr h))
  have h : C • X.curve =
      WeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 X.tateNormalFormCoeffs.2 := by
    simpa only [smul_curve, tateNormalForm_curve] using congrArg curve hC
  simp_rw [← h]
  exact WeierstrassCurve.variableChange_j X.curve C

variable (F) in
/-- The pairs `(a, b)` for which the Tate normal form `Y² + aXY + bY = X³ + bX²` is an elliptic
curve on which `(0, 0)` has exact order `N`. -/
def tateNormalFormExactOrder (N : ℕ) : Set (F × F) :=
  {p | ∃ hb : p.2 ≠ 0, tateNormalForm p.1 hb ∈ exactOrder F N}

theorem mem_tateNormalFormExactOrder_iff {N : ℕ} {p : F × F} :
    p ∈ tateNormalFormExactOrder F N ↔ ∃ hb : p.2 ≠ 0, tateNormalForm p.1 hb ∈ exactOrder F N :=
  Iff.rfl

/-- The pointed Tate normal form with coefficients `p`, as an elliptic curve with a point of exact
order `N`. -/
noncomputable def exactOrderOfTateNormalForm {N : ℕ} (p : tateNormalFormExactOrder F N) :
    exactOrder F N :=
  ⟨tateNormalForm p.val.1 p.property.1, p.property.2⟩

@[simp]
theorem coe_exactOrderOfTateNormalForm {N : ℕ} (p : tateNormalFormExactOrder F N) :
    (exactOrderOfTateNormalForm p : PointedWeierstrassCurve F) =
      tateNormalForm p.val.1 (mem_tateNormalFormExactOrder_iff.mp p.property).1 :=
  (rfl)

/-- A Tate normal form of exact order `N` has invertible discriminant. -/
theorem isUnit_Δ_of_mem_tateNormalFormExactOrder {N : ℕ} {p : F × F}
    (hp : p ∈ tateNormalFormExactOrder F N) :
    IsUnit (WeierstrassCurve.tateNormalForm p.1 p.2).Δ := by
  obtain ⟨_, hX⟩ := mem_tateNormalFormExactOrder_iff.mp hp
  exact ((mem_exactOrder_iff _).mp hX).1.isUnit

/-- For `N ≥ 4`, a point of exact order `N` is killed neither by `2` nor by `3`. -/
private theorem nsmul_point_ne_zero_of_mem_exactOrder {N : ℕ} (hN : 4 ≤ N)
    {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F N) {n : ℕ} (hn₀ : n ≠ 0)
    (hn : n < 4) : n • X.point ≠ 0 :=
  nsmul_ne_zero_of_lt_addOrderOf hn₀ (((mem_exactOrder_iff X).mp hX).2 ▸ hn.trans_le hN)

/-- For `N ≥ 4`, an elliptic curve with a point of exact order `N` is isomorphic to its Tate normal
form. -/
private theorem exists_smul_eq_tateNormalForm_of_mem_exactOrder {N : ℕ} (hN : 4 ≤ N)
    {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F N) :
    ∃ (hb : X.tateNormalFormCoeffs.2 ≠ 0) (C : WeierstrassCurve.VariableChange F),
      C • X = tateNormalForm X.tateNormalFormCoeffs.1 hb :=
  exists_smul_eq_tateNormalForm X
    (nsmul_point_ne_zero_of_mem_exactOrder hN hX two_ne_zero (by norm_num))
    (nsmul_point_ne_zero_of_mem_exactOrder hN hX three_ne_zero (by norm_num))

/-- For `N ≥ 4`, the coefficients of the Tate normal form of an elliptic curve with a point of
exact order `N` lie in `tateNormalFormExactOrder F N`. -/
theorem tateNormalFormCoeffs_mem_tateNormalFormExactOrder {N : ℕ} (hN : 4 ≤ N)
    {X : PointedWeierstrassCurve F} (hX : X ∈ exactOrder F N) :
    X.tateNormalFormCoeffs ∈ tateNormalFormExactOrder F N := by
  obtain ⟨hb, C, hC⟩ := exists_smul_eq_tateNormalForm_of_mem_exactOrder hN hX
  exact ⟨hb, hC ▸ (exactOrder F N).smul_mem C hX⟩

variable (F) in
/-- **Tate normal form classifies points of order `N ≥ 4`.** For `N ≥ 4`, the coefficients of the
Tate normal form give a bijection from the isomorphism classes of elliptic curves over `F` with a
point of exact order `N` to the pairs `(a, b)` for which `Y² + aXY + bY = X³ + bX²` is elliptic and
`(0, 0)` has exact order `N`. -/
noncomputable def exactOrderQuotientEquivTateNormalForm {N : ℕ} (hN : 4 ≤ N) :
    MulAction.orbitRel.Quotient (WeierstrassCurve.VariableChange F) (exactOrder F N) ≃
      tateNormalFormExactOrder F N where
  toFun := Quotient.lift
    (fun X ↦ ⟨X.val.tateNormalFormCoeffs, tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN
        X.property⟩)
    fun X Y h ↦ by
      obtain ⟨C, hC⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      refine Subtype.ext ?_
      dsimp only
      rw [← hC, SubMulAction.val_smul, tateNormalFormCoeffs_smul]
  invFun p := ⟦exactOrderOfTateNormalForm p⟧
  left_inv q := Quotient.inductionOn q fun X ↦ by
    obtain ⟨hb, C, hC⟩ := exists_smul_eq_tateNormalForm_of_mem_exactOrder hN X.property
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨C, Subtype.ext (by rw [SubMulAction.val_smul]; exact hC)⟩))
  right_inv p := Subtype.ext (tateNormalFormCoeffs_tateNormalForm p.val.1 p.property.1)

@[simp]
theorem coe_exactOrderQuotientEquivTateNormalForm_mk {N : ℕ} (hN : 4 ≤ N) (X : exactOrder F N) :
    (exactOrderQuotientEquivTateNormalForm F hN ⟦X⟧ : F × F) = X.val.tateNormalFormCoeffs :=
  (rfl)

@[simp]
theorem exactOrderQuotientEquivTateNormalForm_symm_apply {N : ℕ} (hN : 4 ≤ N)
    (p : tateNormalFormExactOrder F N) :
    (exactOrderQuotientEquivTateNormalForm F hN).symm p = ⟦exactOrderOfTateNormalForm p⟧ :=
  (rfl)

/-- For `N ≥ 4`, two elliptic curves with a point of exact order `N` have the same Tate normal form
coefficients exactly when they are isomorphic. -/
theorem tateNormalFormCoeffs_eq_iff_exists_smul_eq {N : ℕ} (hN : 4 ≤ N) {X X' : exactOrder F N} :
    X.val.tateNormalFormCoeffs = X'.val.tateNormalFormCoeffs ↔
      ∃ C : WeierstrassCurve.VariableChange F, C • X = X' := by
  rw [eq_comm, ← coe_exactOrderQuotientEquivTateNormalForm_mk hN,
    ← coe_exactOrderQuotientEquivTateNormalForm_mk hN, Subtype.coe_inj,
    (exactOrderQuotientEquivTateNormalForm F hN).apply_eq_iff_eq, Quotient.eq,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-! ### Rules of weight `k` in Tate normal form -/

/-- For `N ≥ 4`, the scale of an elliptic curve with a point of exact order `N` is not zero. -/
theorem tateNormalFormScale_ne_zero {N : ℕ} (hN : 4 ≤ N) {X : PointedWeierstrassCurve F}
    (hX : X ∈ exactOrder F N) : X.tateNormalFormScale ≠ 0 := by
  obtain ⟨_, C, hC⟩ := exists_smul_eq_tateNormalForm_of_mem_exactOrder hN hX
  exact val_u_eq_tateNormalFormScale hC ▸ C.u.ne_zero

/-- **A rule of weight `k` is determined by its values on Tate normal forms.** For `N ≥ 4`, the
value of a weight-`k` rule at `X = (E, P)` is the `k`-th power of the scale of `X` times its value
at the Tate normal form of `X`. -/
theorem _root_.TauCeti.WeierstrassCurve.HasWeight.eq_tateNormalFormScale_zpow_mul {N : ℕ}
    (hN : 4 ≤ N) {k : ℤ} {s : exactOrder F N → F} (hs : WeierstrassCurve.HasWeight k s)
    (X : exactOrder F N) :
    s X = X.val.tateNormalFormScale ^ k * s (exactOrderOfTateNormalForm
      ⟨X.val.tateNormalFormCoeffs, tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN
        X.property⟩) := by
  obtain ⟨hb, C, hC⟩ := exists_smul_eq_tateNormalForm_of_mem_exactOrder hN X.property
  rw [← val_u_eq_tateNormalFormScale hC, ← Units.val_zpow_eq_zpow_val]
  exact hs.apply_of_smul_eq (Subtype.ext hC)

/-- **Rules of weight `k` in Tate normal form.** For `N ≥ 4`, the rules of weight `k` on elliptic
curves with a point of exact order `N` are the functions `X ↦ t(X) ^ k * g(a, b)`, for `t(X)` the
scale and `(a, b)` the coefficients of the Tate normal form of `X`, with `g` an arbitrary function
of `(a, b)`. -/
theorem hasWeight_iff_exists_eq_tateNormalFormScale_zpow_mul {N : ℕ} (hN : 4 ≤ N) {k : ℤ}
    {s : exactOrder F N → F} :
    WeierstrassCurve.HasWeight k s ↔ ∃ g : tateNormalFormExactOrder F N → F, ∀ X,
      s X = X.val.tateNormalFormScale ^ k * g ⟨X.val.tateNormalFormCoeffs,
        tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN X.property⟩ := by
  refine ⟨fun hs ↦ ⟨fun p ↦ s (exactOrderOfTateNormalForm p),
    hs.eq_tateNormalFormScale_zpow_mul hN⟩,
    fun ⟨g, hg⟩ ↦ WeierstrassCurve.hasWeight_iff.mpr fun C X ↦ ?_⟩
  simp [hg, mul_zpow, mul_assoc]

end Field

end PointedWeierstrassCurve

section Multiples

/-! ### The first multiples of `(0, 0)` -/

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- On the Tate normal form `Y² + aXY + bY = X³ + bX²`, on which `(0, 0)` is nonsingular (that is,
`b ≠ 0`), the double of `(0, 0)` is `(-b, b(a - 1))`. -/
theorem exists_two_nsmul_tateNormalForm_zero (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    ∃ h, 2 • Point.some 0 0 h₀ = .some (-b) (b * (a - 1)) h := by
  have hb : b ≠ 0 := by simpa using (nonsingular_zero.mp h₀).2
  have hy : (0 : F) ≠ (tateNormalForm a b).toAffine.negY 0 0 := by
    simpa [negY] using hb
  rw [two_nsmul, Point.add_self_of_Y_ne hy]
  refine Point.exists_eq_some_of_eq rfl ?_ ?_ <;>
    simp only [addX, addY, negAddY, negY, slope_of_Y_ne rfl hy, tateNormalForm_a₁,
      tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄] <;>
    field_simp <;> ring

/-- On the Tate normal form `Y² + aXY + bY = X³ + bX²`, on which `(0, 0)` is nonsingular (that is,
`b ≠ 0`), the triple of `(0, 0)` is `(1 - a, a - 1 - b)`. -/
theorem exists_three_nsmul_tateNormalForm_zero
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    ∃ h, 3 • Point.some 0 0 h₀ = .some (1 - a) (a - 1 - b) h := by
  have hb : b ≠ 0 := by simpa using (nonsingular_zero.mp h₀).2
  exact Point.exists_succ_nsmul_eq_some (exists_two_nsmul_tateNormalForm_zero h₀)
    (neg_ne_zero.mpr hb)
    (by simp only [addX, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂]; field_simp; ring)
    (by simp only [addY, addX, negAddY, negY, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]; field_simp; ring)

/-- If `(0, 0)` has order greater than `5` on the Tate normal form `Y² + aXY + bY = X³ + bX²`, then
`1 - a ≠ 0`, since `3 • (0, 0) ≠ ±(0, 0)`, and `b + (1 - a) ≠ 0`, since
`3 • (0, 0) ≠ ±(2 • (0, 0))`. These are the hypotheses of `exists_rs_of_ne_zero`. -/
theorem ne_zero_of_five_lt_addOrderOf_tateNormalForm
    {h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0}
    (hP : 5 < addOrderOf (Point.some 0 0 h₀)) : 1 - a ≠ 0 ∧ b + (1 - a) ≠ 0 := by
  obtain ⟨h₂, h2⟩ := exists_two_nsmul_tateNormalForm_zero h₀
  obtain ⟨h₃, h3⟩ := exists_three_nsmul_tateNormalForm_zero h₀
  refine ⟨(Point.X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega) (one_nsmul _)
      h3).symm, fun h ↦ Point.X_ne_of_add_lt_addOrderOf (by norm_num) (by omega) h2 h3 ?_⟩
  linear_combination -h

end Multiples

section Reichert

/-! ### The coordinates `(r, s)` of Reichert

When `c = 1 - a` and `b + c` are nonzero, the Tate normal form with coefficients `(a, b)` has
`a = 1 + s - rs` and `b = rs - r²s`, for `r = -b / c` and `s = c / (r - 1)`
(`exists_rs_of_ne_zero`). In these coordinates the multiples of `(0, 0)` up to `7 • (0, 0)` have
short closed forms, from which explicit models of the modular curves `X₁(N)` are read off by
comparing multiples. -/

open _root_.WeierstrassCurve _root_.WeierstrassCurve.Affine

variable {F : Type*} [Field F] {a b r s : F}

variable (ha : a = 1 + s - r * s) (hb : b = r * s - r ^ 2 * s)
include ha hb

variable [DecidableEq F]

/-- In Reichert's coordinates, `3 • (0, 0) = (s(r - 1), s(r - 1)²)`. -/
theorem exists_three_nsmul_tateNormalForm_zero_rs
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    ∃ h, 3 • Point.some 0 0 h₀ = .some (s * (r - 1)) (s * (r - 1) ^ 2) h := by
  obtain ⟨h, e⟩ := exists_three_nsmul_tateNormalForm_zero h₀
  exact Point.exists_eq_some_of_eq e (by rw [ha]; ring) (by rw [ha, hb]; ring)

/-- In Reichert's coordinates, `4 • (0, 0) = (r(r - 1), r²(r - 1)(s - 1))`. -/
theorem exists_four_nsmul_tateNormalForm_zero_rs
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    ∃ h, 4 • Point.some 0 0 h₀ = .some (r * (r - 1)) (r ^ 2 * (r - 1) * (s - 1)) h := by
  obtain ⟨-, hs, hr1⟩ := ne_of_nonsingular_tateNormalForm_rs hb h₀
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  refine Point.exists_succ_nsmul_eq_some (exists_three_nsmul_tateNormalForm_zero_rs ha hb h₀)
    (mul_ne_zero hs hr1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]
    field_simp
    ring

/-- In Reichert's coordinates, `5 • (0, 0) = (rs(s - 1), rs²(r - s))`. -/
theorem exists_five_nsmul_tateNormalForm_zero_rs
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) :
    ∃ h, 5 • Point.some 0 0 h₀ = .some (r * s * (s - 1)) (r * s ^ 2 * (r - s)) h := by
  obtain ⟨hr, -, hr1⟩ := ne_of_nonsingular_tateNormalForm_rs hb h₀
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  refine Point.exists_succ_nsmul_eq_some (exists_four_nsmul_tateNormalForm_zero_rs ha hb h₀)
    (mul_ne_zero hr hr1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]
    field_simp
    ring

/-- In Reichert's coordinates with `s ≠ 1`,
`6 • (0, 0) = (s(r - 1)(r - s) / (s - 1)², s²(r - 1)²(rs - 2r + 1) / (s - 1)³)`. -/
theorem exists_six_nsmul_tateNormalForm_zero_rs
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) (hs1 : s ≠ 1) :
    ∃ h, 6 • Point.some 0 0 h₀ = .some (s * (r - 1) * (r - s) / (s - 1) ^ 2)
      (s ^ 2 * (r - 1) ^ 2 * (r * s - 2 * r + 1) / (s - 1) ^ 3) h := by
  obtain ⟨hr, hs, -⟩ := ne_of_nonsingular_tateNormalForm_rs hb h₀
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  refine Point.exists_succ_nsmul_eq_some (exists_five_nsmul_tateNormalForm_zero_rs ha hb h₀)
    (mul_ne_zero (mul_ne_zero hr hs) hs1') ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]
    field_simp
    ring

/-- In Reichert's coordinates with `r ≠ s`, `7 • (0, 0)` is
`(rs(r - 1)(s - 1)(rs - 2r + 1) / (r - s)², r²s(r - 1)²(s - 1)²(r - s² + s - 1) / (r - s)³)`. For
`s = 1` this is `(0, 0)`, as `5 • (0, 0) = -(0, 0)` there. -/
theorem exists_seven_nsmul_tateNormalForm_zero_rs
    (h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0) (hrs : r ≠ s) :
    ∃ h, 7 • Point.some 0 0 h₀ =
      .some (r * s * (r - 1) * (s - 1) * (r * s - 2 * r + 1) / (r - s) ^ 2)
        (r ^ 2 * s * (r - 1) ^ 2 * (s - 1) ^ 2 * (r - s ^ 2 + s - 1) / (r - s) ^ 3) h := by
  obtain ⟨-, hs, hr1⟩ := ne_of_nonsingular_tateNormalForm_rs hb h₀
  rcases eq_or_ne s 1 with rfl | hs1
  · obtain ⟨h₅, h5⟩ := exists_five_nsmul_tateNormalForm_zero_rs ha hb h₀
    have h5' : 5 • Point.some 0 0 h₀ = -Point.some 0 0 h₀ := by
      rw [h5, Point.neg_some, Point.some.injEq]
      subst hb
      simp only [negY, tateNormalForm_a₁, tateNormalForm_a₃]
      constructor <;> ring
    refine Point.exists_eq_some_of_eq (h := h₀) ?_ (by ring) (by ring)
    rw [show (7 : ℕ) = 5 + 2 from rfl, add_nsmul, h5', two_nsmul]
    abel
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  refine Point.exists_succ_nsmul_eq_some (exists_six_nsmul_tateNormalForm_zero_rs ha hb h₀ hs1)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hs hr1') hrs') (pow_ne_zero _ hs1')) ?_ ?_ <;>
  · subst ha hb
    simp only [addX, addY, negAddY, negY, sub_zero, tateNormalForm_a₁, tateNormalForm_a₂,
      tateNormalForm_a₃]
    field_simp
    ring

/-- In Reichert's coordinates, if `(0, 0)` has order greater than `7`, then `s ≠ 1`, since
`5 • (0, 0) ≠ ±(0, 0)`, and `r ≠ s`, since `6 • (0, 0) ≠ ±(0, 0)`. -/
theorem ne_of_seven_lt_addOrderOf_tateNormalForm_rs
    {h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0}
    (hP : 7 < addOrderOf (Point.some 0 0 h₀)) : s ≠ 1 ∧ r ≠ s := by
  obtain ⟨h₅, h5⟩ := exists_five_nsmul_tateNormalForm_zero_rs ha hb h₀
  have hs1 : s ≠ 1 := fun h ↦ Point.X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega)
    (one_nsmul _) h5 (by rw [h]; ring)
  obtain ⟨h₆, h6⟩ := exists_six_nsmul_tateNormalForm_zero_rs ha hb h₀ hs1
  exact ⟨hs1, fun h ↦ Point.X_ne_of_add_lt_addOrderOf (j := 1) (by norm_num) (by omega)
    (one_nsmul _) h6 (by rw [h]; ring)⟩

omit ha hb in
/-- **Reichert's coordinates of a point of order greater than `7`.** If `(0, 0)` has order greater
than `7` on the Tate normal form `Y² + aXY + bY = X³ + bX²`, then
`(a, b) = (1 + s - rs, rs - r²s)` for some `r, s ∉ {0, 1}` with `r ≠ s`. -/
theorem exists_rs_of_seven_lt_addOrderOf_tateNormalForm
    {h₀ : (tateNormalForm a b).toAffine.Nonsingular 0 0}
    (hP : 7 < addOrderOf (Point.some 0 0 h₀)) :
    ∃ r s : F, a = 1 + s - r * s ∧ b = r * s - r ^ 2 * s ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 ∧ s ≠ 1 ∧
      r ≠ s := by
  obtain ⟨hc, hbc⟩ := ne_zero_of_five_lt_addOrderOf_tateNormalForm (by omega)
  obtain ⟨r, s, ha, hb, hs, hr1⟩ := exists_rs_of_ne_zero hc hbc
  obtain ⟨hr, -⟩ := ne_of_nonsingular_tateNormalForm_rs hb h₀
  obtain ⟨hs1, hrs⟩ := ne_of_seven_lt_addOrderOf_tateNormalForm_rs ha hb hP
  exact ⟨r, s, ha, hb, hr, hs, hr1, hs1, hrs⟩

omit ha hb in
/-- **Reichert's coordinates of a point of exact order greater than `7`.** If the Tate normal form
with coefficients `p = (a, b)` is elliptic and `(0, 0)` has exact order `N > 7`, then
`(a, b) = (1 + s - rs, rs - r²s)` for some `r, s ∉ {0, 1}` with `r ≠ s`. -/
theorem exists_rs_of_mem_tateNormalFormExactOrder {N : ℕ} (hN : 7 < N) {p : F × F}
    (hp : p ∈ PointedWeierstrassCurve.tateNormalFormExactOrder F N) :
    ∃ r s : F, p.1 = 1 + s - r * s ∧ p.2 = r * s - r ^ 2 * s ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 ∧ s ≠ 1 ∧
      r ≠ s := by
  obtain ⟨hb, hX⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hp
  rw [PointedWeierstrassCurve.tateNormalForm_def, PointedWeierstrassCurve.mem_exactOrder_iff]
    at hX
  exact exists_rs_of_seven_lt_addOrderOf_tateNormalForm (by rw [hX.2]; exact hN)

end Reichert

end TauCeti
