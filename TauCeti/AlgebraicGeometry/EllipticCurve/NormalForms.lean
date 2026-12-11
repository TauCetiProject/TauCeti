/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Normal forms: transport, changes of variables, and elementary consequences

Mathlib's `WeierstrassCurve.IsCharNeTwoNF` asserts `a₁ = a₃ = 0` and its
`WeierstrassCurve.IsShortNF` asserts `a₁ = a₂ = a₃ = 0`, and its `NormalForms` file proves a
great deal from those hypotheses. This file collects further normal-form identities and transport
results.

**Transport.** Both conditions are preserved by `map` and `baseChange` — the coefficients of
`W.map f` are the images of `W`'s, so a vanishing coefficient stays vanishing. That matters as soon
as a statement is about a curve over `ℤ` and a point over `ℚ` (such as the classical Nagell–Lutz
theorem): the hypothesis is natural on the integral model, while the point lives on the base
change, and these instances carry the class silently across the crossing.

**Completing the square.** Over any commutative ring in which `2` is invertible, the change
`toCharNeTwoNF` gives explicit formulas for its three remaining coefficients `a₂`, `a₄`, and `a₆`.

**Changes of variables between normal forms.** When `2` is a non-zero-divisor, a change of
variables carrying one characteristic-≠-2 normal form to another has `s = t = 0`. Between short
normal forms it also satisfies `3 * r = 0`, so `a₄ ↦ u⁻⁴ a₄`, and when `3` is also a
non-zero-divisor it is a pure scaling `(x, y) ↦ (u²x, u³y)` acting on `(a₄, a₆)` by
`(u⁻⁴a₄, u⁻⁶a₆)`.

**Split quadratic part.** If `a₃ = a₄ = 0` and `T² + a₁ T - a₂ = (T - α) (T - β)`, the
equation factors as `(y - α x) (y - β x) = x³ + a₆`. This identity holds over any commutative
ring, with arbitrary `a₆`, and does not require the roots to be distinct.

**Elementary consequences.** Facts that follow from `a₁ = a₃ = 0` alone, by unfolding `negY`, with
no further machinery: in a characteristic-≠-2 normal form over a field with `2 ≠ 0`, negation is
`(x, y) ↦ (x, -y)`, so an affine point is killed by `2` if and only if `y = 0`
(`WeierstrassCurve.Affine.Point.two_nsmul_some_eq_zero_iff`).

## Main results

* `WeierstrassCurve.isCharNeTwoNF_map` and `WeierstrassCurve.isCharNeTwoNF_baseChange`:
  `a₁ = a₃ = 0` is preserved by a ring hom and by base change.
* `WeierstrassCurve.isShortNF_map` and `WeierstrassCurve.isShortNF_baseChange`: the same two
  instances for short normal form.
* `WeierstrassCurve.toCharNeTwoNF_a₂`, `WeierstrassCurve.toCharNeTwoNF_a₄`, and
  `WeierstrassCurve.toCharNeTwoNF_a₆`: the coefficients after completing the square over any
  commutative ring with `Invertible 2`.
* `WeierstrassCurve.VariableChange.s_eq_zero_of_isCharNeTwoNF` and
  `WeierstrassCurve.VariableChange.t_eq_zero_of_isCharNeTwoNF`: a change of variables between
  characteristic-≠-2 normal forms has `s = t = 0`.
* `WeierstrassCurve.VariableChange.three_mul_r_eq_zero_of_isShortNF`,
  `WeierstrassCurve.VariableChange.r_eq_zero_of_isShortNF`, and
  `WeierstrassCurve.VariableChange.eq_mk_u_of_isShortNF`: a change of variables between short
  normal forms is a scaling when `2` and `3` are non-zero-divisors.
* `WeierstrassCurve.variableChange_a₄_of_isShortNF` and
  `WeierstrassCurve.variableChange_a₆_of_isShortNF`: it acts on the coefficients by
  `(a₄, a₆) ↦ (u⁻⁴a₄, u⁻⁶a₆)`.
* `WeierstrassCurve.Affine.equation_iff_mul`: factor the equation when the quadratic part
  splits and `a₃ = a₄ = 0`.
* `WeierstrassCurve.Affine.Point.two_nsmul_some_eq_zero_iff`: in a characteristic-≠-2 normal form
  over a field with `2 ≠ 0`, an affine point is killed by `2` iff `y = 0`.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-! ### Transport under ring homomorphisms and base change -/

section Transport

variable {S : Type*} [CommRing S]

/-- **Characteristic-≠-2 normal form is preserved by a ring hom.** `(W.map f).a₁` is `f W.a₁`, and
a hom sends `0` to `0`, so the vanishing survives.

As an `instance`, this is what lets typeclass search carry `IsCharNeTwoNF` across `W.map f`: a
caller who has the hypothesis on `W` and a statement about `W.map f` needs no bridging term. -/
instance isCharNeTwoNF_map (f : R →+* S) [W.IsCharNeTwoNF] : (W.map f).IsCharNeTwoNF :=
  ⟨by simp, by simp⟩

/-- **Characteristic-≠-2 normal form is preserved by a base change.** This is
`isCharNeTwoNF_map` at `algebraMap R S`, stated separately because `baseChange` is the spelling a
caller holds and instance search does not unfold it. -/
instance isCharNeTwoNF_baseChange [Algebra R S] [W.IsCharNeTwoNF] :
    (W.baseChange S).IsCharNeTwoNF :=
  W.isCharNeTwoNF_map (algebraMap R S)

/-- **Short normal form is preserved by a ring hom.** `(W.map f).a₂` is `f W.a₂`, and a hom sends
`0` to `0`, so the vanishing survives; likewise for `a₁` and `a₃`. As an instance, it carries
`IsShortNF` across `W.map f` in typeclass search. -/
instance isShortNF_map (f : R →+* S) [W.IsShortNF] : (W.map f).IsShortNF :=
  ⟨by simp, by simp, by simp⟩

/-- **Short normal form is preserved by a base change.** This is `isShortNF_map` at
`algebraMap R S`, stated separately because `baseChange` is the spelling a caller holds and
instance search does not unfold it. -/
instance isShortNF_baseChange [Algebra R S] [W.IsShortNF] : (W.baseChange S).IsShortNF :=
  W.isShortNF_map (algebraMap R S)

end Transport

/-! ### Coefficients after completing the square -/

section ToCharNeTwoNF

variable [Invertible (2 : R)]

/-- The quadratic coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₂ :
    (W.toCharNeTwoNF • W).a₂ = W.a₂ + (⅟2 * W.a₁) ^ 2 := by
  simp only [variableChange_a₂, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₁ ^ 2 * ⅟(2 : R)) * mul_invOf_self (2 : R)

/-- The linear coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₄ :
    (W.toCharNeTwoNF • W).a₄ = W.a₄ + ⅟2 * W.a₁ * W.a₃ := by
  simp only [variableChange_a₄, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₁ * W.a₃ * ⅟(2 : R)) * mul_invOf_self (2 : R)

/-- The constant coefficient after completing the square. -/
@[simp]
theorem toCharNeTwoNF_a₆ :
    (W.toCharNeTwoNF • W).a₆ = W.a₆ + (⅟2 * W.a₃) ^ 2 := by
  simp only [variableChange_a₆, toCharNeTwoNF, inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -(W.a₃ ^ 2 * ⅟(2 : R)) * mul_invOf_self (2 : R)

end ToCharNeTwoNF

/-! ### Changes of variables between normal forms

The coefficients `a₁` and `a₃` of `C • W` are `u⁻¹ · 2s` and `u⁻³ · 2t` when `W` is in
characteristic-≠-2 normal form, so if `C • W` is as well and `2` is a non-zero-divisor then
`s = t = 0`. When both `W` and `C • W` are short, `a₂` is `u⁻² · 3r`, so `3r = 0` and
`a₄ ↦ u⁻⁴ a₄`; if `3` is also a non-zero-divisor then `r = 0` and `C` is the scaling
`(x, y) ↦ (u²x, u³y)`. -/

section CharNeTwoNF

variable (C : VariableChange R) [W.IsCharNeTwoNF] [(C • W).IsCharNeTwoNF]
include W

/-- A change of variables between characteristic-≠-2 normal forms has `s = 0`, when `2` is a
non-zero-divisor. -/
lemma VariableChange.s_eq_zero_of_isCharNeTwoNF (h2 : IsRegular (2 : R)) : C.s = 0 := by
  have h := (C • W).a₁_of_isCharNeTwoNF
  rw [variableChange_a₁, W.a₁_of_isCharNeTwoNF, C.u⁻¹.isUnit.mul_right_eq_zero] at h
  exact h2.left (by simp only [mul_zero]; linear_combination h)

/-- A change of variables between characteristic-≠-2 normal forms has `t = 0`, when `2` is a
non-zero-divisor. -/
lemma VariableChange.t_eq_zero_of_isCharNeTwoNF (h2 : IsRegular (2 : R)) : C.t = 0 := by
  have h := (C • W).a₃_of_isCharNeTwoNF
  rw [variableChange_a₃, W.a₁_of_isCharNeTwoNF, W.a₃_of_isCharNeTwoNF,
    (C.u⁻¹.isUnit.pow 3).mul_right_eq_zero] at h
  exact h2.left (by simp only [mul_zero]; linear_combination h)

end CharNeTwoNF

section ShortNF

variable (C : VariableChange R) [W.IsShortNF] [(C • W).IsShortNF]
include W

/-- A change of variables between short normal forms has `3 * r = 0`, when `2` is a
non-zero-divisor. -/
lemma VariableChange.three_mul_r_eq_zero_of_isShortNF (h2 : IsRegular (2 : R)) :
    3 * C.r = 0 := by
  have h := (C • W).a₂_of_isShortNF
  rw [variableChange_a₂, W.a₁_of_isShortNF, W.a₂_of_isShortNF,
    C.s_eq_zero_of_isCharNeTwoNF W h2, (C.u⁻¹.isUnit.pow 2).mul_right_eq_zero] at h
  simpa using h

/-- A change of variables between short normal forms has `r = 0`, when `2` and `3` are
non-zero-divisors. -/
lemma VariableChange.r_eq_zero_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    C.r = 0 :=
  h3.left (by simpa using C.three_mul_r_eq_zero_of_isShortNF W h2)

/-- **A change of variables between short normal forms is a scaling** `(x, y) ↦ (u²x, u³y)`, when
`2` and `3` are non-zero-divisors. -/
lemma VariableChange.eq_mk_u_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    C = ⟨C.u, 0, 0, 0⟩ := by
  ext
  · rfl
  · exact C.r_eq_zero_of_isShortNF W h2 h3
  · exact C.s_eq_zero_of_isCharNeTwoNF W h2
  · exact C.t_eq_zero_of_isCharNeTwoNF W h2

/-- Between short normal forms, a change of variables scales `a₄` by `u⁻⁴`, when `2` is a
non-zero-divisor. -/
@[simp]
lemma variableChange_a₄_of_isShortNF (h2 : IsRegular (2 : R)) :
    (C • W).a₄ = C.u⁻¹ ^ 4 * W.a₄ := by
  rw [variableChange_a₄, C.s_eq_zero_of_isCharNeTwoNF W h2, C.t_eq_zero_of_isCharNeTwoNF W h2,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  linear_combination (C.u⁻¹ ^ 4 * C.r : R) * C.three_mul_r_eq_zero_of_isShortNF W h2

/-- Between short normal forms, a change of variables scales `a₆` by `u⁻⁶`, when `2` and `3` are
non-zero-divisors. -/
@[simp]
lemma variableChange_a₆_of_isShortNF (h2 : IsRegular (2 : R)) (h3 : IsRegular (3 : R)) :
    (C • W).a₆ = C.u⁻¹ ^ 6 * W.a₆ := by
  rw [variableChange_a₆, C.r_eq_zero_of_isShortNF W h2 h3, C.t_eq_zero_of_isCharNeTwoNF W h2,
    W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  ring

end ShortNF

/-- With `a₃ = a₄ = 0` and `T² + a₁ T - a₂ = (T - α) (T - β)`, the Weierstrass equation reads
`(y - α x) (y - β x) = x³ + a₆`. The constant coefficient is arbitrary and the roots may
coincide. -/
theorem Affine.equation_iff_mul (W : Affine R) {α β : R} (h₁ : W.a₁ = -(α + β))
    (h₂ : W.a₂ = -(α * β)) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (x y : R) :
    W.Equation x y ↔ (y - α * x) * (y - β * x) = x ^ 3 + W.a₆ := by
  rw [equation_iff, h₁, h₂, h₃, h₄]
  constructor <;> intro h <;> linear_combination h

/-- **In characteristic-≠-2 normal form, an affine point is killed by `2` iff `y = 0`.** Negation
is `(x, y) ↦ (x, -y)`, so `2 • (x, y) = 0` reads `y = -y`, i.e. `2y = 0`; when `2 ≠ 0`, this is
equivalent to `y = 0`. -/
theorem Affine.Point.two_nsmul_some_eq_zero_iff {F : Type*} [Field F] [DecidableEq F]
    {W : Affine F} [W.IsCharNeTwoNF] (h2 : (2 : F) ≠ 0)
    {x y : F} (hns : W.Nonsingular x y) :
    2 • Point.some x y hns = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp only [true_and, Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
  rw [← add_eq_zero_iff_eq_neg, ← two_mul, mul_eq_zero, or_iff_right h2]

end WeierstrassCurve
