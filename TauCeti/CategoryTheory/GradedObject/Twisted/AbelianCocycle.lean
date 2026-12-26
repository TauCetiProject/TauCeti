/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.CategoryTheory.GradedObject.Twisted.Basic

/-!
# Abelian `3`-cocycles and their quadratic forms

Let `I` be a commutative additive monoid and `R` a monoid. The structure only needs `R` to be a
monoid; all derived results (the solved hexagon equations, normalization, the double braiding and
the quadratic form) need `R` to be commutative, as for the units of a commutative ring. An abelian
`3`-cocycle on `I` with values in `Rˣ` is a pair `(ω, c)`: a normalized `3`-cocycle `ω`, the datum
`TauCeti.GradedObject.TwistingCocycle` twisting the associator of `I`-graded objects, together
with a function `c : I → I → Rˣ` satisfying the two hexagon equations
```
ω a b d * c a (b + d) * ω b d a = c a b * ω b a d * c a d
(ω a b d)⁻¹ * c (a + b) d * (ω d a b)⁻¹ = c b d * (ω a d b)⁻¹ * c a d.
```
These are exactly the scalar forms of the two hexagon axioms for the braiding of graded objects
whose associator is twisted by `ω` and whose braiding is multiplied by `c a b` on the summand of
bidegree `(a, b)`: they are what makes `c a b` the scalar braiding `δ_a ⊗ δ_b ⟶ δ_b ⊗ δ_a` of a
braided pointed category.

An abelian `3`-cocycle determines the function `q a = c a a`, its *quadratic form*. Its
polarization `q (a + b) / (q a * q b)` is the symmetric bicharacter `c a b * c b a`, the
*double braiding*, and on a group `q (-a) = q a`. The quadratic form is the invariant by which
braided pointed categories are classified up to braided equivalence ([egno15], Theorem 8.4.12).

## Main definitions

* `TauCeti.GradedObject.AbelianCocycle I R`: an abelian `3`-cocycle on `I` with values in `Rˣ`.
* `TauCeti.GradedObject.AbelianCocycle.bicharacter`: the double braiding
  `(a, b) ↦ c a b * c b a`, bundled as an additive character of `I` with values in the additive
  characters of `I`.
* `TauCeti.GradedObject.AbelianCocycle.quadraticForm`: the self-braiding `a ↦ c a a`.
* `TauCeti.GradedObject.AbelianCocycle.ofBicharacter`: the abelian `3`-cocycle with trivial
  associator given by a function `χ` multiplicative in each variable, with braiding scalars `χ`.

## Main statements

* `TauCeti.GradedObject.AbelianCocycle.c_add_right` and
  `TauCeti.GradedObject.AbelianCocycle.c_add_left`: the hexagon equations, solved for the
  braiding scalar of a sum.
* `TauCeti.GradedObject.AbelianCocycle.bicharacter_comm`: the double braiding is symmetric.
* `TauCeti.GradedObject.AbelianCocycle.quadraticForm_add`: `q (a + b) = q a * q b * b_q a b`,
  so that `b_q` is the polarization of `q` (`bicharacter_apply_eq_div`).
* `TauCeti.GradedObject.AbelianCocycle.quadraticForm_neg`: `q (-a) = q a` on a group.
* `TauCeti.GradedObject.AbelianCocycle.quadraticForm_eq_of_gauge`: abelian `3`-cocycles related
  by a braided gauge have the same quadratic form.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4
-/

public section

namespace TauCeti.GradedObject

/-- An abelian `3`-cocycle on a commutative additive monoid `I` with values in `Rˣ`: a normalized
`3`-cocycle `ω` twisting the associator of `I`-graded objects, together with the scalars `c a b`
of a braiding, subject to the two hexagon equations. On the summand of bidegree `(a, b, d)` the
two sides of each equation are the scalars by which the two sides of the corresponding hexagon
axiom act, with `ω` twisting the associator and `c a b` multiplying the braiding of the summand
of bidegree `(a, b)`. -/
@[ext]
structure AbelianCocycle (I : Type*) [AddCommMonoid I] (R : Type*) [Monoid R]
    extends TwistingCocycle I R where
  /-- The scalar of the braiding on the summand of bidegree `(a, b)`. -/
  c : I → I → Rˣ
  /-- The first hexagon equation, for the braiding of `δ_a` past `δ_b ⊗ δ_d`. -/
  hexagon_forward (a b d : I) :
    ω a b d * c a (b + d) * ω b d a = c a b * ω b a d * c a d
  /-- The second hexagon equation, for the braiding of `δ_a ⊗ δ_b` past `δ_d`. -/
  hexagon_reverse (a b d : I) :
    (ω a b d)⁻¹ * c (a + b) d * (ω d a b)⁻¹ = c b d * (ω a d b)⁻¹ * c a d

namespace AbelianCocycle

variable {I : Type*} [AddCommMonoid I] {R : Type*} [CommMonoid R] (σ : AbelianCocycle I R)

/-- The first hexagon equation, solved for the braiding scalar of `a` with a sum. -/
lemma c_add_right (a b d : I) :
    σ.c a (b + d) = σ.c a b * σ.c a d * σ.ω b a d * (σ.ω a b d)⁻¹ * (σ.ω b d a)⁻¹ := by
  have h := congrArg Additive.ofMul (σ.hexagon_forward a b d)
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at h ⊢
  linear_combination (norm := abel) h

/-- The second hexagon equation, solved for the braiding scalar of a sum with `d`. -/
lemma c_add_left (a b d : I) :
    σ.c (a + b) d = σ.c a d * σ.c b d * σ.ω a b d * σ.ω d a b * (σ.ω a d b)⁻¹ := by
  have h := congrArg Additive.ofMul (σ.hexagon_reverse a b d)
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at h ⊢
  linear_combination (norm := abel) h

/-- The braiding scalars are normalized in the second variable. -/
@[simp]
lemma c_zero_right (a : I) : σ.c a 0 = 1 := by
  simpa using σ.c_add_right a 0 0

/-- The braiding scalars are normalized in the first variable. -/
@[simp]
lemma c_zero_left (d : I) : σ.c 0 d = 1 := by
  simpa using σ.c_add_left 0 0 d

/-- The double braiding `(a, b) ↦ c a b * c b a` of an abelian `3`-cocycle, as an additive
character of `I` with values in the additive characters of `I`, so that it is multiplicative in
each variable. It is symmetric (`bicharacter_comm`), and it is the bicharacter `b_q` associated
with the quadratic form `quadraticForm` (`bicharacter_apply_eq_div`). -/
def bicharacter : AddChar I (AddChar I Rˣ) where
  toFun a :=
    { toFun b := σ.c a b * σ.c b a
      map_zero_eq_one' := by simp
      map_add_eq_mul' b d := by
        rw [σ.c_add_right, σ.c_add_left]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' a b := by
    ext d : 1
    simp only [AddChar.coe_mk, mul_apply]
    rw [σ.c_add_right, σ.c_add_left]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

/-- The double braiding of `a` and `b` is `c a b * c b a`. -/
@[simp]
lemma bicharacter_apply_apply (a b : I) : σ.bicharacter a b = σ.c a b * σ.c b a :=
  (rfl)

/-- The double braiding is symmetric. -/
lemma bicharacter_comm (a b : I) : σ.bicharacter a b = σ.bicharacter b a := by
  simp [mul_comm]

/-- The quadratic form `a ↦ c a a` of an abelian `3`-cocycle: the scalar by which the braiding
acts on `δ_a ⊗ δ_a`. -/
def quadraticForm (a : I) : Rˣ :=
  σ.c a a

/-- The quadratic form at `a` is the braiding scalar `c a a`. -/
lemma quadraticForm_apply (a : I) : σ.quadraticForm a = σ.c a a :=
  (rfl)

/-- The quadratic form is normalized. -/
@[simp]
lemma quadraticForm_zero : σ.quadraticForm 0 = 1 := by
  simp [quadraticForm_apply]

/-- The quadratic form of a sum differs from the product of the values by the double braiding. -/
lemma quadraticForm_add (a b : I) :
    σ.quadraticForm (a + b) = σ.quadraticForm a * σ.quadraticForm b * σ.bicharacter a b := by
  -- The associator scalars from the hexagon equations cancel by the cocycle identity.
  have h := congrArg Additive.ofMul (σ.cocycle a b a b)
  simp only [quadraticForm_apply, bicharacter_apply_apply]
  rw [σ.c_add_left, σ.c_add_right, σ.c_add_right]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at h ⊢
  linear_combination (norm := abel_nf) h

/-- The double braiding is the polarization of the quadratic form. -/
lemma bicharacter_apply_eq_div (a b : I) :
    σ.bicharacter a b = σ.quadraticForm (a + b) / (σ.quadraticForm a * σ.quadraticForm b) := by
  rw [quadraticForm_add, mul_div_cancel_left]

/-- The double braiding of `a` with itself is the square of the quadratic form. -/
lemma bicharacter_apply_self (a : I) : σ.bicharacter a a = σ.quadraticForm a ^ 2 := by
  simp [quadraticForm_apply, sq]

/-- Abelian `3`-cocycles whose braiding scalars are intertwined by a two-cochain `u`,
`u a b * σ.c a b = τ.c a b * u b a`, as for a braided gauge equivalence, have the same quadratic
form. -/
lemma quadraticForm_eq_of_gauge {τ : AbelianCocycle I R} (u : I → I → Rˣ)
    (h : ∀ a b, u a b * σ.c a b = τ.c a b * u b a) : σ.quadraticForm = τ.quadraticForm := by
  ext1 a
  simpa [quadraticForm_apply, mul_comm (u a a)] using h a a

/-- Abelian `3`-cocycles whose braiding scalars are intertwined by a two-cochain `u`,
`u a b * σ.c a b = τ.c a b * u b a`, as for a braided gauge equivalence, have the same double
braiding. -/
lemma bicharacter_eq_of_gauge {τ : AbelianCocycle I R} (u : I → I → Rˣ)
    (h : ∀ a b, u a b * σ.c a b = τ.c a b * u b a) : σ.bicharacter = τ.bicharacter := by
  ext a b : 2
  simp only [bicharacter_apply_eq_div, quadraticForm_eq_of_gauge σ u h]

/-- The abelian `3`-cocycle with trivial associator and braiding scalars `c a b = χ a b`, given
by an additive character `χ` of `I` with values in the additive characters of `I`, that is, a
function multiplicative in each variable. For `I = ZMod 2` and the bicharacter with
`χ 1 1 = -1` over a commutative ring, the braided category it defines is that of super modules. -/
def ofBicharacter (χ : AddChar I (AddChar I Rˣ)) : AbelianCocycle I R where
  ω _ _ _ := 1
  cocycle _ _ _ _ := by simp
  ω_zero _ _ := rfl
  c a b := χ a b
  hexagon_forward a b d := by simp [AddChar.map_add_eq_mul]
  hexagon_reverse a b d := by simp [AddChar.map_add_eq_mul, mul_comm]

/-- The abelian `3`-cocycle given by a bicharacter has trivial associator. -/
@[simp]
lemma ofBicharacter_ω (χ : AddChar I (AddChar I Rˣ)) (a b d : I) :
    (ofBicharacter χ).ω a b d = 1 :=
  (rfl)

/-- The braiding scalars of the abelian `3`-cocycle given by a bicharacter `χ` are its values. -/
@[simp]
lemma ofBicharacter_c (χ : AddChar I (AddChar I Rˣ)) (a b : I) :
    (ofBicharacter χ).c a b = χ a b :=
  (rfl)

/-- The quadratic form of the abelian `3`-cocycle given by a bicharacter `χ` is `a ↦ χ a a`. -/
@[simp]
lemma quadraticForm_ofBicharacter (χ : AddChar I (AddChar I Rˣ)) (a : I) :
    (ofBicharacter χ).quadraticForm a = χ a a :=
  (rfl)

end AbelianCocycle

namespace AbelianCocycle

variable {I : Type*} [AddCommGroup I] {R : Type*} [CommMonoid R] (σ : AbelianCocycle I R)

/-- On a group, the quadratic form of an abelian `3`-cocycle is even. -/
@[simp]
lemma quadraticForm_neg (a : I) : σ.quadraticForm (-a) = σ.quadraticForm a := by
  have h := σ.quadraticForm_add a (-a)
  rw [add_neg_cancel, quadraticForm_zero, AddChar.map_neg_eq_inv,
    bicharacter_apply_self] at h
  have h' := congrArg Additive.ofMul h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one] at h' ⊢
  linear_combination (norm := abel) -h'

end AbelianCocycle

end TauCeti.GradedObject
