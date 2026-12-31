/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import TauCeti.Algebra.Polynomial.Reverse

/-!
# The substitution `X ↦ 1 / X` between localizations of a polynomial ring

Let `f` be a polynomial over a commutative semiring `R` of degree at most `N`, and let
`g = X ^ N f(1 / X)` be its reflection `Polynomial.reflect N f`. In a localization `A` of `R[X]`
away from `X * f` the variable `X` is a unit, with inverse `f / (X f)` (`Polynomial.awayInvX`).
Substituting this inverse for `X` gives an `R`-algebra isomorphism

`R[X, 1 / (X f)] ≃ₐ[R] R[X, 1 / (X g)]`,  `X ↦ 1 / X`,

(`Polynomial.awayReflectEquiv`), whose inverse is the same construction with `f` and `g`
exchanged. The reason is that `f(1 / X) = X⁻ᴺ g(X)` (`Polynomial.aeval_awayInvX_of_reflect_eq`),
so the image of `X * f` is a unit in `R[X, 1 / (X g)]`.

Geometrically, on the projective line `ℙ¹_R` with coordinate `X` on one standard chart and
`u = 1 / X` on the other, both rings describe the same open subset: the complement of `0`, `∞`
and the zeros of `f`, which are the zeros of `g` in the coordinate `u`. For `f = 1` and `N = 0`
both rings are Laurent polynomial rings, and the isomorphism corresponds to the inversion
`LaurentPolynomial.invert`. For `f = X ^ 2 + a X + b` and `N = 2` the reflection is
`1 + a X + b X ^ 2` (`TauCeti.reflect_two_X_sq_add_C_mul_X_add_C`), and the isomorphism
identifies the parts of the two charts of the projective line on which the normalization map of
the quadratic pinching cubic `TauCeti.pinchCubic a b` has the forms `[q(t) : t q(t) : 1]` and
`[u : 1 : u ^ 3 / Q∞(u)]`, away from the pinched points and the two coordinate points.

Everything works over an arbitrary commutative semiring: no domain, reducedness or nontriviality
assumption is made, and `f` may have degree less than `N` or vanish. When `f = 0`, both
localizations are the zero ring.

## Main definitions

* `Polynomial.awayInvX f A`: the inverse `f / (X f)` of `X` in a localization `A` of `R[X]` away
  from `X * f`.
* `Polynomial.awayReflect A B hf hg`: the `R`-algebra map `A → B` sending `X` to `1 / X`, from a
  localization `A` away from `X * f` to a localization `B` away from `X * g`, for `g` the
  reflection of `f`.
* `Polynomial.awayReflectEquiv A B hf hg`: the same map as an `R`-algebra isomorphism.

## Main results

* `Polynomial.algebraMap_X_mul_awayInvX`: `X * awayInvX f A = 1`.
* `Polynomial.awayInvX_eq_iff`: `awayInvX f A` is the only inverse of `X`.
* `Polynomial.aeval_awayInvX_of_reflect_eq`: `f(1 / X) = X⁻ᴺ g(X)` in `B`.
* `Polynomial.awayReflect_algebraMap`, `Polynomial.awayReflect_awayInvX`: the map sends a
  polynomial `p` to `p(1 / X)`, and `1 / X` to `X`.
* `Polynomial.awayReflect_comp_awayReflect`: the maps in the two directions are mutually inverse.
* `Polynomial.awayReflectEquiv_symm`: the inverse isomorphism is the one with `f` and `g`
  exchanged.
* `Polynomial.awayReflectEquiv_algebraMap`, `Polynomial.awayReflectEquiv_awayInvX`,
  `Polynomial.awayReflectEquiv_symm_algebraMap`, `Polynomial.awayReflectEquiv_symm_awayInvX`:
  the isomorphism and its inverse on polynomials and on `1 / X`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the one-component conductor square and Proposition 3.2).
-/

public section

noncomputable section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommSemiring R]

section awayInvX

variable (f : R[X]) (A : Type*) [CommSemiring A] [Algebra R[X] A] [IsLocalization.Away (X * f) A]

/-- The inverse `f / (X f)` of the variable `X` in a localization `A` of `R[X]` away from
`X * f`. -/
def awayInvX : A :=
  algebraMap R[X] A f * IsLocalization.Away.invSelf (X * f)

theorem awayInvX_def :
    awayInvX f A = algebraMap R[X] A f * IsLocalization.Away.invSelf (X * f) :=
  (rfl)

@[simp]
theorem algebraMap_X_mul_awayInvX : algebraMap R[X] A X * awayInvX f A = 1 := by
  rw [awayInvX_def, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf]

@[simp]
theorem awayInvX_mul_algebraMap_X : awayInvX f A * algebraMap R[X] A X = 1 := by
  rw [mul_comm, algebraMap_X_mul_awayInvX]

/-- The inverse of `X` is unique: `awayInvX f A` is the only element whose product with `X` is
one. -/
theorem awayInvX_eq_iff {y : A} : awayInvX f A = y ↔ algebraMap R[X] A X * y = 1 :=
  ⟨fun h ↦ h ▸ algebraMap_X_mul_awayInvX f A,
    left_inv_eq_right_inv (awayInvX_mul_algebraMap_X f A)⟩

theorem isUnit_awayInvX : IsUnit (awayInvX f A) :=
  .of_mul_eq_one _ (awayInvX_mul_algebraMap_X f A)

end awayInvX

variable {f g : R[X]} {N : ℕ}

section aeval

variable (B : Type*) [CommSemiring B] [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
  [IsLocalization.Away (X * g) B]

/-- **Evaluation at `1 / X`.** If `g` is the reflection of `f` at a bound `N` on its degree, then
in a localization `B` of `R[X]` away from `X * g`, evaluating `f` at the inverse `v` of `X` gives
`f(v) = v ^ N g(X)`. -/
theorem aeval_awayInvX_of_reflect_eq (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    aeval (awayInvX g B) f = awayInvX g B ^ N * algebraMap R[X] B g := by
  let _ : Invertible (awayInvX g B) :=
    ⟨algebraMap R[X] B X, algebraMap_X_mul_awayInvX g B, awayInvX_mul_algebraMap_X g B⟩
  rw [aeval_def, ← eval₂_reflect_mul_pow (algebraMap R B) (awayInvX g B) N f hf, hg, mul_comm,
    invOf_eq_left_inv (algebraMap_X_mul_awayInvX g B)]
  congr 1
  simpa using eval₂_algebraMap_X g (IsScalarTower.toAlgHom R R[X] B)

/-- If `g` is the reflection of `f` at a bound on its degree, the image of `X * f` under the
substitution `X ↦ 1 / X` is a unit in a localization of `R[X]` away from `X * g`. -/
theorem isUnit_aeval_awayInvX_X_mul (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    IsUnit (aeval (awayInvX g B) (X * f)) := by
  rw [map_mul, aeval_X, aeval_awayInvX_of_reflect_eq B hf hg]
  exact (isUnit_awayInvX g B).mul <| ((isUnit_awayInvX g B).pow N).mul <|
    IsLocalization.Away.isUnit_of_dvd (X * g) (dvd_mul_left g X)

end aeval

section awayReflect

variable (A B : Type*) [CommSemiring A] [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A]
  [IsLocalization.Away (X * f) A] [CommSemiring B] [Algebra R B] [Algebra R[X] B]
  [IsScalarTower R R[X] B] [IsLocalization.Away (X * g) B]

/-- **The substitution `X ↦ 1 / X`** from a localization `A` of `R[X]` away from `X * f` to a
localization `B` of `R[X]` away from `X * g`, where `g` is the reflection of `f` at a bound `N` on
its degree. It sends a polynomial `p` to `p(1 / X)` (`Polynomial.awayReflect_algebraMap`). -/
def awayReflect (hf : f.natDegree ≤ N) (hg : reflect N f = g) : A →ₐ[R] B :=
  IsLocalization.Away.liftAlgHom (X * f) (isUnit_aeval_awayInvX_X_mul B hf hg)

@[simp]
theorem awayReflect_algebraMap (hf : f.natDegree ≤ N) (hg : reflect N f = g) (p : R[X]) :
    awayReflect A B hf hg (algebraMap R[X] A p) = aeval (awayInvX g B) p := by
  simp [awayReflect]

/-- The substitution sends `X` to `1 / X`. -/
theorem awayReflect_algebraMap_X (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    awayReflect A B hf hg (algebraMap R[X] A X) = awayInvX g B := by
  simp

/-- The substitution sends `1 / X` to `X`. -/
@[simp]
theorem awayReflect_awayInvX (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    awayReflect A B hf hg (awayInvX f A) = algebraMap R[X] B X := by
  have h := congrArg (awayReflect A B hf hg) (algebraMap_X_mul_awayInvX f A)
  rw [map_mul, map_one, awayReflect_algebraMap_X] at h
  exact (left_inv_eq_right_inv (algebraMap_X_mul_awayInvX g B) h).symm

/-- **The substitutions `X ↦ 1 / X` in the two directions are mutually inverse.** The hypotheses
`hg'` and `hf'` follow from `hf` and `hg`; they are arguments so that the statement can name the
map in the other direction. -/
theorem awayReflect_comp_awayReflect (hf : f.natDegree ≤ N) (hg : reflect N f = g)
    (hg' : g.natDegree ≤ N) (hf' : reflect N g = f) :
    (awayReflect B A hg' hf').comp (awayReflect A B hf hg) = AlgHom.id R A := by
  refine IsLocalization.algHom_ext (Submonoid.powers (X * f)) (Polynomial.algHom_ext ?_)
  simp [Algebra.algHom]

/-- **The substitution `X ↦ 1 / X` as an isomorphism** `R[X, 1 / (X f)] ≃ₐ[R] R[X, 1 / (X g)]`,
for `g` the reflection of `f` at a bound `N` on its degree. Its inverse is the same construction
with `f` and `g` exchanged (`Polynomial.awayReflectEquiv_symm`). -/
def awayReflectEquiv (hf : f.natDegree ≤ N) (hg : reflect N f = g) : A ≃ₐ[R] B :=
  have hg' : g.natDegree ≤ N := hg ▸ natDegree_reflect_le_of_natDegree_le hf
  have hf' : reflect N g = f := hg ▸ reflect_reflect
  AlgEquiv.ofAlgHom (awayReflect A B hf hg) (awayReflect B A hg' hf')
    (awayReflect_comp_awayReflect B A hg' hf' hf hg)
    (awayReflect_comp_awayReflect A B hf hg hg' hf')

theorem coe_awayReflectEquiv (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    ⇑(awayReflectEquiv A B hf hg) = awayReflect A B hf hg :=
  (rfl)

/-- The inverse of the substitution `X ↦ 1 / X` is the substitution in the other direction. The
hypotheses `hg'` and `hf'` follow from `hf` and `hg`; they are arguments so that the statement can
name the isomorphism in the other direction. -/
theorem awayReflectEquiv_symm (hf : f.natDegree ≤ N) (hg : reflect N f = g)
    (hg' : g.natDegree ≤ N) (hf' : reflect N g = f) :
    (awayReflectEquiv A B hf hg).symm = awayReflectEquiv B A hg' hf' :=
  (rfl)

@[simp]
theorem awayReflectEquiv_algebraMap (hf : f.natDegree ≤ N) (hg : reflect N f = g) (p : R[X]) :
    awayReflectEquiv A B hf hg (algebraMap R[X] A p) = aeval (awayInvX g B) p :=
  awayReflect_algebraMap A B hf hg p

@[simp]
theorem awayReflectEquiv_awayInvX (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    awayReflectEquiv A B hf hg (awayInvX f A) = algebraMap R[X] B X :=
  awayReflect_awayInvX A B hf hg

@[simp]
theorem awayReflectEquiv_symm_algebraMap (hf : f.natDegree ≤ N) (hg : reflect N f = g)
    (p : R[X]) :
    (awayReflectEquiv A B hf hg).symm (algebraMap R[X] B p) = aeval (awayInvX f A) p := by
  rw [awayReflectEquiv_symm A B hf hg (hg ▸ natDegree_reflect_le_of_natDegree_le hf)
    (hg ▸ reflect_reflect), awayReflectEquiv_algebraMap]

@[simp]
theorem awayReflectEquiv_symm_awayInvX (hf : f.natDegree ≤ N) (hg : reflect N f = g) :
    (awayReflectEquiv A B hf hg).symm (awayInvX g B) = algebraMap R[X] A X := by
  rw [awayReflectEquiv_symm A B hf hg (hg ▸ natDegree_reflect_le_of_natDegree_le hf)
    (hg ▸ reflect_reflect), awayReflectEquiv_awayInvX]

end awayReflect

end Polynomial
