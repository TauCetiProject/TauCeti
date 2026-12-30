/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Points of diagonalizable groups from characters

For a commutative semiring `R`, a monoid `G`, and an `R`-algebra `A`
(not necessarily commutative), every character `χ : G →* Aˣ` extends by `MonoidAlgebra.lift`
to an `R`-algebra homomorphism
`TauCeti.DiagonalizableGroup.point χ : R[G] →ₐ[R] A`.

Separating this lightweight construction from
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic` allows ordinary group-ring character
evaluation (`TauCeti.Algebra.MonoidAlgebra.CharEval.Basic`) to reuse `DiagonalizableGroup.point`
without importing Hopf algebra or Laurent polynomial machinery.

## Main definitions

* `TauCeti.DiagonalizableGroup.point`: the `R[G]`-point extending a character of `G`.

## Main results

* `TauCeti.DiagonalizableGroup.point_apply`: the value of `point` as a sum over the coefficients.
* `TauCeti.DiagonalizableGroup.point_single` and `TauCeti.DiagonalizableGroup.point_single_one`:
  values of `point` on group-algebra basis elements.
* `TauCeti.DiagonalizableGroup.comp_point`: `point` is natural in the value algebra.
-/

public section

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {G : Type w}
variable [CommSemiring R] [Semiring A] [Algebra R A] [Monoid G]

/-- The algebra map from `R[G]` corresponding to a unit-valued character of the monoid `G`.
It is the algebra map extending `χ` via the universal property of the monoid algebra; it sends
`single g r` to `r • χ g`. -/
noncomputable def point (χ : G →* Aˣ) : MonoidAlgebra R G →ₐ[R] A :=
  MonoidAlgebra.lift R A G ((Units.coeHom A).comp χ)

/-- The value at `w` of the point associated to a character `χ` is `∑ w_g χ(g)`, for the
coefficients `w_g` of `w`. -/
theorem point_apply (χ : G →* Aˣ) (w : MonoidAlgebra R G) :
    point χ w = w.coeff.sum fun g a ↦ algebraMap R A a * χ g :=
  MonoidAlgebra.lift_apply' _ _

/-- The point associated to a character sends `single g r` to `r • χ g`. -/
@[simp]
theorem point_single (χ : G →* Aˣ) (g : G) (r : R) :
    point (R := R) χ (MonoidAlgebra.single g r) = r • (χ g : A) := by
  rw [point, MonoidAlgebra.lift_single, MonoidHom.coe_comp, Function.comp_apply,
    Units.coeHom_apply]

/-- The point associated to a character sends the group-like `single g 1` to `χ g`. -/
theorem point_single_one (χ : G →* Aˣ) (g : G) :
    point (R := R) χ (MonoidAlgebra.single g 1) = (χ g : A) := by
  rw [point_single, one_smul]

/-- The point of a character is natural in the value algebra: composition with an `R`-algebra map
sends the point of `χ` to the point of the image of `χ` on the units. -/
theorem comp_point {B : Type*} [Semiring B] [Algebra R B] (φ : A →ₐ[R] B) (χ : G →* Aˣ) :
    φ.comp (point (R := R) χ) = point ((Units.map (φ : A →* B)).comp χ) :=
  MonoidAlgebra.algHom_ext (fun g ↦ by simp) (by ext)

end DiagonalizableGroup

end TauCeti
