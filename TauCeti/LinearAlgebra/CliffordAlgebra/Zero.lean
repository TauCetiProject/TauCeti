/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Clifford algebras of zero-dimensional modules

The Clifford algebra of a subsingleton module consists only of scalars. This file records the
canonical algebra equivalence with the coefficient ring and the resulting elementary behavior of
the grading and reversal. These statements let low-dimensional Clifford-group calculations handle
dimension zero without choosing a concrete model for the zero module.

The equivalence generalizes Mathlib's `CliffordAlgebraRing.equiv` from its concrete zero quadratic
form on `Unit` to any subsingleton module.

## Main results

* `CliffordAlgebra.equivOfSubsingleton` identifies a zero-dimensional Clifford algebra with its
  coefficient ring.
* `CliffordAlgebra.algebraMap_surjective_of_subsingleton` says that every element is a scalar.
* `CliffordAlgebra.even_eq_top_of_subsingleton` says that every element is even.
* `CliffordAlgebra.reverse_eq_self_of_subsingleton` says that reversal is the identity.
* `CliffordAlgebra.unitsEquivOfSubsingleton` identifies Clifford units with scalar units.
* `CliffordAlgebra.subsingleton_subalgebra_of_subsingleton`: a zero-dimensional Clifford algebra
  has no proper subalgebras, so there is at most one `R`-algebra map out of it and at most one
  `R`-algebra equivalence into or out of it.
-/

public section

namespace CliffordAlgebra

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M)

/-- The Clifford algebra of a quadratic form on a subsingleton module is canonically isomorphic
to the coefficient ring. -/
noncomputable def equivOfSubsingleton [Subsingleton M] : CliffordAlgebra Q ≃ₐ[R] R :=
  (equivOfIsometry <| QuadraticMap.IsometryEquiv.mk
    (LinearEquiv.ofSubsingleton M Unit) fun x => by
      rw [Subsingleton.elim x 0, map_zero]
      simp).trans CliffordAlgebraRing.equiv

/-- The inverse zero-dimensional Clifford equivalence is the scalar inclusion. -/
@[simp]
theorem equivOfSubsingleton_symm_apply [Subsingleton M] (r : R) :
    (equivOfSubsingleton Q).symm r = algebraMap R (CliffordAlgebra Q) r := by
  apply (equivOfSubsingleton Q).injective
  simp

/-- Every vector has zero image in the Clifford algebra of a subsingleton module. -/
@[simp]
theorem ι_eq_zero_of_subsingleton [Subsingleton M] (x : M) : ι Q x = 0 := by
  rw [Subsingleton.elim x 0, map_zero]

/-- Every element of a zero-dimensional Clifford algebra is a scalar. -/
theorem algebraMap_surjective_of_subsingleton [Subsingleton M] :
    Function.Surjective (algebraMap R (CliffordAlgebra Q)) := fun x ↦
  ⟨equivOfSubsingleton Q x, by rw [← equivOfSubsingleton_symm_apply, AlgEquiv.symm_apply_apply]⟩

/-- A zero-dimensional Clifford algebra has no proper subalgebras, since every element is a
scalar. Through Mathlib's `AlgHom.subsingleton`, `AlgEquiv.subsingleton_left` and
`AlgEquiv.subsingleton_right`, there is then at most one `R`-algebra map out of
`CliffordAlgebra Q`, and at most one `R`-algebra equivalence into or out of it. -/
instance subsingleton_subalgebra_of_subsingleton [Subsingleton M] :
    Subsingleton (Subalgebra R (CliffordAlgebra Q)) :=
  subsingleton_of_bot_eq_top
    (Algebra.surjective_algebraMap_iff.1 (algebraMap_surjective_of_subsingleton Q)).symm

/-- Every element of a zero-dimensional Clifford algebra is even. -/
theorem even_eq_top_of_subsingleton [Subsingleton M] : even Q = ⊤ :=
  Subsingleton.elim _ _

/-- Reversal is the identity on a zero-dimensional Clifford algebra. -/
@[simp]
theorem reverse_eq_self_of_subsingleton [Subsingleton M] (x : CliffordAlgebra Q) :
    reverse x = x := by
  obtain ⟨r, rfl⟩ := algebraMap_surjective_of_subsingleton Q x
  exact reverse.commutes r

/-- Units of a zero-dimensional Clifford algebra are canonically scalar units. -/
noncomputable def unitsEquivOfSubsingleton [Subsingleton M] :
    (CliffordAlgebra Q)ˣ ≃* Rˣ :=
  Units.mapEquiv (equivOfSubsingleton Q).toMulEquiv

/-- The scalar-unit equivalence has the expected underlying scalar value. -/
@[simp]
theorem coe_unitsEquivOfSubsingleton_apply [Subsingleton M] (x : (CliffordAlgebra Q)ˣ) :
    ((unitsEquivOfSubsingleton Q x : Rˣ) : R) = equivOfSubsingleton Q (x : CliffordAlgebra Q) := by
  simp [unitsEquivOfSubsingleton]

/-- The inverse scalar-unit equivalence has the expected underlying Clifford value. -/
@[simp]
theorem coe_unitsEquivOfSubsingleton_symm_apply [Subsingleton M] (u : Rˣ) :
    (((unitsEquivOfSubsingleton Q).symm u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      (equivOfSubsingleton Q).symm (u : R) := by
  simp [unitsEquivOfSubsingleton]

end CliffordAlgebra

end
