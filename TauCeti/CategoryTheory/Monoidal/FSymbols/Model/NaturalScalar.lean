/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic

/-!
# Natural endomorphisms of the identity functor of the model of F-symbols

A natural endomorphism of the identity functor of the model category of pre-F-symbols acts on the
grade-`a` component of every object by one scalar `η a`, the scalar by which it acts on
`TauCeti.FSymbols.Model.simple P a`, and every family `η : ι → R` occurs. The tensor product plays
no role here; the monoidal automorphisms are treated in
`TauCeti.CategoryTheory.Monoidal.FSymbols.Model.MonoidalAut`.

## Main definitions

* `TauCeti.FSymbols.Model.naturalScalar`: the scalars of a natural endomorphism of the identity.
* `TauCeti.FSymbols.Model.naturalEndEquiv`: the isomorphism of monoids between the natural
  endomorphisms of the identity functor and the families `ι → R`.
* `TauCeti.FSymbols.Model.naturalAutEquiv`: the isomorphism of groups between the natural
  automorphisms of the identity functor and the families `ι → Rˣ`.
* `TauCeti.FSymbols.Model.scaleIso`: the natural automorphism of the identity functor given by a
  family of units.

## Main results

* `TauCeti.FSymbols.Model.app_apply_eq_diagonal`: a natural endomorphism of the identity is given
  by its scalars.

## References

The construction is adapted from the scalars of the automorphisms in
`TauCeti.VecTwisted.monoidalAutCharacterEquiv`
(`TauCeti.CategoryTheory.GradedObject.VecTwisted.MonoidalAut`), where the grading is by a monoid.
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u v

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : PreFSymbols R N}

/-- The scalars of a natural endomorphism of the identity functor of the model: `naturalScalar α a`
is the scalar by which `α` acts on `simple P a`. -/
def naturalScalar (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (a : ι) : R :=
  α.app (simple P a) a (default : (simple P a).basis a) (default : (simple P a).basis a)

/-- `naturalScalar α a` is the matrix entry of `α` on `simple P a`. -/
theorem naturalScalar_def (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (a : ι) :
    naturalScalar α a =
      α.app (simple P a) a (default : (simple P a).basis a) (default : (simple P a).basis a) :=
  (rfl)

/-- **Natural endomorphisms of the identity functor of the model are given by scalars**: on the
grade-`a` component of every object, `α` is multiplication by `naturalScalar α a`. -/
theorem app_apply_eq_diagonal (α : 𝟭 (Model P) ⟶ 𝟭 (Model P)) (X : Model P) (a : ι) :
    α.app X a = diagonal fun _ : X.basis a ↦ naturalScalar α a := by
  refine Matrix.ext fun (x : X.basis a) (y : X.basis a) ↦ ?_
  -- Naturality for the inclusion of the summand spanned by `x`, in the entry `(default, y)`.
  have h := congr_apply (X := simple P a) (Y := X) (α.naturality (incl X ⟨a, x⟩)) a default y
  simpa [Matrix.mul_apply, incl_apply, naturalScalar_def, diagonal_apply, eq_comm] using h

/-- Natural endomorphisms of the identity functor of the model with the same scalars are equal. -/
theorem naturalScalar_injective :
    Function.Injective (naturalScalar : (𝟭 (Model P) ⟶ 𝟭 (Model P)) → ι → R) := by
  intro α β h
  ext X : 2
  refine hom_ext (X := X) (Y := X) fun a ↦ ?_
  rw [app_apply_eq_diagonal, app_apply_eq_diagonal, h]

@[simp]
theorem naturalScalar_id : naturalScalar (𝟙 (𝟭 (Model P))) = 1 := by
  funext a
  exact one_apply_eq (α := R) (default : (simple P a).basis a)

@[simp]
theorem naturalScalar_comp (α β : 𝟭 (Model P) ⟶ 𝟭 (Model P)) :
    naturalScalar (α ≫ β) = naturalScalar α * naturalScalar β := by
  funext a
  exact (Matrix.mul_apply (α := R) (m := (simple P a).basis a)).trans
    (Fintype.sum_unique (ι := (simple P a).basis a) _)

/-- The natural endomorphism of the identity functor that multiplies the component of each grade
`a` by `η a`. -/
private def scale (η : ι → R) : 𝟭 (Model P) ⟶ 𝟭 (Model P) where
  app X a := scalar (X.basis a) (η a)
  naturality _ _ f := funext fun a ↦ (scalar_comm (η a) (Commute.all _) (f a)).symm

private theorem naturalScalar_scale (η : ι → R) : naturalScalar (scale (P := P) η) = η :=
  funext fun a ↦ diagonal_apply_eq (n := (simple P a).basis a) _ _

variable (P) in
/-- **The natural endomorphisms of the identity functor of the model** are the families of scalars
`ι → R`. -/
def naturalEndEquiv : End (𝟭 (Model P)) ≃* (ι → R) where
  toFun α := naturalScalar α.asHom
  invFun η := .of (scale η)
  left_inv α := congrArg End.of (naturalScalar_injective (naturalScalar_scale _))
  right_inv := naturalScalar_scale
  map_mul' α β := by rw [End.mul_asHom, naturalScalar_comp, mul_comm]

@[simp]
theorem naturalEndEquiv_apply (α : End (𝟭 (Model P))) :
    naturalEndEquiv P α = naturalScalar α.asHom :=
  (rfl)

@[simp]
theorem naturalScalar_naturalEndEquiv_symm (η : ι → R) :
    naturalScalar ((naturalEndEquiv P).symm η).asHom = η :=
  naturalScalar_scale η

variable (P) in
/-- **The natural automorphisms of the identity functor of the model** are the families of units
`ι → Rˣ`. -/
def naturalAutEquiv : Aut (𝟭 (Model P)) ≃* (ι → Rˣ) :=
  (Aut.unitsEndEquivAut _).symm.trans ((Units.mapEquiv (naturalEndEquiv P)).trans MulEquiv.piUnits)

@[simp]
theorem naturalAutEquiv_apply_val (α : Aut (𝟭 (Model P))) (a : ι) :
    (naturalAutEquiv P α a : R) = naturalScalar α.asIso.hom a :=
  (rfl)

/-- The natural automorphism of the identity functor of the model that multiplies the component of
each grade `a` by the unit `η a`. -/
def scaleIso (η : ι → Rˣ) : 𝟭 (Model P) ≅ 𝟭 (Model P) :=
  ((naturalAutEquiv P).symm η).asIso

@[simp]
theorem naturalAutEquiv_symm_asIso (η : ι → Rˣ) :
    ((naturalAutEquiv P).symm η).asIso = scaleIso η :=
  (rfl)

@[simp]
theorem naturalScalar_scaleIso_hom (η : ι → Rˣ) (a : ι) :
    naturalScalar (scaleIso (P := P) η).hom a = η a := by
  rw [← naturalAutEquiv_symm_asIso, ← naturalAutEquiv_apply_val, MulEquiv.apply_symm_apply]

@[simp]
theorem naturalScalar_scaleIso_inv (η : ι → Rˣ) (a : ι) :
    naturalScalar (scaleIso (P := P) η).inv a = ↑(η a)⁻¹ := by
  have h := congrFun (naturalScalar_comp (scaleIso (P := P) η).hom (scaleIso η).inv) a
  rw [Iso.hom_inv_id, naturalScalar_id, Pi.mul_apply, naturalScalar_scaleIso_hom] at h
  exact (Units.inv_eq_of_mul_eq_one_right h.symm).symm

end TauCeti.FSymbols.Model
