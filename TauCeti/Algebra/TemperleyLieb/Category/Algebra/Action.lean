/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Algebra.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.TensorPow
public import TauCeti.CategoryTheory.Linear.Conj

/-!
# The action of the Temperley–Lieb algebras on tensor powers

Let `F` be a strong monoidal functor from the Temperley–Lieb category `TauCeti.TLCat R δ` to an
`R`-linear monoidal category, and let `e` be an isomorphism from its value on `of 1` to an object
`V`. If `F` is additive and `R`-linear, then the action of `F` on the endomorphisms of `of n`,
transported along the isomorphism `CategoryTheory.Functor.temperleyLiebObjIso` from `F.obj (of n)`
to the `n`-th tensor power of `V`, is an algebra homomorphism from the diagram algebra
`TauCeti.TLAlg R δ n` to the endomorphisms of this tensor power.

## Main definitions

* `CategoryTheory.Functor.temperleyLiebAlgHom`: the action of the diagram algebra on the tensor
  power.
-/

public section

open TauCeti TauCeti.TLCat

namespace CategoryTheory.Functor

universe u

variable {R : Type u} [CommRing R] {δ : R} {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [CategoryTheory.Linear R C] (F : TLCat R δ ⥤ C) [F.Monoidal] [F.Additive]
  [F.Linear R] {V : C} (e : F.obj (of 1) ≅ V)

/-- **The action of the diagram algebra on the `n`-th tensor power** of `V`, given by an additive
`R`-linear strong monoidal functor whose value on `of 1` is identified with `V`. -/
noncomputable def temperleyLiebAlgHom (n : ℕ) : TLAlg R δ n →ₐ[R] End (tensorPow V n) :=
  ((F.temperleyLiebObjIso e n).conjAlgEquiv R).toAlgHom.comp (F.mapEndAlgHom R (of n))

@[simp]
theorem temperleyLiebAlgHom_asHom (n : ℕ) (x : TLAlg R δ n) :
    (F.temperleyLiebAlgHom e n x).asHom =
      (F.temperleyLiebObjIso e n).inv ≫ F.map x.asHom ≫ (F.temperleyLiebObjIso e n).hom := by
  simp [temperleyLiebAlgHom]

/-- The action of the diagram algebra on the tensor power is faithful if the functor is. -/
theorem temperleyLiebAlgHom_injective [F.Faithful] (n : ℕ) :
    Function.Injective (F.temperleyLiebAlgHom e n) :=
  -- `temperleyLiebAlgHom` is the composite of these two maps by definition.
  ((F.temperleyLiebObjIso e n).conjAlgEquiv R).injective.comp
    ((F.mapEndAlgHom_injective_iff R (of n)).mpr F.map_injective)

end CategoryTheory.Functor
