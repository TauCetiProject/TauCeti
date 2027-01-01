/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic
import TauCeti.CategoryTheory.Monoidal.Category

/-!
# Degreewise tensor products of cyclic objects

Let `X` and `Y` be cyclic objects, in the operator presentation, of a monoidal category. Their
degreewise tensor product has the terms `Xₙ ⊗ Yₙ`, and all of its faces, degeneracies and cyclic
operators are tensor products of those of `X` and `Y`. For functors `Λᵒᵖ ⥤ C` on Connes' category it
is the tensor product of the monoidal structure of Mathlib on functor categories.

## Main definitions and results

* `TauCeti.CyclicObject.tensorObj`: the degreewise tensor product.
* `TauCeti.CyclicObject.tensorObj_δ`, `TauCeti.CyclicObject.tensorObj_σ`,
  `TauCeti.CyclicObject.tensorObj_t_asHom`: its faces, degeneracies and cyclic operators.
* `TauCeti.CyclicObject.tensorHom`: the degreewise tensor product of morphisms, which is functorial.
* `TauCeti.ConnesCyclicObject.toCyclicObject_obj_tensorObj`: the operator presentation of the
  tensor product of functors on Connes' category is the degreewise tensor product.
* `TauCeti.CyclicObject.tensorObj_extraDegeneracy`: the extra degeneracy of the degreewise tensor
  product.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §4.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CyclicObject

variable (X Y : CyclicObject C)

/-- The degreewise tensor product of two cyclic objects. -/
-- The body is exposed and unfolds at implicit transparency because the types of the operators need
-- it: `tensorObj_δ`, `tensorObj_σ` and `tensorObj_t_asHom` are statements about morphisms between
-- the objects `X.toSimplicial _⦋n⦌ ⊗ Y.toSimplicial _⦋n⦌`, and so is every map out of
-- `(X.tensorObj Y).toSimplicial _⦋n⦌` which is a tensor product.
@[expose, implicit_reducible]
def tensorObj : CyclicObject C where
  toSimplicial := X.toSimplicial ⊗ Y.toSimplicial
  t n := .of ((X.t n).asHom ⊗ₘ (Y.t n).asHom)
  t_pow n := by
    have h := (X.t n).of_tensorHom_pow_asHom (Y.t n) (n + 1)
    rw [X.t_pow, Y.t_pow, End.one_asHom, End.one_asHom, id_tensorHom_id] at h
    exact End.ext h
  t_comp_δ_zero n := by
    simp only [SimplicialObject.δ_def, Monoidal.tensorObj_map, tensorHom_comp_tensorHom]
    simp only [← SimplicialObject.δ_def, X.t_comp_δ_zero, Y.t_comp_δ_zero]
  t_comp_δ_succ i := by
    simp only [SimplicialObject.δ_def, Monoidal.tensorObj_map, tensorHom_comp_tensorHom]
    simp only [← SimplicialObject.δ_def, X.t_comp_δ_succ, Y.t_comp_δ_succ]
  t_comp_σ_zero n := by
    rw [End.of_tensorHom_pow_asHom]
    simp only [SimplicialObject.σ_def, Monoidal.tensorObj_map, tensorHom_comp_tensorHom]
    simp only [← SimplicialObject.σ_def, X.t_comp_σ_zero, Y.t_comp_σ_zero]
  t_comp_σ_succ i := by
    simp only [SimplicialObject.σ_def, Monoidal.tensorObj_map, tensorHom_comp_tensorHom]
    simp only [← SimplicialObject.σ_def, X.t_comp_σ_succ, Y.t_comp_σ_succ]

/-- The simplicial object underlying the degreewise tensor product is that of the underlying
simplicial objects. This is not a `simp` lemma, as the objects in the types of the operators would
be rewritten too; the lemmas on the single operators are. -/
lemma tensorObj_toSimplicial :
    (X.tensorObj Y).toSimplicial = X.toSimplicial ⊗ Y.toSimplicial :=
  (rfl)

/-- The faces of the degreewise tensor product. -/
@[simp]
lemma tensorObj_δ {n : ℕ} (i : Fin (n + 2)) :
    (X.tensorObj Y).toSimplicial.δ i = X.toSimplicial.δ i ⊗ₘ Y.toSimplicial.δ i :=
  (rfl)

/-- The degeneracies of the degreewise tensor product. -/
@[simp]
lemma tensorObj_σ {n : ℕ} (i : Fin (n + 1)) :
    (X.tensorObj Y).toSimplicial.σ i = X.toSimplicial.σ i ⊗ₘ Y.toSimplicial.σ i :=
  (rfl)

/-- The cyclic operator of the degreewise tensor product. -/
@[simp]
lemma tensorObj_t_asHom (n : ℕ) : ((X.tensorObj Y).t n).asHom = (X.t n).asHom ⊗ₘ (Y.t n).asHom :=
  (rfl)

/-- The powers of the cyclic operator of the degreewise tensor product. -/
@[simp]
lemma tensorObj_t_pow_asHom (n j : ℕ) :
    ((X.tensorObj Y).t n ^ j).asHom = (X.t n ^ j).asHom ⊗ₘ (Y.t n ^ j).asHom := by
  have h : (X.tensorObj Y).t n = .of ((X.t n).asHom ⊗ₘ (Y.t n).asHom) :=
    End.ext (X.tensorObj_t_asHom Y n)
  rw [h, End.of_tensorHom_pow_asHom]

/-- The extra degeneracy of the degreewise tensor product. -/
@[simp]
lemma tensorObj_extraDegeneracy (n : ℕ) :
    (X.tensorObj Y).extraDegeneracy n = X.extraDegeneracy n ⊗ₘ Y.extraDegeneracy n := by
  rw [extraDegeneracy_def, extraDegeneracy_def, extraDegeneracy_def, tensorObj_σ, tensorObj_t_asHom,
    tensorHom_comp_tensorHom]

section Hom

variable {X Y} {X' Y' X'' Y'' : CyclicObject C}

/-- The degreewise tensor product of two morphisms of cyclic objects. -/
protected def tensorHom (f : X ⟶ X') (g : Y ⟶ Y') : X.tensorObj Y ⟶ X'.tensorObj Y' where
  toSimplicial := f.toSimplicial ⊗ₘ g.toSimplicial
  t_comp_app n := by
    rw [tensorObj_t_asHom, tensorObj_t_asHom, Monoidal.tensorHom_app, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, f.t_comp_app, g.t_comp_app]

/-- The morphism of simplicial objects underlying the degreewise tensor product of two morphisms. -/
@[simp]
lemma tensorHom_toSimplicial (f : X ⟶ X') (g : Y ⟶ Y') :
    (CyclicObject.tensorHom f g).toSimplicial = f.toSimplicial ⊗ₘ g.toSimplicial :=
  (rfl)

variable (X Y) in
/-- The degreewise tensor product of two identities is the identity. -/
@[simp]
protected lemma id_tensorHom_id : CyclicObject.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (X.tensorObj Y) :=
  hom_ext (id_tensorHom_id X.toSimplicial Y.toSimplicial)

/-- The degreewise tensor product of morphisms is compatible with composition. -/
@[reassoc (attr := simp)]
protected lemma tensorHom_comp_tensorHom (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') : CyclicObject.tensorHom f g ≫ CyclicObject.tensorHom f' g' =
      CyclicObject.tensorHom (f ≫ f') (g ≫ g') :=
  hom_ext (tensorHom_comp_tensorHom f.toSimplicial g.toSimplicial f'.toSimplicial g'.toSimplicial)

end Hom

end CyclicObject

/-- The operator presentation of the tensor product of functors `Λᵒᵖ ⥤ C` on Connes' category is the
degreewise tensor product of the operator presentations. -/
lemma ConnesCyclicObject.toCyclicObject_obj_tensorObj (X Y : ConnesCyclicObject C) :
    (ConnesCyclicObject.toCyclicObject C).obj (X ⊗ Y) =
      CyclicObject.tensorObj ((ConnesCyclicObject.toCyclicObject C).obj X)
        ((ConnesCyclicObject.toCyclicObject C).obj Y) :=
  (rfl)

end TauCeti
