/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Structured arrows when the source category is discrete

For a family `f : X → J` of objects of a category `J`, the category of costructured arrows from
`Discrete.functor f : Discrete X ⥤ J` to an object `j` is the discrete category on the pairs of
`x : X` and a morphism `f x ⟶ j`. So the values of a pointwise left Kan extension along
`Discrete.functor f` are coproducts indexed by these pairs, and the values of a pointwise right Kan
extension along its opposite are products. Mathlib treats the case where the target category is
discrete in `Mathlib.CategoryTheory.Discrete.StructuredArrow`.

## Main definitions

* `CategoryTheory.Discrete.sigmaEquivalenceCostructuredArrow`: the equivalence
  `Discrete (Σ x, (f x ⟶ j)) ≌ CostructuredArrow (Discrete.functor f) j`.
* `CategoryTheory.Discrete.sigmaEquivalenceStructuredArrowOp`: the equivalence
  `Discrete (Σ x, (f x ⟶ Y.unop)) ≌ StructuredArrow Y (Discrete.functor f).op` for `Y : Jᵒᵖ`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, Chapter X (Kan extensions).
-/

public section

open Opposite

namespace CategoryTheory.Discrete

variable {X J : Type*} [Category* J] (f : X → J)

/-- The costructured arrows from a family `f` of objects of `J` to `j` form the discrete category
on the pairs of an index `x` and a morphism `f x ⟶ j`. -/
def sigmaEquivalenceCostructuredArrow (j : J) :
    Discrete (Σ x : X, (f x ⟶ j)) ≌ CostructuredArrow (Discrete.functor f) j where
  functor := Discrete.functor fun p ↦
    CostructuredArrow.mk (S := Discrete.functor f) (Y := Discrete.mk p.1) p.2
  inverse.obj Z := ⟨⟨Z.left.as, Z.hom⟩⟩
  inverse.map {Z W} g := Discrete.eqToHom <| by
    obtain ⟨⟨x⟩, ⟨⟨⟩⟩, p⟩ := Z
    obtain ⟨⟨y⟩, ⟨⟨⟩⟩, q⟩ := W
    obtain rfl : x = y := Discrete.eq_of_hom g.left
    have h := CostructuredArrow.w g
    rw [Subsingleton.elim g.left (𝟙 _), Functor.map_id, Category.id_comp] at h
    exact congrArg (Sigma.mk x) h.symm
  unitIso := Discrete.natIso fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _))
    fun _ ↦ CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  functor_unitIso_comp _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

@[simp]
lemma sigmaEquivalenceCostructuredArrow_functor_obj (j : J) (p : Discrete (Σ x : X, (f x ⟶ j))) :
    (sigmaEquivalenceCostructuredArrow f j).functor.obj p =
      CostructuredArrow.mk (S := Discrete.functor f) (Y := Discrete.mk p.as.1) p.as.2 :=
  (rfl)

@[simp]
lemma sigmaEquivalenceCostructuredArrow_inverse_obj (j : J)
    (Z : CostructuredArrow (Discrete.functor f) j) :
    (sigmaEquivalenceCostructuredArrow f j).inverse.obj Z = ⟨⟨Z.left.as, Z.hom⟩⟩ :=
  (rfl)

/-- The structured arrows from `Y : Jᵒᵖ` to the opposite of a family `f` of objects of `J` form the
discrete category on the pairs of an index `x` and a morphism `f x ⟶ Y.unop`. -/
def sigmaEquivalenceStructuredArrowOp (Y : Jᵒᵖ) :
    Discrete (Σ x : X, (f x ⟶ Y.unop)) ≌ StructuredArrow Y (Discrete.functor f).op :=
  (Discrete.opposite _).symm.trans <| (sigmaEquivalenceCostructuredArrow f Y.unop).op.trans <|
    costructuredArrowOpEquivalence (Discrete.functor f) Y.unop

@[simp]
lemma sigmaEquivalenceStructuredArrowOp_functor_obj (Y : Jᵒᵖ)
    (p : Discrete (Σ x : X, (f x ⟶ Y.unop))) :
    (sigmaEquivalenceStructuredArrowOp f Y).functor.obj p =
      StructuredArrow.mk (T := (Discrete.functor f).op) (Y := op (Discrete.mk p.as.1)) p.as.2.op :=
  (rfl)

@[simp]
lemma sigmaEquivalenceStructuredArrowOp_inverse_obj (Y : Jᵒᵖ)
    (Z : StructuredArrow Y (Discrete.functor f).op) :
    (sigmaEquivalenceStructuredArrowOp f Y).inverse.obj Z =
      ⟨⟨Z.right.unop.as, Z.hom.unop⟩⟩ :=
  (rfl)

end CategoryTheory.Discrete
