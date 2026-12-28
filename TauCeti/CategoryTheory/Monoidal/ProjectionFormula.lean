/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Projection formulas and twisted pullback

A natural projection isomorphism `L (G X ⊗ Y) ≅ X ⊗ L Y` has an inverse natural in both
variables. The tensor-form equation below is used when lifting the projection formula to
homological complexes, in particular to check compatibility with the tensor differential.

For an adjunction `L ⊣ R`, a functor `P` and a projection comparison natural in `X`,
`Adjunction.twistedPullbackAt` uses the trace at any first tensor factor. At the unit,
`Adjunction.twistedPullbackTrace` applies the comparison and then the counit at the tensor
unit. Its adjoint `Adjunction.twistedPullback` has components `R (𝟙_ C) ⊗ P X ⟶ R X`.
The trace equation characterizes each component (`Adjunction.eq_twistedPullback_app_iff`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 23.4(i), p. 141.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  (L : D ⥤ C) (G : C ⥤ D)
  (e : G.prod (𝟭 D) ⋙ tensor D ⋙ L ≅ (𝟭 C).prod L ⋙ tensor C)

/-- The inverse of a natural projection isomorphism is natural in both tensor factors. -/
@[reassoc]
lemma projectionFormula_inv_naturality {X X' : C} {Y Y' : D}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ L.map g) ≫ (e.app (X', Y')).inv =
      (e.app (X, Y)).inv ≫ L.map (G.map f ⊗ₘ g) := by
  simpa only [comp_obj, prod_obj, id_obj, comp_map, prod_map, id_map, tensor_map,
    Iso.app_inv] using e.inv.naturality (X := (X, Y)) (Y := (X', Y')) (f, g)

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  {L : D ⥤ C} {R : C ⥤ D} (a : L ⊣ R) (P : C ⥤ D)

section

variable (A : C) (e : P ⋙ tensorLeft (R.obj A) ⋙ L ⟶ tensorLeft (L.obj (R.obj A)))

/-- The trace composite at the first tensor factor `A`. -/
def twistedPullbackTraceAt (X : C) : L.obj (R.obj A ⊗ P.obj X) ⟶ A ⊗ X :=
  e.app X ≫ (a.counit.app A ▷ X)

/-- The trace is the projection comparison followed by the counit on the first factor. -/
lemma twistedPullbackTraceAt_def (X : C) :
    a.twistedPullbackTraceAt P A e X = e.app X ≫ (a.counit.app A ▷ X) :=
  (rfl)

/-- The adjoint trace with arbitrary first tensor factor. -/
def twistedPullbackAt : P ⋙ tensorLeft (R.obj A) ⟶ tensorLeft A ⋙ R where
  app X := a.homEquiv _ _ (a.twistedPullbackTraceAt P A e X)
  naturality {X Y} f := by
    apply a.homEquiv_naturality_left_square
    rw [twistedPullbackTraceAt_def, twistedPullbackTraceAt_def, Functor.comp_map]
    erw [reassoc_of% (e.naturality f)]
    simp only [tensorLeft, curriedTensor_obj_map, whisker_exchange, Functor.id_obj, Category.assoc]

/-- Each component is obtained by the adjunction hom equivalence. -/
lemma twistedPullbackAt_app (X : C) :
    (a.twistedPullbackAt P A e).app X = a.homEquiv _ _ (a.twistedPullbackTraceAt P A e X) :=
  (rfl)

/-- The trace equation characterizes the adjoint at an arbitrary first factor. -/
lemma eq_twistedPullbackAt_app_iff (X : C) (g : R.obj A ⊗ P.obj X ⟶ R.obj (A ⊗ X)) :
    g = (a.twistedPullbackAt P A e).app X ↔
      L.map g ≫ a.counit.app (A ⊗ X) = a.twistedPullbackTraceAt P A e X := by
  rw [twistedPullbackAt_app, a.eq_homEquiv_apply, a.homEquiv_counit]

end

variable (e : P ⋙ tensorLeft (R.obj (𝟙_ C)) ⋙ L ⟶ tensorLeft (L.obj (R.obj (𝟙_ C))))

/-- Apply the projection comparison and then the trace on the unit. -/
def twistedPullbackTrace (X : C) :
    L.obj (R.obj (𝟙_ C) ⊗ P.obj X) ⟶ X :=
  e.app X ≫ (a.counit.app (𝟙_ C) ▷ X) ≫ (λ_ X).hom

/-- The trace composite in terms of the projection comparison and counit. -/
lemma twistedPullbackTrace_def (X : C) :
    a.twistedPullbackTrace P e X = e.app X ≫ (a.counit.app (𝟙_ C) ▷ X) ≫ (λ_ X).hom :=
  (rfl)

/-- The adjoint of the trace composite is natural in the coefficient object. -/
def twistedPullback : P ⋙ tensorLeft (R.obj (𝟙_ C)) ⟶ R :=
  a.twistedPullbackAt P (𝟙_ C) e ≫ Functor.whiskerRight (leftUnitorNatIso C).hom R

/-- Each component is the adjoint of the trace composite. -/
lemma twistedPullback_app (X : C) :
    (a.twistedPullback P e).app X = a.homEquiv _ _ (a.twistedPullbackTrace P e X) := by
  rw [twistedPullback, NatTrans.comp_app, Functor.whiskerRight_app, leftUnitorNatIso_hom_app,
    twistedPullbackAt_app, twistedPullbackTraceAt_def, twistedPullbackTrace_def,
    ← Category.assoc]
  exact (a.homEquiv_naturality_right (e.app X ≫ (a.counit.app (𝟙_ C) ▷ X)) (λ_ X).hom).symm

/-- The trace equation characterizes the twisted pullback component. -/
lemma eq_twistedPullback_app_iff (X : C) (g : R.obj (𝟙_ C) ⊗ P.obj X ⟶ R.obj X) :
    g = (a.twistedPullback P e).app X ↔
      L.map g ≫ a.counit.app X = a.twistedPullbackTrace P e X := by
  rw [twistedPullback_app, a.eq_homEquiv_apply, a.homEquiv_counit]

/-- For the identity adjunction, identity pullback and identity projection comparison,
the component is the left unitor. -/
@[simp]
lemma twistedPullback_id_app (X : C) :
    ((Adjunction.id (C := C)).twistedPullback (𝟭 C)
      (𝟙 ((𝟭 C) ⋙ tensorLeft (𝟙_ C) ⋙ 𝟭 C))).app X = (λ_ X).hom := by
  symm
  refine (eq_twistedPullback_app_iff (Adjunction.id (C := C)) (𝟭 C)
      (𝟙 ((𝟭 C) ⋙ tensorLeft (𝟙_ C) ⋙ 𝟭 C)) X (λ_ X).hom).mpr ?_
  simp [twistedPullbackTrace_def]

end CategoryTheory.Adjunction
