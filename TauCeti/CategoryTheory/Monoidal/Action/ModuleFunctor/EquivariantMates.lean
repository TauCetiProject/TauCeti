/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Equivariant mates of module functors

The mates correspondence for a square of adjoint functors restricts to equivariant natural
transformations between scalar-linear module functors whenever the four units and counits are
equivariant.  The construction works for arbitrary side module functors.  Taking both side
functors to be identities recovers the contravariant conjugation correspondence for parallel
adjoint module functors.

## References

* E. Riehl, *Category Theory in Context*, Proposition 4.3.8 and Remark 4.3.9.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*,
  Definition 7.2.2, Exercise 7.2.3, and Exercise 7.12.1.
-/

@[expose] public section

namespace TauCeti.ModuleFunctor

open CategoryTheory MonoidalCategory

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]
  {F₁ : ModuleFunctor R C M N} {G₁ : ModuleFunctor R C N M}
  {F₂ : ModuleFunctor R C P Q} {G₂ : ModuleFunctor R C Q P}
  {V : ModuleFunctor R C M P} {W : ModuleFunctor R C N Q}

/-- Move an equivariant square of left adjoints to the corresponding square of right adjoints. -/
def squareMate (η₂ : (id : ModuleFunctor R C P P) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N))
    (α : comp V F₂ ⟶ comp F₁ W) : comp G₁ V ⟶ comp W G₂ :=
  (compId (comp G₁ V)).inv ≫ compWhiskerLeft (comp G₁ V) η₂ ≫
    (compAssoc (comp G₁ V) F₂ G₂).inv ≫ compWhiskerRight G₂ (compAssoc G₁ V F₂).hom ≫
    compWhiskerRight G₂ (compWhiskerLeft G₁ α) ≫
    compWhiskerRight G₂ (compAssoc G₁ F₁ W).inv ≫
    (compAssoc (comp G₁ F₁) W G₂).hom ≫ compWhiskerRight (comp W G₂) ε₁ ≫
    (idComp (comp W G₂)).hom

/-- Move an equivariant square of right adjoints back to the square of left adjoints. -/
def squareUnmate (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C Q Q))
    (β : comp G₁ V ⟶ comp W G₂) : comp V F₂ ⟶ comp F₁ W :=
  (idComp (comp V F₂)).inv ≫ compWhiskerRight (comp V F₂) η₁ ≫
    (compAssoc F₁ G₁ (comp V F₂)).hom ≫ compWhiskerLeft F₁ (compAssoc G₁ V F₂).inv ≫
    compWhiskerLeft F₁ (compWhiskerRight F₂ β) ≫
    compWhiskerLeft F₁ (compAssoc W G₂ F₂).hom ≫
    (compAssoc F₁ W (comp G₂ F₂)).inv ≫ compWhiskerLeft (comp F₁ W) ε₂ ≫
    (compId (comp F₁ W)).hom

/-- Forgetting `squareMate` gives Mathlib's mates correspondence exactly. -/
theorem squareMate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (α : comp V F₂ ⟶ comp F₁ W) :
    (squareMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩ α).val =
      mateEquiv a₁ a₂ α.val := by
  ext y
  simp [squareMate]

/-- Forgetting `squareUnmate` gives the inverse of Mathlib's mates correspondence exactly. -/
theorem squareUnmate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : comp G₁ V ⟶ comp W G₂) :
    (squareUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩ β).val =
      (mateEquiv a₁ a₂).symm β.val := by
  ext x
  simp [squareUnmate]

/-- Equivariant mates for a square of module functors with arbitrary side functors. -/
def equivariantMates (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C) :
    (comp V F₂ ⟶ comp F₁ W) ≃ (comp G₁ V ⟶ comp W G₂) where
  toFun := squareMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩
  invFun := squareUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩
  left_inv α := hom_ext (by
    rw [squareUnmate_val a₁ a₂, squareMate_val a₁ a₂]
    exact (mateEquiv a₁ a₂).left_inv α.val)
  right_inv β := hom_ext (by
    rw [squareMate_val a₁ a₂, squareUnmate_val a₁ a₂]
    exact (mateEquiv a₁ a₂).right_inv β.val)

/-- The mate is characterized by the two adjunction units. -/
theorem equivariantMates_unit (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (α : comp V F₂ ⟶ comp F₁ W) (x : M) :
    V.toFunctor.map (a₁.unit.app x) ≫
        ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂) α).val.app (F₁.toFunctor.obj x) =
      a₂.unit.app (V.toFunctor.obj x) ≫ G₂.toFunctor.map (α.val.app x) := by
  rw [show ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂) α).val =
    mateEquiv a₁ a₂ α.val from squareMate_val a₁ a₂ hη₂ hε₁ α]
  exact unit_mateEquiv a₁ a₂ α.val x

/-- The mate is characterized by the two adjunction counits. -/
theorem equivariantMates_counit (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (α : comp V F₂ ⟶ comp F₁ W) (y : N) :
    F₂.toFunctor.map
          (((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂) α).val.app y) ≫
        a₂.counit.app (W.toFunctor.obj y) =
      α.val.app (G₁.toFunctor.obj y) ≫ W.toFunctor.map (a₁.counit.app y) := by
  rw [show ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂) α).val =
    mateEquiv a₁ a₂ α.val from squareMate_val a₁ a₂ hη₂ hε₁ α]
  exact mateEquiv_counit a₁ a₂ α.val y

/-- The inverse mate is characterized by the two adjunction units. -/
theorem equivariantMates_symm_unit (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : comp G₁ V ⟶ comp W G₂) (x : M) :
    V.toFunctor.map (a₁.unit.app x) ≫ β.val.app (F₁.toFunctor.obj x) =
      a₂.unit.app (V.toFunctor.obj x) ≫ G₂.toFunctor.map
        (((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂).symm β).val.app x) := by
  rw [show ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂).symm β).val =
    (mateEquiv a₁ a₂).symm β.val from squareUnmate_val a₁ a₂ hη₁ hε₂ β]
  exact unit_mateEquiv_symm a₁ a₂ β.val x

/-- The inverse mate is characterized by the two adjunction counits. -/
theorem equivariantMates_symm_counit (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : comp G₁ V ⟶ comp W G₂) (y : N) :
    F₂.toFunctor.map (β.val.app y) ≫ a₂.counit.app (W.toFunctor.obj y) =
      ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂).symm β).val.app
          (G₁.toFunctor.obj y) ≫ W.toFunctor.map (a₁.counit.app y) := by
  rw [show ((equivariantMates a₁ a₂ hη₁ hε₁ hη₂ hε₂).symm β).val =
    (mateEquiv a₁ a₂).symm β.val from squareUnmate_val a₁ a₂ hη₁ hε₂ β]
  exact mateEquiv_counit_symm a₁ a₂ β.val y

section Parallel

variable {F₁ F₂ : ModuleFunctor R C M N} {G₁ G₂ : ModuleFunctor R C N M}

/-- The mate of a transformation between parallel left adjoint module functors. -/
def equivariantMate (η₂ : (id : ModuleFunctor R C M M) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N))
    (α : F₂ ⟶ F₁) : G₁ ⟶ G₂ :=
  (compId G₁).inv ≫ compWhiskerLeft G₁ η₂ ≫ (compAssoc G₁ F₂ G₂).inv ≫
    compWhiskerRight G₂ (compWhiskerLeft G₁ α) ≫ compWhiskerRight G₂ ε₁ ≫
    (idComp G₂).hom

/-- The inverse mate of a transformation between parallel right adjoint module functors. -/
def equivariantUnmate (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C N N))
    (β : G₁ ⟶ G₂) : F₂ ⟶ F₁ :=
  (idComp F₂).inv ≫ compWhiskerRight F₂ η₁ ≫ (compAssoc F₁ G₁ F₂).hom ≫
    compWhiskerLeft F₁ (compWhiskerRight F₂ β) ≫ compWhiskerLeft F₁ ε₂ ≫
    (compId F₁).hom

/-- Forgetting the parallel mate gives Mathlib's conjugate transformation exactly. -/
theorem equivariantMate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (α : F₂ ⟶ F₁) :
    (equivariantMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩ α).val =
      conjugateEquiv a₁ a₂ α.val := by
  ext y
  simp [equivariantMate, conjugateEquiv_apply_app]

/-- Forgetting the inverse parallel mate gives the inverse conjugate transformation exactly. -/
theorem equivariantUnmate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : G₁ ⟶ G₂) :
    (equivariantUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩ β).val =
      (conjugateEquiv a₁ a₂).symm β.val := by
  ext x
  simp [equivariantUnmate, conjugateEquiv_symm_apply_app]

/-- Contravariant conjugation for parallel adjoint module functors. -/
def equivariantConjugate (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C) :
    (F₂ ⟶ F₁) ≃ (G₁ ⟶ G₂) where
  toFun := equivariantMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩
  invFun := equivariantUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩
  left_inv α := hom_ext (by
    rw [equivariantUnmate_val a₁ a₂, equivariantMate_val a₁ a₂]
    exact (conjugateEquiv a₁ a₂).left_inv α.val)
  right_inv β := hom_ext (by
    rw [equivariantMate_val a₁ a₂, equivariantUnmate_val a₁ a₂]
    exact (conjugateEquiv a₁ a₂).right_inv β.val)

end Parallel

end TauCeti.ModuleFunctor
