/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# Equivariant mates of module functors

The mates correspondence for a square of adjoint functors restricts to equivariant natural
transformations between scalar-linear module functors whenever the four units and counits are
equivariant. The restriction `CategoryTheory.Adjunction.equivariantMates` is Mathlib's
`mateEquiv` restricted to the equivariant subtypes, for arbitrary side module functors.
Transporting its identity-side case along the unitors gives the contravariant conjugation
`CategoryTheory.Adjunction.equivariantConjugate` for parallel adjoint module functors.

The raw pastings `TauCeti.ModuleFunctor.squareMate` and `TauCeti.ModuleFunctor.squareUnmate`
accept arbitrary equivariant transformations of the shapes of a unit and a counit. When these
are the units and counits of the two adjunctions, they compute the mate and the inverse mate.
The parallel pastings `TauCeti.ModuleFunctor.equivariantMate` and
`TauCeti.ModuleFunctor.equivariantUnmate` are their identity-side instances with the unitors
removed.

## References

* E. Riehl, *Category Theory in Context*, author's second-edition PDF, printed p. 148,
  Proposition 4.3.8 (Proof 2 and the identity-side specialization) and Remark 4.3.9.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*,
  Definition 7.2.2, Exercise 7.2.3, and Exercise 7.12.1.
-/

public section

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

/-- Paste an equivariant square of left adjoints with the supplied unit-shaped map `η₂` and
counit-shaped map `ε₁`. When `η₂` is the unit of `F₂ ⊣ G₂` and `ε₁` is the counit of `F₁ ⊣ G₁`,
this is the adjunction mate (`CategoryTheory.Adjunction.squareMate_val`). -/
def squareMate (η₂ : (id : ModuleFunctor R C P P) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N))
    (α : comp V F₂ ⟶ comp F₁ W) : comp G₁ V ⟶ comp W G₂ :=
  (compId (comp G₁ V)).inv ≫ compWhiskerLeft (comp G₁ V) η₂ ≫
    (compAssoc (comp G₁ V) F₂ G₂).inv ≫ compWhiskerRight G₂ (compAssoc G₁ V F₂).hom ≫
    compWhiskerRight G₂ (compWhiskerLeft G₁ α) ≫
    compWhiskerRight G₂ (compAssoc G₁ F₁ W).inv ≫
    (compAssoc (comp G₁ F₁) W G₂).hom ≫ compWhiskerRight (comp W G₂) ε₁ ≫
    (idComp (comp W G₂)).hom

/-- Paste an equivariant square of right adjoints with the supplied unit-shaped map `η₁` and
counit-shaped map `ε₂`. When `η₁` is the unit of `F₁ ⊣ G₁` and `ε₂` is the counit of `F₂ ⊣ G₂`,
this is the inverse adjunction mate (`CategoryTheory.Adjunction.squareUnmate_val`). -/
def squareUnmate (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C Q Q))
    (β : comp G₁ V ⟶ comp W G₂) : comp V F₂ ⟶ comp F₁ W :=
  (idComp (comp V F₂)).inv ≫ compWhiskerRight (comp V F₂) η₁ ≫
    (compAssoc F₁ G₁ (comp V F₂)).hom ≫ compWhiskerLeft F₁ (compAssoc G₁ V F₂).inv ≫
    compWhiskerLeft F₁ (compWhiskerRight F₂ β) ≫
    compWhiskerLeft F₁ (compAssoc W G₂ F₂).hom ≫
    (compAssoc F₁ W (comp G₂ F₂)).inv ≫ compWhiskerLeft (comp F₁ W) ε₂ ≫
    (compId (comp F₁ W)).hom

/-- Components of the forward square pasting, for arbitrary supplied maps. -/
@[simp] theorem squareMate_val_app (η₂ : (id : ModuleFunctor R C P P) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N))
    (α : comp V F₂ ⟶ comp F₁ W) (y : N) :
    (squareMate η₂ ε₁ α).val.app y =
      η₂.val.app (V.toFunctor.obj (G₁.toFunctor.obj y)) ≫
        G₂.toFunctor.map (α.val.app (G₁.toFunctor.obj y) ≫ W.toFunctor.map (ε₁.val.app y)) := by
  simp [squareMate]

/-- Components of the inverse square pasting, for arbitrary supplied maps. -/
@[simp] theorem squareUnmate_val_app (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C Q Q))
    (β : comp G₁ V ⟶ comp W G₂) (x : M) :
    (squareUnmate η₁ ε₂ β).val.app x =
      F₂.toFunctor.map (V.toFunctor.map (η₁.val.app x) ≫ β.val.app (F₁.toFunctor.obj x)) ≫
        ε₂.val.app (W.toFunctor.obj (F₁.toFunctor.obj x)) := by
  simp [squareUnmate]

section Parallel

variable {F₁ F₂ : ModuleFunctor R C M N} {G₁ G₂ : ModuleFunctor R C N M}

/-- The square pasting `squareMate` with identity sides and the unitors removed. When `η₂` is
the unit of `F₂ ⊣ G₂` and `ε₁` is the counit of `F₁ ⊣ G₁`, this is conjugation
(`CategoryTheory.Adjunction.equivariantMate_val`). -/
def equivariantMate (η₂ : (id : ModuleFunctor R C M M) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N)) (α : F₂ ⟶ F₁) : G₁ ⟶ G₂ :=
  (compId G₁).homCongr (idComp G₂) <|
    squareMate (V := id) (W := id) η₂ ε₁ (((idComp F₂).homCongr (compId F₁)).symm α)

/-- The square pasting `squareUnmate` with identity sides and the unitors removed. When `η₁` is
the unit of `F₁ ⊣ G₁` and `ε₂` is the counit of `F₂ ⊣ G₂`, this is inverse conjugation
(`CategoryTheory.Adjunction.equivariantUnmate_val`). -/
def equivariantUnmate (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C N N)) (β : G₁ ⟶ G₂) : F₂ ⟶ F₁ :=
  (idComp F₂).homCongr (compId F₁) <|
    squareUnmate (V := id) (W := id) η₁ ε₂ (((compId G₁).homCongr (idComp G₂)).symm β)

/-- Components of the identity-side forward pasting, for arbitrary supplied maps. -/
@[simp] theorem equivariantMate_val_app (η₂ : (id : ModuleFunctor R C M M) ⟶ comp F₂ G₂)
    (ε₁ : comp G₁ F₁ ⟶ (id : ModuleFunctor R C N N)) (α : F₂ ⟶ F₁) (y : N) :
    (equivariantMate η₂ ε₁ α).val.app y = η₂.val.app (G₁.toFunctor.obj y) ≫
      G₂.toFunctor.map (α.val.app (G₁.toFunctor.obj y) ≫ ε₁.val.app y) := by
  simp [equivariantMate]

/-- Components of the identity-side inverse pasting, for arbitrary supplied maps. -/
@[simp] theorem equivariantUnmate_val_app (η₁ : (id : ModuleFunctor R C M M) ⟶ comp F₁ G₁)
    (ε₂ : comp G₂ F₂ ⟶ (id : ModuleFunctor R C N N)) (β : G₁ ⟶ G₂) (x : M) :
    (equivariantUnmate η₁ ε₂ β).val.app x =
      F₂.toFunctor.map (η₁.val.app x ≫ β.val.app (F₁.toFunctor.obj x)) ≫
        ε₂.val.app (F₁.toFunctor.obj x) := by
  simp [equivariantUnmate]

end Parallel

end TauCeti.ModuleFunctor

namespace CategoryTheory.Adjunction

open MonoidalCategory TauCeti

section Mates

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]
  {F₁ : ModuleFunctor R C M N} {G₁ : ModuleFunctor R C N M}
  {F₂ : ModuleFunctor R C P Q} {G₂ : ModuleFunctor R C Q P}
  {V : ModuleFunctor R C M P} {W : ModuleFunctor R C N Q}

/-- With the actual unit and counit, the forward square pasting forgets to Mathlib's mate. -/
theorem squareMate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (α : ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W) :
    (ModuleFunctor.squareMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩ α).val =
      mateEquiv a₁ a₂ α.val := by
  ext y
  simp

/-- With the actual unit and counit, the inverse square pasting forgets to Mathlib's inverse
mate. -/
theorem squareUnmate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :
    (ModuleFunctor.squareUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩ β).val =
      (mateEquiv a₁ a₂).symm β.val := by
  ext x
  simp

/-- Equivariant mates for a square of module functors with arbitrary side functors: Mathlib's
`mateEquiv` restricted to the equivariant transformations. -/
def equivariantMates (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C) :
    (ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W) ≃
      (ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :=
  (mateEquiv a₁ a₂).subtypeEquiv fun α =>
    ⟨fun h => squareMate_val a₁ a₂ hη₂ hε₁ ⟨α, h⟩ ▸
        (ModuleFunctor.squareMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩ ⟨α, h⟩).property,
      fun h => (mateEquiv a₁ a₂).symm_apply_apply α ▸
        squareUnmate_val a₁ a₂ hη₁ hε₂ ⟨_, h⟩ ▸
          (ModuleFunctor.squareUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩ ⟨_, h⟩).property⟩

/-- The underlying transformation of the equivariant mate is Mathlib's mate. -/
@[simp] theorem equivariantMates_apply_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (α : ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W) :
    (a₁.equivariantMates a₂ hη₁ hε₁ hη₂ hε₂ α).val = mateEquiv a₁ a₂ α.val := by
  unfold equivariantMates
  rfl

/-- The underlying transformation of the inverse equivariant mate is Mathlib's inverse mate. -/
@[simp] theorem equivariantMates_symm_apply_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :
    ((a₁.equivariantMates a₂ hη₁ hε₁ hη₂ hε₂).symm β).val = (mateEquiv a₁ a₂).symm β.val := by
  unfold equivariantMates
  rfl

end Mates

section Parallel

open ModuleFunctor (idComp compId)

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {F₁ F₂ : ModuleFunctor R C M N} {G₁ G₂ : ModuleFunctor R C N M}

/-- With the actual unit and counit, the identity-side forward pasting forgets to Mathlib's
conjugate transformation. -/
theorem equivariantMate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (α : F₂ ⟶ F₁) :
    (ModuleFunctor.equivariantMate ⟨a₂.unit, hη₂⟩ ⟨a₁.counit, hε₁⟩ α).val =
      conjugateEquiv a₁ a₂ α.val := by
  ext y
  simp [conjugateEquiv_apply_app]

/-- With the actual unit and counit, the identity-side inverse pasting forgets to Mathlib's
inverse conjugate transformation. -/
theorem equivariantUnmate_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : G₁ ⟶ G₂) :
    (ModuleFunctor.equivariantUnmate ⟨a₁.unit, hη₁⟩ ⟨a₂.counit, hε₂⟩ β).val =
      (conjugateEquiv a₁ a₂).symm β.val := by
  ext x
  simp [conjugateEquiv_symm_apply_app]

/-- Contravariant conjugation for parallel adjoint module functors: the identity-side
`equivariantMates`, transported along the unitors. -/
def equivariantConjugate (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C) :
    (F₂ ⟶ F₁) ≃ (G₁ ⟶ G₂) :=
  ((idComp F₂).homCongr (compId F₁)).symm.trans <|
    (a₁.equivariantMates a₂ hη₁ hε₁ hη₂ hε₂ (V := ModuleFunctor.id)
      (W := ModuleFunctor.id)).trans ((compId G₁).homCongr (idComp G₂))

/-- Conjugation is the identity-side instance of `equivariantMates`, transported along the
unitors. -/
theorem equivariantConjugate_eq_equivariantMates (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C) :
    a₁.equivariantConjugate a₂ hη₁ hε₁ hη₂ hε₂ =
      ((idComp F₂).homCongr (compId F₁)).symm.trans
        ((a₁.equivariantMates a₂ hη₁ hε₁ hη₂ hε₂ (V := ModuleFunctor.id)
          (W := ModuleFunctor.id)).trans ((compId G₁).homCongr (idComp G₂))) := by
  unfold equivariantConjugate
  rfl

/-- The underlying transformation of equivariant conjugation is Mathlib's conjugation. -/
@[simp] theorem equivariantConjugate_apply_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (α : F₂ ⟶ F₁) :
    (a₁.equivariantConjugate a₂ hη₁ hε₁ hη₂ hε₂ α).val = conjugateEquiv a₁ a₂ α.val := by
  ext y
  simp [equivariantConjugate_eq_equivariantMates, conjugateEquiv_apply_app, Iso.homCongr]

/-- The underlying transformation of inverse equivariant conjugation is Mathlib's inverse
conjugation. -/
@[simp] theorem equivariantConjugate_symm_apply_val (a₁ : F₁.toFunctor ⊣ G₁.toFunctor)
    (a₂ : F₂.toFunctor ⊣ G₂.toFunctor)
    (hη₁ : NatTrans.IsLeftLinear a₁.unit C) (hε₁ : NatTrans.IsLeftLinear a₁.counit C)
    (hη₂ : NatTrans.IsLeftLinear a₂.unit C) (hε₂ : NatTrans.IsLeftLinear a₂.counit C)
    (β : G₁ ⟶ G₂) :
    ((a₁.equivariantConjugate a₂ hη₁ hε₁ hη₂ hε₂).symm β).val =
      (conjugateEquiv a₁ a₂).symm β.val := by
  ext x
  simp [equivariantConjugate_eq_equivariantMates, conjugateEquiv_symm_apply_app, Iso.homCongr]

end Parallel

end CategoryTheory.Adjunction
