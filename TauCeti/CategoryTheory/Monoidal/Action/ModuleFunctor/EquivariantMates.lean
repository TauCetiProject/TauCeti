/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Equivariant mates of module functors

When both adjunctions have equivariant units and counits, the two mate pastings are
morphisms of module functors. Forgetting the equivariance recovers the ordinary mate
bijection. Taking the side functors to be identities gives contravariant conjugation.

## References

* E. Riehl, *Category Theory in Context*, Proposition 4.3.8 and Remark 4.3.9.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Definition 7.2.2 and Section 7.12.
-/

public section

namespace TauCeti.ModuleFunctor

open CategoryTheory MonoidalCategory

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]

variable {F₁ : ModuleFunctor R C M N} {G₁ : ModuleFunctor R C N M}
  {F₂ : ModuleFunctor R C P Q} {G₂ : ModuleFunctor R C Q P}
  {V : ModuleFunctor R C M P} {W : ModuleFunctor R C N Q}

/-- Paste an equivariant square with the second unit and the first counit. -/
private def mate (η₂ : id ⟶ comp F₂ G₂) (ε₁ : comp G₁ F₁ ⟶ id)
    (α : comp V F₂ ⟶ comp F₁ W) : comp G₁ V ⟶ comp W G₂ :=
  (compId (comp G₁ V)).inv ≫
    compWhiskerLeft (comp G₁ V) η₂ ≫
    (compAssoc G₁ V (comp F₂ G₂)).hom ≫
    compWhiskerLeft G₁ (compAssoc V F₂ G₂).inv ≫
    compWhiskerLeft G₁ (compWhiskerRight G₂ α) ≫
    compWhiskerLeft G₁ (compAssoc F₁ W G₂).hom ≫
    (compAssoc G₁ F₁ (comp W G₂)).inv ≫
    compWhiskerRight (comp W G₂) ε₁ ≫
    (idComp (comp W G₂)).hom

/-- Paste an equivariant right-adjoint square with the first unit and the second counit. -/
private def inverseMate (η₁ : id ⟶ comp F₁ G₁) (ε₂ : comp G₂ F₂ ⟶ id)
    (β : comp G₁ V ⟶ comp W G₂) : comp V F₂ ⟶ comp F₁ W :=
  (idComp (comp V F₂)).inv ≫
    compWhiskerRight (comp V F₂) η₁ ≫
    (compAssoc (comp F₁ G₁) V F₂).inv ≫
    compWhiskerRight F₂ (compAssoc F₁ G₁ V).hom ≫
    compWhiskerRight F₂ (compWhiskerLeft F₁ β) ≫
    compWhiskerRight F₂ (compAssoc F₁ W G₂).inv ≫
    (compAssoc (comp F₁ W) G₂ F₂).hom ≫
    compWhiskerLeft (comp F₁ W) ε₂ ≫
    (compId (comp F₁ W)).hom

variable (adj₁ : F₁.toFunctor ⊣ G₁.toFunctor) (adj₂ : F₂.toFunctor ⊣ G₂.toFunctor)
  (η₁ : id ⟶ comp F₁ G₁) (ε₁ : comp G₁ F₁ ⟶ id)
  (η₂ : id ⟶ comp F₂ G₂) (ε₂ : comp G₂ F₂ ⟶ id)
  (hη₁ : η₁.val = adj₁.unit) (hε₁ : ε₁.val = adj₁.counit)
  (hη₂ : η₂.val = adj₂.unit) (hε₂ : ε₂.val = adj₂.counit)

include hε₁ hη₂ in
private theorem mate_val (α : comp V F₂ ⟶ comp F₁ W) :
    (mate η₂ ε₁ α).val = CategoryTheory.mateEquiv adj₁ adj₂ α.val := by
  simp only [mate, CategoryTheory.mateEquiv_apply, comp_val, compWhiskerLeft_val,
    compWhiskerRight_val, compAssoc_hom_val, compAssoc_inv_val, compId_inv_val, idComp_hom_val,
    hη₂, hε₁]

include hη₁ hε₂ in
private theorem inverseMate_val (β : comp G₁ V ⟶ comp W G₂) :
    (inverseMate η₁ ε₂ β).val = (CategoryTheory.mateEquiv adj₁ adj₂).symm β.val := by
  simp only [inverseMate, CategoryTheory.mateEquiv_symm_apply, comp_val, compWhiskerLeft_val,
    compWhiskerRight_val, compAssoc_hom_val, compAssoc_inv_val, idComp_inv_val, compId_hom_val,
    hη₁, hε₂]

include hη₁ hε₁ hη₂ hε₂ in
/-- The mates equivalence for equivariant squares of module functors with equivariant
units and counits on the two adjunctions. -/
def mateEquiv : (comp V F₂ ⟶ comp F₁ W) ≃ (comp G₁ V ⟶ comp W G₂) where
  toFun := mate η₂ ε₁
  invFun := inverseMate η₁ ε₂
  left_inv α := by
    apply hom_ext
    rw [inverseMate_val adj₁ adj₂ η₁ ε₂ hη₁ hε₂, mate_val adj₁ adj₂ ε₁ η₂ hε₁ hη₂]
    exact (CategoryTheory.mateEquiv adj₁ adj₂).left_inv α.val
  right_inv β := by
    apply hom_ext
    rw [mate_val adj₁ adj₂ ε₁ η₂ hε₁ hη₂, inverseMate_val adj₁ adj₂ η₁ ε₂ hη₁ hε₂]
    exact (CategoryTheory.mateEquiv adj₁ adj₂).right_inv β.val

/-- The forward equivariant mate forgets to the ordinary mate. -/
theorem mateEquiv_apply_val (α : comp V F₂ ⟶ comp F₁ W) :
    (mateEquiv adj₁ adj₂ η₁ ε₁ η₂ ε₂ hη₁ hε₁ hη₂ hε₂ α).val =
      CategoryTheory.mateEquiv adj₁ adj₂ α.val :=
  mate_val adj₁ adj₂ ε₁ η₂ hε₁ hη₂ α

/-- The inverse equivariant mate forgets to the ordinary inverse mate. -/
theorem mateEquiv_symm_apply_val (β : comp G₁ V ⟶ comp W G₂) :
    ((mateEquiv adj₁ adj₂ η₁ ε₁ η₂ ε₂ hη₁ hε₁ hη₂ hε₂).symm β).val =
      (CategoryTheory.mateEquiv adj₁ adj₂).symm β.val :=
  inverseMate_val adj₁ adj₂ η₁ ε₂ hη₁ hε₂ β


/-- The mate of a square is characterized by the unit equation on components. -/
theorem mateEquiv_eq_iff_unit (α : comp V F₂ ⟶ comp F₁ W) (β : comp G₁ V ⟶ comp W G₂) :
    mateEquiv adj₁ adj₂ η₁ ε₁ η₂ ε₂ hη₁ hε₁ hη₂ hε₂ α = β ↔
      ∀ x : M, V.toFunctor.map (adj₁.unit.app x) ≫ β.val.app (F₁.toFunctor.obj x) =
        adj₂.unit.app (V.toFunctor.obj x) ≫ G₂.toFunctor.map (α.val.app x) := by
  constructor
  · intro h x
    rw [← h, mateEquiv_apply_val]
    exact unit_mateEquiv adj₁ adj₂ α.val x
  · intro h
    apply (mateEquiv adj₁ adj₂ η₁ ε₁ η₂ ε₂ hη₁ hε₁ hη₂ hε₂).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hom_ext
    ext x
    apply (adj₂.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, mateEquiv_symm_apply_val]
    exact (h x).symm.trans (unit_mateEquiv_symm adj₁ adj₂ β.val x)

/-- The mate of a square is characterized by the counit equation on components. -/
theorem mateEquiv_eq_iff_counit (α : comp V F₂ ⟶ comp F₁ W) (β : comp G₁ V ⟶ comp W G₂) :
    mateEquiv adj₁ adj₂ η₁ ε₁ η₂ ε₂ hη₁ hε₁ hη₂ hε₂ α = β ↔
      ∀ y : N, F₂.toFunctor.map (β.val.app y) ≫ adj₂.counit.app (W.toFunctor.obj y) =
        α.val.app (G₁.toFunctor.obj y) ≫ W.toFunctor.map (adj₁.counit.app y) := by
  constructor
  · intro h y
    rw [← h, mateEquiv_apply_val]
    exact mateEquiv_counit adj₁ adj₂ α.val y
  · intro h
    apply hom_ext
    ext y
    apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, mateEquiv_apply_val]
    rw [mateEquiv_counit adj₁ adj₂ α.val y]
    exact (h y).symm


section Conjugate

variable {L₁ L₂ : ModuleFunctor R C M N} {K₁ K₂ : ModuleFunctor R C N M}
  (a₁ : L₁.toFunctor ⊣ K₁.toFunctor) (a₂ : L₂.toFunctor ⊣ K₂.toFunctor)
  (u₁ : id ⟶ comp L₁ K₁) (c₁ : comp K₁ L₁ ⟶ id)
  (u₂ : id ⟶ comp L₂ K₂) (c₂ : comp K₂ L₂ ⟶ id)
  (hu₁ : u₁.val = a₁.unit) (hc₁ : c₁.val = a₁.counit)
  (hu₂ : u₂.val = a₂.unit) (hc₂ : c₂.val = a₂.counit)

/-- The conjugate of an equivariant transformation of left adjoints reverses its direction
between the right adjoints. -/
def conjugateEquiv : (L₂ ⟶ L₁) ≃ (K₁ ⟶ K₂) :=
  calc
    (L₂ ⟶ L₁) ≃ (comp id L₂ ⟶ comp L₁ id) :=
      (Iso.homCongr (idComp L₂) (compId L₁)).symm
    _ ≃ (comp K₁ id ⟶ comp id K₂) :=
      mateEquiv a₁ a₂ u₁ c₁ u₂ c₂ hu₁ hc₁ hu₂ hc₂
    _ ≃ (K₁ ⟶ K₂) := Iso.homCongr (compId K₁) (idComp K₂)

/-- Equivariant conjugation forgets to ordinary conjugation. -/
theorem conjugateEquiv_apply_val (α : L₂ ⟶ L₁) :
    (conjugateEquiv a₁ a₂ u₁ c₁ u₂ c₂ hu₁ hc₁ hu₂ hc₂ α).val =
      CategoryTheory.conjugateEquiv a₁ a₂ α.val := by
  change ((compId K₁).inv ≫ mateEquiv a₁ a₂ u₁ c₁ u₂ c₂ hu₁ hc₁ hu₂ hc₂
    ((idComp L₂).hom ≫ α ≫ (compId L₁).inv) ≫ (idComp K₂).hom).val =
      K₁.toFunctor.rightUnitor.inv ≫ CategoryTheory.mateEquiv a₁ a₂
        (L₂.toFunctor.leftUnitor.hom ≫ α.val ≫ L₁.toFunctor.rightUnitor.inv) ≫
        K₂.toFunctor.leftUnitor.hom
  simp only [comp_val, mateEquiv_apply_val, idComp_hom_val, compId_inv_val]

/-- The inverse of equivariant conjugation forgets to the ordinary inverse. -/
theorem conjugateEquiv_symm_apply_val (β : K₁ ⟶ K₂) :
    ((conjugateEquiv a₁ a₂ u₁ c₁ u₂ c₂ hu₁ hc₁ hu₂ hc₂).symm β).val =
      (CategoryTheory.conjugateEquiv a₁ a₂).symm β.val := by
  apply (CategoryTheory.conjugateEquiv a₁ a₂).injective
  rw [Equiv.apply_symm_apply, ← conjugateEquiv_apply_val a₁ a₂ u₁ c₁ u₂ c₂ hu₁ hc₁ hu₂ hc₂,
    Equiv.apply_symm_apply]

end Conjugate

end TauCeti.ModuleFunctor
