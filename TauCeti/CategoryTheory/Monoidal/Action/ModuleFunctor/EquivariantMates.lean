/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Equivariant mates of module functors

Mathlib's mates bijection `CategoryTheory.mateEquiv` carries a square of left adjoints to a
square of right adjoints. This file shows that the bijection preserves equivariance in both
directions, as soon as the units and counits of the two adjunctions are equivariant, and
restricts it to a bijection of morphisms of module functors.

* `CategoryTheory.Adjunction.mateEquiv_eq_iff_unit` and
  `CategoryTheory.Adjunction.mateEquiv_eq_iff_counit` characterize a mate by its unit or counit
  equation on components. They hold for arbitrary adjunctions and arbitrary natural
  transformations, with no invertibility and no linearity.
* `CategoryTheory.Adjunction.conjugateEquiv_eq_mateEquiv` and
  `CategoryTheory.Adjunction.conjugateEquiv_symm_eq_mateEquiv_symm` exhibit conjugation as the
  mate for identity side functors, conjugated by the unitors.
* `CategoryTheory.Adjunction.isLeftLinear_mateEquiv` and
  `CategoryTheory.Adjunction.isLeftLinear_mateEquiv_symm` are the two preservation statements for
  `CategoryTheory.NatTrans.IsLeftLinear`; they need only the lax left-linear structures of the six
  functors, so a right adjoint carrying no more than that structure is allowed.
  `CategoryTheory.Adjunction.isLeftLinear_conjugateEquiv` and its inverse specialize them.
* `CategoryTheory.Adjunction.equivariantMateEquiv` and
  `CategoryTheory.Adjunction.equivariantConjugateEquiv` restrict Mathlib's two equivalences along
  those instances with `Equiv.subtypeEquiv`; reflection of equivariance comes from preservation in
  the other direction and `Equiv.symm_apply_apply`. The underlying transformation of an
  equivariant mate or conjugate is then definitionally the ordinary one, the component criteria
  are bundled corollaries, and equivariant conjugation carries the identity and
  reversed-composition laws of ordinary conjugation.

## References

* E. Riehl, *Category Theory in Context*, Proposition 4.3.8 and Remark 4.3.9.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Definition 7.2.2 and Section 7.12.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex, and by Claude.
-/

public section

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction TauCeti

/-! ### Component criteria for ordinary mates

A mate is determined by its unit equation, and also by its counit equation. Neither statement
needs the square or the transformations to be invertible, and neither needs any linearity. -/

section Criteria

variable {M : Type*} [Category* M] {N : Type*} [Category* N]
  {P : Type*} [Category* P] {Q : Type*} [Category* Q]
  {F₁ : M ⥤ N} {G₁ : N ⥤ M} {F₂ : P ⥤ Q} {G₂ : Q ⥤ P} {V : M ⥤ P} {W : N ⥤ Q}
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)

/-- A transformation of right-adjoint squares is the mate of `α` exactly when the unit equation
holds on all components. -/
theorem mateEquiv_eq_iff_unit (α : TwoSquare V F₁ F₂ W) (β : TwoSquare G₁ W V G₂) :
    mateEquiv adj₁ adj₂ α = β ↔
      ∀ x : M, V.map (adj₁.unit.app x) ≫ β.app (F₁.obj x) =
        adj₂.unit.app (V.obj x) ≫ G₂.map (α.app x) := by
  constructor
  · intro h x
    rw [← h]
    exact unit_mateEquiv adj₁ adj₂ α x
  · intro h
    rw [← Equiv.eq_symm_apply]
    ext x
    apply (adj₂.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit]
    exact (h x).symm.trans (unit_mateEquiv_symm adj₁ adj₂ β x)

/-- A transformation of right-adjoint squares is the mate of `α` exactly when the counit equation
holds on all components. -/
theorem mateEquiv_eq_iff_counit (α : TwoSquare V F₁ F₂ W) (β : TwoSquare G₁ W V G₂) :
    mateEquiv adj₁ adj₂ α = β ↔
      ∀ y : N, F₂.map (β.app y) ≫ adj₂.counit.app (W.obj y) =
        α.app (G₁.obj y) ≫ W.map (adj₁.counit.app y) := by
  constructor
  · intro h y
    rw [← h]
    exact mateEquiv_counit adj₁ adj₂ α y
  · intro h
    ext y
    apply (adj₂.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit]
    rw [mateEquiv_counit adj₁ adj₂ α y]
    exact (h y).symm

end Criteria

/-! ### Conjugation as a mate

Mathlib defines `CategoryTheory.conjugateEquiv` as `CategoryTheory.mateEquiv` for identity side
functors, composed with unitors through `Iso.homCongr`. The next two lemmas record that
composite, so that statements about conjugates reduce to statements about mates without
unfolding `Iso.homCongr` or the equivalence itself. -/

section ConjugateAsMate

variable {M : Type*} [Category* M] {N : Type*} [Category* N]
  {L₁ L₂ : M ⥤ N} {K₁ K₂ : N ⥤ M} (a₁ : L₁ ⊣ K₁) (a₂ : L₂ ⊣ K₂)

/-- Conjugation is the mate for identity side functors, conjugated by the unitors. -/
theorem conjugateEquiv_eq_mateEquiv (α : L₂ ⟶ L₁) :
    conjugateEquiv a₁ a₂ α =
      K₁.rightUnitor.inv ≫
        mateEquiv a₁ a₂ (L₂.leftUnitor.hom ≫ α ≫ L₁.rightUnitor.inv) ≫
        K₂.leftUnitor.hom := (rfl)

/-- Inverse conjugation is the inverse mate for identity side functors, conjugated by the
unitors. -/
theorem conjugateEquiv_symm_eq_mateEquiv_symm (β : K₁ ⟶ K₂) :
    (conjugateEquiv a₁ a₂).symm β =
      L₂.leftUnitor.inv ≫
        (mateEquiv a₁ a₂).symm (K₁.rightUnitor.hom ≫ β ≫ K₂.leftUnitor.inv) ≫
        L₁.rightUnitor.hom := (rfl)

end ConjugateAsMate

/-! ### Equivariance of ordinary mates

Only the lax left-linear structures of the six functors are needed, together with the
equivariance of the unit and the counit that the relevant pasting uses. -/

section Equivariance

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [MonoidalLeftAction C N]
  {P : Type*} [Category* P] [MonoidalLeftAction C P]
  {Q : Type*} [Category* Q] [MonoidalLeftAction C Q]
  {F₁ : M ⥤ N} {G₁ : N ⥤ M} {F₂ : P ⥤ Q} {G₂ : Q ⥤ P} {V : M ⥤ P} {W : N ⥤ Q}
  [F₁.LaxLeftLinear C] [G₁.LaxLeftLinear C] [F₂.LaxLeftLinear C] [G₂.LaxLeftLinear C]
  [V.LaxLeftLinear C] [W.LaxLeftLinear C]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)

/-- The mate of an equivariant square is equivariant: its pasting uses the second unit and the
first counit, which are assumed equivariant. -/
instance isLeftLinear_mateEquiv [NatTrans.IsLeftLinear adj₂.unit C]
    [NatTrans.IsLeftLinear adj₁.counit C] (α : TwoSquare V F₁ F₂ W)
    [NatTrans.IsLeftLinear α C] : NatTrans.IsLeftLinear (mateEquiv adj₁ adj₂ α) C := by
  rw [mateEquiv_apply]
  infer_instance

/-- The inverse mate of an equivariant square of right adjoints is equivariant: its pasting uses
the first unit and the second counit, which are assumed equivariant. -/
instance isLeftLinear_mateEquiv_symm [NatTrans.IsLeftLinear adj₁.unit C]
    [NatTrans.IsLeftLinear adj₂.counit C] (β : TwoSquare G₁ W V G₂)
    [NatTrans.IsLeftLinear β C] :
    NatTrans.IsLeftLinear ((mateEquiv adj₁ adj₂).symm β) C := by
  rw [mateEquiv_symm_apply]
  infer_instance

end Equivariance

section ConjugateEquivariance

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [MonoidalLeftAction C N]
  {L₁ L₂ : M ⥤ N} {K₁ K₂ : N ⥤ M}
  [L₁.LaxLeftLinear C] [L₂.LaxLeftLinear C] [K₁.LaxLeftLinear C] [K₂.LaxLeftLinear C]
  (a₁ : L₁ ⊣ K₁) (a₂ : L₂ ⊣ K₂)

/-- The conjugate of an equivariant transformation of left adjoints is equivariant. -/
instance isLeftLinear_conjugateEquiv [NatTrans.IsLeftLinear a₂.unit C]
    [NatTrans.IsLeftLinear a₁.counit C] (α : L₂ ⟶ L₁) [NatTrans.IsLeftLinear α C] :
    NatTrans.IsLeftLinear (conjugateEquiv a₁ a₂ α) C := by
  rw [conjugateEquiv_eq_mateEquiv]
  infer_instance

/-- The inverse conjugate of an equivariant transformation of right adjoints is equivariant. -/
instance isLeftLinear_conjugateEquiv_symm [NatTrans.IsLeftLinear a₁.unit C]
    [NatTrans.IsLeftLinear a₂.counit C] (β : K₁ ⟶ K₂) [NatTrans.IsLeftLinear β C] :
    NatTrans.IsLeftLinear ((conjugateEquiv a₁ a₂).symm β) C := by
  rw [conjugateEquiv_symm_eq_mateEquiv_symm]
  infer_instance

end ConjugateEquivariance

/-! ### The equivariant mates bijection -/

section Mates

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {P : Type*} [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]
  {Q : Type*} [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]
  {F₁ : ModuleFunctor R C M N} {G₁ : ModuleFunctor R C N M}
  {F₂ : ModuleFunctor R C P Q} {G₂ : ModuleFunctor R C Q P}
  {V : ModuleFunctor R C M P} {W : ModuleFunctor R C N Q}
  (adj₁ : F₁.toFunctor ⊣ G₁.toFunctor) (adj₂ : F₂.toFunctor ⊣ G₂.toFunctor)
  [NatTrans.IsLeftLinear adj₁.unit C] [NatTrans.IsLeftLinear adj₁.counit C]
  [NatTrans.IsLeftLinear adj₂.unit C] [NatTrans.IsLeftLinear adj₂.counit C]

/-- Mathlib's mates bijection restricted to equivariant squares of module functors, for two
adjunctions whose units and counits are equivariant. -/
def equivariantMateEquiv :
    (ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W) ≃
      (ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :=
  Equiv.subtypeEquiv (mateEquiv adj₁ adj₂) fun α => by
    constructor
    · intro h
      infer_instance
    · intro h
      have key : NatTrans.IsLeftLinear
          ((mateEquiv adj₁ adj₂).symm (mateEquiv adj₁ adj₂ α)) C := inferInstance
      rwa [Equiv.symm_apply_apply] at key

/-- The forward equivariant mate forgets to the ordinary mate. -/
@[simp] theorem equivariantMateEquiv_apply_val (α : ModuleFunctor.comp V F₂ ⟶
    ModuleFunctor.comp F₁ W) :
    (equivariantMateEquiv adj₁ adj₂ α).val = mateEquiv adj₁ adj₂ α.val := (rfl)

/-- The inverse equivariant mate forgets to the ordinary inverse mate. -/
@[simp] theorem equivariantMateEquiv_symm_apply_val (β : ModuleFunctor.comp G₁ V ⟶
    ModuleFunctor.comp W G₂) :
    ((equivariantMateEquiv adj₁ adj₂).symm β).val = (mateEquiv adj₁ adj₂).symm β.val := (rfl)

/-- The equivariant mate of a square is characterized by the unit equation on components. -/
theorem equivariantMateEquiv_eq_iff_unit
    (α : ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W)
    (β : ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :
    equivariantMateEquiv adj₁ adj₂ α = β ↔
      ∀ x : M, V.toFunctor.map (adj₁.unit.app x) ≫ β.val.app (F₁.toFunctor.obj x) =
        adj₂.unit.app (V.toFunctor.obj x) ≫ G₂.toFunctor.map (α.val.app x) := by
  rw [← Subtype.coe_inj, equivariantMateEquiv_apply_val,
    mateEquiv_eq_iff_unit adj₁ adj₂ α.val β.val]

/-- The equivariant mate of a square is characterized by the counit equation on components. -/
theorem equivariantMateEquiv_eq_iff_counit
    (α : ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W)
    (β : ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) :
    equivariantMateEquiv adj₁ adj₂ α = β ↔
      ∀ y : N, F₂.toFunctor.map (β.val.app y) ≫ adj₂.counit.app (W.toFunctor.obj y) =
        α.val.app (G₁.toFunctor.obj y) ≫ W.toFunctor.map (adj₁.counit.app y) := by
  rw [← Subtype.coe_inj, equivariantMateEquiv_apply_val,
    mateEquiv_eq_iff_counit adj₁ adj₂ α.val β.val]

end Mates

/-! ### Equivariant conjugation -/

section Conjugate

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {L₁ L₂ L₃ : ModuleFunctor R C M N} {K₁ K₂ K₃ : ModuleFunctor R C N M}
  (a₁ : L₁.toFunctor ⊣ K₁.toFunctor) (a₂ : L₂.toFunctor ⊣ K₂.toFunctor)
  (a₃ : L₃.toFunctor ⊣ K₃.toFunctor)
  [NatTrans.IsLeftLinear a₁.unit C] [NatTrans.IsLeftLinear a₁.counit C]
  [NatTrans.IsLeftLinear a₂.unit C] [NatTrans.IsLeftLinear a₂.counit C]
  [NatTrans.IsLeftLinear a₃.unit C] [NatTrans.IsLeftLinear a₃.counit C]

/-- Mathlib's conjugation bijection restricted to equivariant transformations: the conjugate of
an equivariant transformation of left adjoints reverses its direction between the right
adjoints. -/
def equivariantConjugateEquiv : (L₂ ⟶ L₁) ≃ (K₁ ⟶ K₂) :=
  Equiv.subtypeEquiv (conjugateEquiv a₁ a₂) fun α => by
    constructor
    · intro h
      infer_instance
    · intro h
      have key : NatTrans.IsLeftLinear
          ((conjugateEquiv a₁ a₂).symm (conjugateEquiv a₁ a₂ α)) C := inferInstance
      rwa [Equiv.symm_apply_apply] at key

/-- Equivariant conjugation forgets to ordinary conjugation. -/
@[simp] theorem equivariantConjugateEquiv_apply_val (α : L₂ ⟶ L₁) :
    (equivariantConjugateEquiv a₁ a₂ α).val = conjugateEquiv a₁ a₂ α.val := (rfl)

/-- The inverse of equivariant conjugation forgets to the ordinary inverse. -/
@[simp] theorem equivariantConjugateEquiv_symm_apply_val (β : K₁ ⟶ K₂) :
    ((equivariantConjugateEquiv a₁ a₂).symm β).val = (conjugateEquiv a₁ a₂).symm β.val := (rfl)

/-- Equivariant conjugation along a single adjunction fixes the identity. -/
@[simp] theorem equivariantConjugateEquiv_id :
    equivariantConjugateEquiv a₁ a₁ (𝟙 L₁) = 𝟙 K₁ := by
  apply ModuleFunctor.hom_ext
  simp

/-- The inverse of equivariant conjugation along a single adjunction fixes the identity. -/
@[simp] theorem equivariantConjugateEquiv_symm_id :
    (equivariantConjugateEquiv a₁ a₁).symm (𝟙 K₁) = 𝟙 L₁ := by
  rw [Equiv.symm_apply_eq, equivariantConjugateEquiv_id]

/-- Equivariant conjugation reverses composition. -/
@[reassoc (attr := simp)]
theorem equivariantConjugateEquiv_comp (α : L₂ ⟶ L₁) (β : L₃ ⟶ L₂) :
    equivariantConjugateEquiv a₁ a₂ α ≫ equivariantConjugateEquiv a₂ a₃ β =
      equivariantConjugateEquiv a₁ a₃ (β ≫ α) := by
  apply ModuleFunctor.hom_ext
  simp

/-- The inverse of equivariant conjugation reverses composition. -/
@[reassoc (attr := simp)]
theorem equivariantConjugateEquiv_symm_comp (α : K₁ ⟶ K₂) (β : K₂ ⟶ K₃) :
    (equivariantConjugateEquiv a₂ a₃).symm β ≫ (equivariantConjugateEquiv a₁ a₂).symm α =
      (equivariantConjugateEquiv a₁ a₃).symm (α ≫ β) := by
  apply ModuleFunctor.hom_ext
  simp

end Conjugate

end CategoryTheory.Adjunction
