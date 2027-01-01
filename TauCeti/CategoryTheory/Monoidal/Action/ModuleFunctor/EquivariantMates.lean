/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# Equivariant mates of module functors

Mathlib's mates bijection `CategoryTheory.mateEquiv` carries a square of left adjoints to a
square of right adjoints. This file restricts it, and the conjugation bijection, to bijections
of morphisms of module functors.

The general ingredients are not here: they live in the canonical files they belong to. The
component criteria `CategoryTheory.Adjunction.mateEquiv_eq_iff_unit` and
`CategoryTheory.Adjunction.mateEquiv_eq_iff_counit`, which hold for arbitrary adjunctions and
arbitrary natural transformations, and the identification of conjugation with a mate for identity
side functors (`CategoryTheory.Adjunction.conjugateEquiv_eq_mateEquiv` and
`CategoryTheory.Adjunction.conjugateEquiv_symm_eq_mateEquiv_symm`), are in
`TauCeti.CategoryTheory.Adjunction.Mates`. The statements that the bijection preserves
equivariance in both directions, as soon as the units and counits the relevant pasting uses are
equivariant (`CategoryTheory.Adjunction.isLeftLinear_mateEquiv`,
`CategoryTheory.Adjunction.isLeftLinear_mateEquiv_symm`,
`CategoryTheory.Adjunction.isLeftLinear_conjugateEquiv` and
`CategoryTheory.Adjunction.isLeftLinear_conjugateEquiv_symm`), are in
`TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor`, stated for functors with no more than a
lax left-linear structure and available to every user of
`CategoryTheory.NatTrans.IsLeftLinear`. What remains here is the bundled, linear part:

* `CategoryTheory.Adjunction.equivariantMateEquiv` and
  `CategoryTheory.Adjunction.equivariantConjugateEquiv` restrict Mathlib's two equivalences along
  those instances with `Equiv.subtypeEquiv`. Only equivariance of the units is assumed:
  `CategoryTheory.Adjunction.isLeftLinear_counit_of_isLeftLinear_unit` derives equivariance of
  the counits from the invertible lineators of module functors. Reflection of equivariance comes
  from preservation in the other direction and `Equiv.symm_apply_apply`. The underlying
  transformation of an equivariant mate or conjugate is then definitionally the ordinary one,
  the component criteria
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
  [NatTrans.IsLeftLinear adj₁.unit C]
  [NatTrans.IsLeftLinear adj₂.unit C]

/-- Mathlib's mates bijection restricted to equivariant squares of module functors, for two
adjunctions whose units are equivariant. Their counits are then equivariant because module
functors have invertible lineators. -/
def equivariantMateEquiv :
    (ModuleFunctor.comp V F₂ ⟶ ModuleFunctor.comp F₁ W) ≃
      (ModuleFunctor.comp G₁ V ⟶ ModuleFunctor.comp W G₂) := by
  letI := adj₁.isLeftLinear_counit_of_isLeftLinear_unit (C := C)
  letI := adj₂.isLeftLinear_counit_of_isLeftLinear_unit (C := C)
  exact Equiv.subtypeEquiv (mateEquiv adj₁ adj₂) fun α => by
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
  [NatTrans.IsLeftLinear a₁.unit C]
  [NatTrans.IsLeftLinear a₂.unit C]
  [NatTrans.IsLeftLinear a₃.unit C]

/-- Mathlib's conjugation bijection restricted to equivariant transformations: the conjugate of
an equivariant transformation of left adjoints reverses its direction between the right
adjoints. -/
def equivariantConjugateEquiv : (L₂ ⟶ L₁) ≃ (K₁ ⟶ K₂) := by
  letI := a₁.isLeftLinear_counit_of_isLeftLinear_unit (C := C)
  letI := a₂.isLeftLinear_counit_of_isLeftLinear_unit (C := C)
  exact Equiv.subtypeEquiv (conjugateEquiv a₁ a₂) fun α => by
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
