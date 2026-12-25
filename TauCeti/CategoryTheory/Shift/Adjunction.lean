/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Shift compatibility of conjugate natural transformations

For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, Mathlib's `CategoryTheory.conjugateEquiv` sends
a transformation `L₂ ⟶ L₁` to one from `R₁` to `R₂`. Its inverse preserves shift compatibility
when the first unit and the second counit respect shifts. In particular, a shift-compatible
isomorphism of a right adjoint with the identity induces a shift-compatible isomorphism
`CategoryTheory.Adjunction.leftAdjointIdIso` if the counit respects shifts.
-/

public section

namespace CategoryTheory.Adjunction

/-- The conjugate of a shift-compatible transformation of right adjoints respects shifts
if the unit of the first adjunction and the counit of the second respect shifts. -/
instance conjugateEquiv_symm_commShift {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : R₁ ⟶ R₂) (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A]
    [L₁.CommShift A] [L₂.CommShift A] [R₁.CommShift A] [R₂.CommShift A]
    [NatTrans.CommShift adj₁.unit A] [NatTrans.CommShift adj₂.counit A]
    [NatTrans.CommShift α A] : NatTrans.CommShift ((conjugateEquiv adj₁ adj₂).symm α) A := by
  -- Express the component formula as a composite of shift-compatible transformations.
  convert (inferInstance : NatTrans.CommShift
    (L₂.leftUnitor.inv ≫ Functor.whiskerRight adj₁.unit L₂ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft L₁ (Functor.whiskerRight α L₂ ≫ adj₂.counit) ≫ L₁.rightUnitor.hom) A)
    using 1
  ext X
  simp

/-- The identity comparison of a left adjoint respects shifts when the counit and the
identity comparison of its right adjoint respect shifts. -/
instance leftAdjointIdIso_hom_commShift {C : Type*} [Category* C] {F G : C ⥤ C}
    (adj : F ⊣ G) (e : G ≅ 𝟭 C) (A : Type*) [AddMonoid A] [HasShift C A]
    [F.CommShift A] [G.CommShift A] [NatTrans.CommShift adj.counit A]
    [NatTrans.CommShift e.hom A] : NatTrans.CommShift (adj.leftAdjointIdIso e).hom A :=
  -- By definition the forward map is the conjugate of e.inv.
  conjugateEquiv_symm_commShift .id adj e.inv A

end CategoryTheory.Adjunction
