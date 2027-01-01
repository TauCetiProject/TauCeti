/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Uniqueness of adjoints

This file supplements `Mathlib.CategoryTheory.Adjunction.Unique` with compatibility of the
adjunction hom-set bijection under `Adjunction.rightAdjointUniq`
(`CategoryTheory.Adjunction.homEquiv_comp_rightAdjointUniq_hom_app`) and
`Adjunction.leftAdjointUniq`
(`CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_hom_app_comp`), with the fact that
`Adjunction.leftAdjointUniq` is conjugate to the identity of the right adjoint
(`CategoryTheory.Adjunction.conjugateEquiv_leftAdjointUniq_hom`), and with invariance of
mates when both left adjoints are replaced through `Adjunction.leftAdjointUniq`
(`CategoryTheory.Adjunction.mateEquiv_leftAdjointUniq`).
-/

public section

namespace CategoryTheory.Adjunction

open Category

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- For any two right adjoints to the same left adjoint, postcomposing the hom-set bijection with
the comparison `rightAdjointUniq` yields the second adjunction's hom-set bijection. -/
@[reassoc (attr := simp)]
theorem homEquiv_comp_rightAdjointUniq_hom_app {F : C ⥤ D} {G G' : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F ⊣ G') {x : C} {y : D} (f : F.obj x ⟶ y) :
    adj1.homEquiv x y f ≫ (rightAdjointUniq adj1 adj2).hom.app y = adj2.homEquiv x y f := by
  rw [homEquiv_unit, homEquiv_unit, Category.assoc, (rightAdjointUniq adj1 adj2).hom.naturality f,
    unit_rightAdjointUniq_hom_app_assoc]

/-- For any two left adjoints to the same right adjoint, applying the first adjunction's hom-set
bijection after precomposing with the comparison `leftAdjointUniq` yields the second adjunction's
hom-set bijection. -/
@[simp]
theorem homEquiv_leftAdjointUniq_hom_app_comp {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) {x : C} {y : D} (f : F'.obj x ⟶ y) :
    adj1.homEquiv x y ((leftAdjointUniq adj1 adj2).hom.app x ≫ f) = adj2.homEquiv x y f := by
  rw [homEquiv_naturality_right, homEquiv_leftAdjointUniq_hom_app, homEquiv_unit]

/-- The comparison of two left adjoints of `G` is conjugate to the identity of `G`. -/
@[simp]
theorem conjugateEquiv_leftAdjointUniq_hom {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj2 adj1 (leftAdjointUniq adj1 adj2).hom = 𝟙 G := by
  simp [leftAdjointUniq]

/-- The inverse of the comparison of two left adjoints of `G` is conjugate to the identity of
`G`. -/
@[simp]
theorem conjugateEquiv_leftAdjointUniq_inv {F F' : C ⥤ D} {G : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G) :
    conjugateEquiv adj1 adj2 (leftAdjointUniq adj1 adj2).inv = 𝟙 G := by
  simp [leftAdjointUniq]

section Mates

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L₁ L₁' : C ⥤ D} {R₁ : D ⥤ C}
    {L₂ L₂' : E ⥤ F} {R₂ : F ⥤ E}
    {G : C ⥤ E} {H : D ⥤ F}

/-- The mate is unchanged when the two left adjoints are replaced by canonically
isomorphic left adjoints with the same right adjoint. -/
theorem mateEquiv_leftAdjointUniq (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁' ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (adj₂' : L₂' ⊣ R₂) (α : TwoSquare G L₁' L₂' H) :
    mateEquiv adj₁ adj₂
      ((α.whiskerLeft (leftAdjointUniq adj₁ adj₁').inv).whiskerRight
        (leftAdjointUniq adj₂ adj₂').hom) =
      mateEquiv adj₁' adj₂' α := by
  rw [mateEquiv_conjugateEquiv_vcomp _ adj₂', conjugateEquiv_mateEquiv_vcomp _ adj₁',
    conjugateEquiv_leftAdjointUniq_inv, conjugateEquiv_leftAdjointUniq_hom]
  ext P
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom]

end Mates

end CategoryTheory.Adjunction
