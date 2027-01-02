/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Naturality of the derived composition comparison

Two squares identifying `F ⋙ Gᵢ` with `H ⋙ Pᵢ` can be related by transformations of the
outer functors `Gᵢ` and `Pᵢ`. If the squares commute with these transformations, then the
isomorphisms `Functor.rightDerivedCompIso` commute with the induced transformations as well.
In particular this lets one assemble comparisons for individual evaluation functors into
a comparison of presheaves.
-/

public section

namespace CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  (F : C ⥤ D) [F.Additive] {G₁ G₂ : D ⥤ D'}
  [G₁.Additive] [G₂.Additive] [G₁.PreservesHomology] [G₂.PreservesHomology]
  (H : C ⥤ C') [H.Additive] [H.PreservesInjectiveObjects] [H.PreservesHomology]
  {P₁ P₂ : C' ⥤ D'} [P₁.Additive] [P₂.Additive]

/-- The comparison of right derived functors for a commutative square is natural
in compatible transformations of its two outer functors. -/
@[reassoc]
theorem rightDerivedCompIso_hom_naturality
    (e₁ : F ⋙ G₁ ≅ H ⋙ P₁) (e₂ : F ⋙ G₂ ≅ H ⋙ P₂)
    (α : G₁ ⟶ G₂) (β : P₁ ⟶ P₂)
    (h : whiskerLeft F α ≫ e₂.hom = e₁.hom ≫ whiskerLeft H β) (n : ℕ) :
    whiskerLeft (F.rightDerived n) α ≫ (F.rightDerivedCompIso G₂ H P₂ e₂ n).hom =
      (F.rightDerivedCompIso G₁ H P₁ e₁ n).hom ≫ whiskerLeft H (β.rightDerived n) := by
  ext X
  simpa using congr_app (hcomp_comp_rightDerivedCompIso_hom e₁ e₂ (𝟙 F) α (𝟙 H) β (by
    ext Y
    simpa using congr_app h Y) n) X

end CategoryTheory.Functor
