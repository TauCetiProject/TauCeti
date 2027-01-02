/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The comparison of a left derived functor with the termwise functor

Let `F : C ⥤ D` be an additive functor between abelian categories and `LF : D(C) ⥤ D(D)` a functor
with a natural transformation `α` to `F`, where `F` is applied on homotopy categories. This is the
data of a left derived functor of `F`. This file gives the resulting map `LF K ⟶ F K` for cochain
complexes `K`, with `F` applied termwise
(`CategoryTheory.Functor.leftDerivedComparison`).
-/

public section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] {F : C ⥤ D} [F.Additive]
  {LF : DerivedCategory C ⥤ DerivedCategory D}
  (α : Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)

/-- The comparison `LF K ⟶ F K` of a left derived functor with `F` applied termwise, for cochain
complexes `K`. It is the comparison `α` on the homotopy category, between the identifications of
`DerivedCategory.Q` with the quotient functor followed by `DerivedCategory.Qh`. -/
noncomputable def leftDerivedComparison : Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q where
  app K := LF.map ((quotientCompQhIso _).inv.app K) ≫
    α.app ((HomotopyCategory.quotient _ _).obj K) ≫
    Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
    (quotientCompQhIso _).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K)
  naturality K K' φ := by
    have h₁ := (quotientCompQhIso C).inv.naturality φ
    have h₂ := α.naturality ((HomotopyCategory.quotient _ _).map φ)
    have h₃ := Qh.congr_map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality φ)
    have h₄ := (quotientCompQhIso D).hom.naturality ((F.mapHomologicalComplex (.up ℤ)).map φ)
    simp only [Functor.map_comp] at h₃
    dsimp at h₁ h₂ h₃ h₄ ⊢
    simp only [Category.assoc]
    rw [← LF.map_comp_assoc, h₁, LF.map_comp_assoc, reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- The comparison `leftDerivedComparison` on a complex `K`. -/
lemma leftDerivedComparison_app (K : CochainComplex C ℤ) :
    (leftDerivedComparison α).app K = LF.map ((quotientCompQhIso _).inv.app K) ≫
      α.app ((HomotopyCategory.quotient _ _).obj K) ≫
      Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) ≫
      (quotientCompQhIso _).hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
  (rfl)

end CategoryTheory.Functor
