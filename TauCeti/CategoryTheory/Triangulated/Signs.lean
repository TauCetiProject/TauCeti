/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.CategoryTheory.Triangulated.Basic

/-!
# Signs of triangle arrows

Negating the identity on the third object of a triangle `T` gives an isomorphism
`Triangle.mk T.mor₁ (-T.mor₂) (-T.mor₃) ≅ T`
(`CategoryTheory.Pretriangulated.Triangle.isoNegThird`). This comparison relates a rotated
mapping-cone triangle to the triangle obtained by negating its second and third arrows.
-/

public section

namespace CategoryTheory.Pretriangulated.Triangle

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Negating the third object of a triangle negates its two adjacent arrows. -/
noncomputable def isoNegThird (T : Triangle C) :
    Triangle.mk T.mor₁ (-T.mor₂) (-T.mor₃) ≅ T :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (-Iso.refl _)

variable (T : Triangle C)

@[simp]
theorem isoNegThird_hom_hom₁ : T.isoNegThird.hom.hom₁ = 𝟙 T.obj₁ := by
  simp [isoNegThird]

@[simp]
theorem isoNegThird_hom_hom₂ : T.isoNegThird.hom.hom₂ = 𝟙 T.obj₂ := by
  simp [isoNegThird]

@[simp]
theorem isoNegThird_hom_hom₃ : T.isoNegThird.hom.hom₃ = -𝟙 T.obj₃ := by
  simp [isoNegThird]

@[simp]
theorem isoNegThird_inv_hom₁ : T.isoNegThird.inv.hom₁ = 𝟙 T.obj₁ := by
  simp [isoNegThird]

@[simp]
theorem isoNegThird_inv_hom₂ : T.isoNegThird.inv.hom₂ = 𝟙 T.obj₂ := by
  simp [isoNegThird]

@[simp]
theorem isoNegThird_inv_hom₃ : T.isoNegThird.inv.hom₃ = -𝟙 T.obj₃ := by
  simp [isoNegThird]

end CategoryTheory.Pretriangulated.Triangle
