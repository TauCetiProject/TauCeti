/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Small
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# The split Grothendieck group of projectives

An additive functor preserving projectives induces a map on the split Grothendieck
groups of the projective subcategories. For an abelian category the inclusion of
the projective subcategory induces the Cartan homomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' v v' u u'

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} (isProjective C).FullSubcategory]

/-- The split Grothendieck group of the full subcategory of projective objects. -/
abbrev ProjectiveK0 : Type w := SplitK0.{w} (isProjective C).FullSubcategory

namespace ProjectiveK0

section Functoriality

variable {C} {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  [EssentiallySmall.{w'} (isProjective D).FullSubcategory]

/-- The map on split projective classes induced by a projective-preserving additive functor. -/
noncomputable def map (F : C ⥤ D) [F.Additive]
    (h : ∀ P : (isProjective C).FullSubcategory, Projective (F.obj P.obj)) :
    ProjectiveK0.{w} C →+ ProjectiveK0.{w'} D :=
  SplitK0.map ((isProjective D).lift ((isProjective C).ι ⋙ F) h)

@[simp]
theorem map_of (F : C ⥤ D) [F.Additive]
    (h : ∀ P : (isProjective C).FullSubcategory, Projective (F.obj P.obj))
    (P : (isProjective C).FullSubcategory) :
    map F h (SplitK0.of P : ProjectiveK0.{w} C) =
      (SplitK0.of ⟨F.obj P.obj, h P⟩ : ProjectiveK0.{w'} D) :=
  SplitK0.map_of _ P

end Functoriality

end ProjectiveK0

section Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]

/-- The Cartan homomorphism from split projective classes to the abelian Grothendieck group. -/
noncomputable def ProjectiveK0.toAbelianK0 : ProjectiveK0.{w} A →+ AbelianK0.{w} A :=
  (AbelianK0.fromSplit A).comp (SplitK0.map (isProjective A).ι)

@[simp]
theorem _root_.CategoryTheory.ObjectProperty.FullSubcategory.toAbelianK0_of
    (P : (isProjective A).FullSubcategory) :
    ProjectiveK0.toAbelianK0 (SplitK0.of P : ProjectiveK0.{w} A) = AbelianK0.of P.obj := by
  simp [ProjectiveK0.toAbelianK0]

/-- The Cartan homomorphism with target the Grothendieck group of the abelian exact structure. -/
noncomputable def ProjectiveK0.toExactK0 :
    ProjectiveK0.{w} A →+ ExactK0.{w} (ExactStructure.abelian A) :=
  (AbelianK0.toExactK0 A).toAddMonoidHom.comp ProjectiveK0.toAbelianK0

@[simp]
theorem ProjectiveK0.abelianK0_toExactK0 (p : ProjectiveK0.{w} A) :
    AbelianK0.toExactK0 A (toAbelianK0 p) = toExactK0 p := by
  rfl

@[simp]
theorem _root_.CategoryTheory.ObjectProperty.FullSubcategory.toExactK0_of
    (P : (isProjective A).FullSubcategory) :
    ProjectiveK0.toExactK0 (SplitK0.of P : ProjectiveK0.{w} A) = ExactK0.of P.obj :=
  calc
    _ = AbelianK0.toExactK0 A (ProjectiveK0.toAbelianK0 (SplitK0.of P)) :=
      (ProjectiveK0.abelianK0_toExactK0 _).symm
    _ = AbelianK0.toExactK0 A (AbelianK0.of P.obj) := congrArg _ P.toAbelianK0_of
    _ = _ := AbelianK0.toExactK0_of P.obj

end Comparison

end TauCeti
