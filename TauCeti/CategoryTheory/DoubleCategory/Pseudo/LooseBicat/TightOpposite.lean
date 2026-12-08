/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite
public import TauCeti.CategoryTheory.Bicategory.Co

/-!
# The loose bicategory of the tight opposite

Reversing tight arrows and cells of a pseudo double category reverses the globular
2-cells while preserving loose composition. Thus the loose bicategory of the tight
opposite is the 2-cell dual of the original loose bicategory. The strict 2-functors
`TightOp.looseBicatToCo` and `TightOp.looseBicatOfCo` give this identification, including
whiskering, associators and unitors, and are mutually inverse.

On hom-categories the comparison is the existing functor `TightOp.looseHomToOp`.
This allows bicategorical constructions involving globular cells to be transported
through tight duality, rather than comparing each hom-category separately.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §2: tight duality of pseudo double categories.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: 2-cell duality.
-/

public section

universe u v w x

namespace TauCeti.TightOp

open CategoryTheory Opposite PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The loose bicategory of the tight opposite maps strictly to the 2-cell dual of
the original loose bicategory. The object and arrow maps are exposed to compute the
dependent types of the cell-map formulas. -/
@[expose]
def looseBicatToCo : StrictPseudofunctor (LooseBicat Dᵒᵖ) (Bicategory.Co (LooseBicat D)) :=
  StrictPseudofunctor.mk'
    { obj a := Bicategory.Co.co ⟨a.obj.unop⟩
      map := fun {a b} m ↦ op (Loose.unop (m : TightOp.Loose a.obj b.obj))
      map₂ := fun {a b _ _} α ↦
        Quiver.Hom.op (V := LooseHom a.obj.unop b.obj.unop)
          (Cell.unop (α : TightOp.Cell _ _ _ _))
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} m ↦ (looseHomToOp a.obj b.obj).map_id m
      map₂_comp := fun {a b _ _ _} α β ↦ (looseHomToOp a.obj b.obj).map_comp α β
      map₂_whisker_left := fun {a b c} _ _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        rw [← Bicategory.Co.op_whiskerLeft (a := (⟨a.obj.unop⟩ : LooseBicat D))
          (b := ⟨b.obj.unop⟩) (c := ⟨c.obj.unop⟩)]
        simp
      map₂_whisker_right := fun {a b c _ _} _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        rw [← Bicategory.Co.op_whiskerRight (a := (⟨a.obj.unop⟩ : LooseBicat D))
          (b := ⟨b.obj.unop⟩) (c := ⟨c.obj.unop⟩)]
        simp
      map₂_left_unitor := fun {a b} _ ↦ by
        simp only [eqToHom_refl, Category.id_comp]
        rw [← Bicategory.Co.op_leftUnitor_inv (a := (⟨a.obj.unop⟩ : LooseBicat D))
          (b := ⟨b.obj.unop⟩)]
        simp
      map₂_right_unitor := fun {a b} _ ↦ by
        simp only [eqToHom_refl, Category.id_comp]
        rw [← Bicategory.Co.op_rightUnitor_inv (a := (⟨a.obj.unop⟩ : LooseBicat D))
          (b := ⟨b.obj.unop⟩)]
        simp
      map₂_associator := fun {a b c d} _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        rw [← Bicategory.Co.op_associator_inv (a := (⟨a.obj.unop⟩ : LooseBicat D))
          (b := ⟨b.obj.unop⟩) (c := ⟨c.obj.unop⟩) (d := ⟨d.obj.unop⟩)]
        simp }

/-- The inverse comparison from the 2-cell dual to the loose bicategory of the tight
opposite. Its object and arrow maps compute in the dependent cell-map formulas. -/
@[expose]
def looseBicatOfCo : StrictPseudofunctor (Bicategory.Co (LooseBicat D)) (LooseBicat Dᵒᵖ) :=
  StrictPseudofunctor.mk'
    { obj a := ⟨op a.unco.obj⟩
      map := fun {a b} m ↦
        (Loose.op (unop m : PseudoDoubleCategoryStruct.Loose a.unco.obj b.unco.obj) :
          PseudoDoubleCategoryStruct.Loose (op a.unco.obj) (op b.unco.obj))
      map₂ := fun {a b _ _} α ↦
        (Cell.op (α.unop : PseudoDoubleCategoryStruct.Cell _ _ _ _) : TightOp.Cell _ _ _ _)
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_id := fun {a b} _ ↦ Cell.ext (by
        simp [LooseHom.id_def (a := op a.unco.obj) (b := op b.unco.obj),
          LooseHom.id_def (a := a.unco.obj) (b := b.unco.obj)])
      map₂_comp := fun {a b _ _ _} _ _ ↦ Cell.ext (by
        simp [LooseHom.comp_def (a := op a.unco.obj) (b := op b.unco.obj),
          LooseHom.comp_def (a := a.unco.obj) (b := b.unco.obj)])
      map₂_whisker_left _ _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_whisker_right _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_left_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_right_unitor _ := by
        simp only [eqToHom_refl, Category.id_comp]
        exact Cell.ext (by simp)
      map₂_associator _ _ _ := by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
        exact Cell.ext (by simp) }

@[simp]
theorem looseBicatToCo_obj (a : LooseBicat Dᵒᵖ) :
    (looseBicatToCo (D := D)).obj a = Bicategory.Co.co ⟨a.obj.unop⟩ := (rfl)

@[simp]
theorem looseBicatToCo_map {a b : LooseBicat Dᵒᵖ} (m : a ⟶ b) :
    (looseBicatToCo (D := D)).map m = op (Loose.unop (m : TightOp.Loose a.obj b.obj)) := (rfl)

@[simp]
theorem looseBicatToCo_map₂ {a b : LooseBicat Dᵒᵖ} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatToCo (D := D)).map₂ α =
      Quiver.Hom.op (V := LooseHom a.obj.unop b.obj.unop)
        (Cell.unop (α : TightOp.Cell _ _ _ _)) := (rfl)

@[simp]
theorem looseBicatOfCo_obj (a : Bicategory.Co (LooseBicat D)) :
    (looseBicatOfCo (D := D)).obj a = ⟨op a.unco.obj⟩ := (rfl)

@[simp]
theorem looseBicatOfCo_map {a b : Bicategory.Co (LooseBicat D)} (m : a ⟶ b) :
    (looseBicatOfCo (D := D)).map m = Loose.op (unop m) := (rfl)

@[simp]
theorem looseBicatOfCo_map₂ {a b : Bicategory.Co (LooseBicat D)} {m n : a ⟶ b} (α : m ⟶ n) :
    (looseBicatOfCo (D := D)).map₂ α = Cell.op α.unop := (rfl)

/-- The two comparisons compose to the identity on the tight-opposite loose bicategory. -/
@[simp]
theorem looseBicatToCo_comp_looseBicatOfCo :
    (looseBicatToCo (D := D)).comp looseBicatOfCo = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- The two comparisons compose to the identity on the 2-cell dual. -/
@[simp]
theorem looseBicatOfCo_comp_looseBicatToCo :
    (looseBicatOfCo (D := D)).comp looseBicatToCo = StrictPseudofunctor.id _ :=
  StrictPseudofunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- The local comparison is the canonical opposite hom-category functor. -/
@[simp]
theorem looseBicatToCo_mapFunctor (a b : LooseBicat Dᵒᵖ) :
    looseBicatToCo.mapFunctor a b = looseHomToOp a.obj b.obj := (rfl)

/-- The inverse local comparison is the inverse opposite hom-category functor. -/
@[simp]
theorem looseBicatOfCo_mapFunctor (a b : Bicategory.Co (LooseBicat D)) :
    looseBicatOfCo.mapFunctor a b = looseHomOfOp (op a.unco.obj) (op b.unco.obj) := (rfl)

end TauCeti.TightOp
