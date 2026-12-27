/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.CategoryTheory.Monoidal.ListTensor

/-!
# The strict monoidal category of tensor words

Given a family of objects `X : ι → C`, objects of `ListTensorCategory X` are words in `ι`.
A morphism is a morphism in `C` between the ordered tensor products of the two words.
Concatenation and the empty word give a strict monoidal structure. The evaluation functor
is fully faithful and strong monoidal, with constraints given by `listTensorAppendIso`.

## References

* C. Kassel, *Quantum Groups*, §XI.5, for word-based strictification. Here the letters
  index a family of objects and their tensor products are right-associated.
-/

public section

universe v u w

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w}

/-- The category of words in a family, with morphisms between their ordered tensor products. -/
abbrev ListTensorCategory (X : ι → C) := InducedCategory C (listTensor X)

namespace ListTensorCategory

variable (X : ι → C)

/-- Evaluate a word as its right-associated tensor product and a morphism as its underlying map. -/
abbrev eval : ListTensorCategory X ⥤ C := inducedFunctor (listTensor X)

instance wordMonoidalCategoryStruct : MonoidalCategoryStruct (ListTensorCategory X) where
  tensorObj := fun (l m : List ι) ↦ l ++ m
  whiskerLeft l {m n} f := InducedCategory.homMk
    ((listTensorAppendIso X l m).hom ≫ (listTensor X l ◁ f.hom) ≫
      (listTensorAppendIso X l n).inv)
  whiskerRight {l m} f n := InducedCategory.homMk
    ((listTensorAppendIso X l n).hom ≫ (f.hom ▷ listTensor X n) ≫
      (listTensorAppendIso X m n).inv)
  tensorHom {l m n p} f g := InducedCategory.homMk
    ((listTensorAppendIso X l n).hom ≫ (f.hom ⊗ₘ g.hom) ≫
      (listTensorAppendIso X m p).inv)
  tensorUnit := []
  associator l m n := eqToIso (by exact List.append_assoc l m n)
  leftUnitor l := eqToIso (by exact List.nil_append l)
  rightUnitor l := eqToIso (by exact List.append_nil l)

/-- The evaluation constraints identify a concatenation with the tensor of its two factors. -/
def inducingData : Monoidal.InducingFunctorData (eval X) :=
  { μIso := fun l m ↦ (listTensorAppendIso X l m).symm
    εIso := Iso.refl _
    whiskerLeft_eq := fun _ {_ _} _ ↦ rfl
    whiskerRight_eq := fun {_ _} _ _ ↦ rfl
    tensorHom_eq := fun {_ _ _ _} _ _ ↦ rfl
    associator_eq := fun l m n ↦ by
      -- The strict structural map is transport along the corresponding list equality.
      change (eval X).map (eqToHom (by exact List.append_assoc l m n)) = _
      rw [eqToHom_map]
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
        wordMonoidalCategoryStruct, inducedFunctor_obj]
      simp only [Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom, Category.assoc]
      rw [reassoc_of% listTensorAppendIso_hom_assoc X l m n]
      simp
    leftUnitor_eq := fun l ↦ by
      -- The strict structural map is transport along the corresponding list equality.
      change (eval X).map (eqToHom (by exact List.nil_append l)) = _
      rw [eqToHom_map]
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
        wordMonoidalCategoryStruct, inducedFunctor_obj]
      simp [tensorHom_def]
    rightUnitor_eq := fun l ↦ by
      -- The strict structural map is transport along the corresponding list equality.
      change (eval X).map (eqToHom (by exact List.append_nil l)) = _
      rw [eqToHom_map]
      dsimp only [MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit,
        wordMonoidalCategoryStruct, inducedFunctor_obj]
      simpa [tensorHom_def] using (listTensorAppendIso_nil_right_hom X l).symm }

/-- The monoidal structure is strict on words, with morphism tensor transported by the
concatenation isomorphism in the target. -/
instance : MonoidalCategory (ListTensorCategory X) :=
  Monoidal.induced (eval X) (inducingData X)

instance : (eval X).Monoidal :=
  Monoidal.fromInducedMonoidal (eval X) (inducingData X)

@[simp]
theorem tensorObj_eq_append (l m : ListTensorCategory X) : l ⊗ m = List.append l m := (rfl)

@[simp]
theorem tensorUnit_eq_nil : 𝟙_ (ListTensorCategory X) = List.nil := (rfl)

/-- The associator is transport along associativity of concatenation. -/
theorem associator_eq_eqToIso (l m n : ListTensorCategory X) :
    α_ l m n = eqToIso (by exact List.append_assoc l m n) := (rfl)

/-- The left unitor is transport along the left unit law for concatenation. -/
theorem leftUnitor_eq_eqToIso (l : ListTensorCategory X) :
    λ_ l = eqToIso (by exact List.nil_append l) := (rfl)

/-- The right unitor is transport along the right unit law for concatenation. -/
theorem rightUnitor_eq_eqToIso (l : ListTensorCategory X) :
    ρ_ l = eqToIso (by exact List.append_nil l) := (rfl)

@[simp]
theorem associator_hom_hom (l m n : ListTensorCategory X) :
    (α_ l m n).hom.hom = eqToHom (congrArg (listTensor X) (List.append_assoc l m n)) := by
  simp only [associator_eq_eqToIso, eqToIso.hom, InducedCategory.eqToHom_hom]

@[simp]
theorem associator_inv_hom (l m n : ListTensorCategory X) :
    (α_ l m n).inv.hom = eqToHom (congrArg (listTensor X) (List.append_assoc l m n).symm) := by
  simp only [associator_eq_eqToIso, eqToIso.inv, InducedCategory.eqToHom_hom]

@[simp]
theorem leftUnitor_hom_hom (l : ListTensorCategory X) :
    (λ_ l).hom.hom = eqToHom (congrArg (listTensor X) (List.nil_append l)) := by
  simp only [leftUnitor_eq_eqToIso, eqToIso.hom, InducedCategory.eqToHom_hom]

@[simp]
theorem leftUnitor_inv_hom (l : ListTensorCategory X) :
    (λ_ l).inv.hom = eqToHom (congrArg (listTensor X) (List.nil_append l).symm) := by
  simp only [leftUnitor_eq_eqToIso, eqToIso.inv, InducedCategory.eqToHom_hom]

@[simp]
theorem rightUnitor_hom_hom (l : ListTensorCategory X) :
    (ρ_ l).hom.hom = eqToHom (congrArg (listTensor X) (List.append_nil l)) := by
  simp only [rightUnitor_eq_eqToIso, eqToIso.hom, InducedCategory.eqToHom_hom]

@[simp]
theorem rightUnitor_inv_hom (l : ListTensorCategory X) :
    (ρ_ l).inv.hom = eqToHom (congrArg (listTensor X) (List.append_nil l).symm) := by
  simp only [rightUnitor_eq_eqToIso, eqToIso.inv, InducedCategory.eqToHom_hom]

@[simp]
theorem whiskerLeft_hom (l : ListTensorCategory X) {m n : ListTensorCategory X} (f : m ⟶ n) :
    (l ◁ f).hom = (listTensorAppendIso X l m).hom ≫ (listTensor X l ◁ f.hom) ≫
      (listTensorAppendIso X l n).inv := (rfl)

@[simp]
theorem whiskerRight_hom {l m : ListTensorCategory X} (f : l ⟶ m) (n : ListTensorCategory X) :
    (f ▷ n).hom = (listTensorAppendIso X l n).hom ≫ (f.hom ▷ listTensor X n) ≫
      (listTensorAppendIso X m n).inv := (rfl)

/-- The tensor on maps is conjugation by the splitting isomorphisms. -/
@[simp]
theorem tensorHom_hom {l m n p : ListTensorCategory X} (f : l ⟶ m) (g : n ⟶ p) :
    (f ⊗ₘ g).hom =
      (listTensorAppendIso X l n).hom ≫ (f.hom ⊗ₘ g.hom) ≫
        (listTensorAppendIso X m p).inv := (rfl)

@[simp]
theorem eval_ε : Functor.LaxMonoidal.ε (eval X) = 𝟙 (𝟙_ C) := by rfl

@[simp]
theorem eval_μ (l m : ListTensorCategory X) :
    Functor.LaxMonoidal.μ (eval X) l m = (listTensorAppendIso X l m).inv := by rfl

@[simp]
theorem eval_η : Functor.OplaxMonoidal.η (eval X) = 𝟙 (𝟙_ C) := by rfl

@[simp]
theorem eval_δ (l m : ListTensorCategory X) :
    Functor.OplaxMonoidal.δ (eval X) l m = (listTensorAppendIso X l m).hom := by rfl

end ListTensorCategory

end TauCeti
