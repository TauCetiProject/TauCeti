/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import TauCeti.AlgebraicTopology.CosimplicialObject.CechCoproduct

/-!
# Pointwise splitting of the augmented representable Čech nerve

Maps into a fixed object form the simplicial set of tuples of maps from the original
object. Prepending a chosen map defines an extra degeneracy. The choice only has to be
made after evaluation, so weak initiality suffices.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject
open scoped Simplicial

universe u v

namespace CategoryTheory.CechCoproduct

variable {C : Type u} [Category.{v} C] {U T : C} (X : CechCoproduct U)

/-- The augmented simplicial diagram of representables. -/
@[expose] def representableNerve : SimplicialObject.Augmented (C ⥤ Type v) where
  left := X.cosimplicial.op ⋙ coyoneda
  right := (Functor.const C).obj PUnit.{v+1}
  hom :=
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }

/-- Evaluate at an object of the category. -/
abbrev evaluated (T : C) : SimplicialObject.Augmented (Type v) :=
  ((Augmented.whiskering _ _).obj ((evaluation C (Type v)).obj T)).obj X.representableNerve

/-- Prepend a chosen map to a tuple of maps. -/
@[expose] def prepend (f : U ⟶ T) {n : ℕ} (g : X.obj n ⟶ T) : X.obj (n + 1) ⟶ T :=
  X.desc (Fin.cons f (X.homEquiv n T g))

theorem ι_prepend_zero (f : U ⟶ T) {n : ℕ} (g : X.obj n ⟶ T) :
    X.ι 0 ≫ X.prepend f g = f := by
  rw [prepend, ι_desc, Fin.cons_zero]

theorem ι_prepend_succ (f : U ⟶ T) {n : ℕ} (g : X.obj n ⟶ T) (i : Fin (n + 1)) :
    X.ι i.succ ≫ X.prepend f g = X.ι i ≫ g := by
  rw [prepend, ι_desc, Fin.cons_succ]
  rfl

/-- A chosen vertex gives an extra degeneracy at the chosen object. -/
@[expose] def extraDegeneracy (f : U ⟶ T) : Augmented.ExtraDegeneracy (X.evaluated T) where
  s' := TypeCat.ofHom fun _ ↦ X.desc (n := 0) fun _ ↦ f
  s n := TypeCat.ofHom fun g ↦ X.prepend f (n := n) g
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro g
    change X.cosimplicial.map (SimplexCategory.δ 1) ≫ X.prepend f (n := 0) g =
      X.desc (n := 0) fun _ ↦ f
    apply X.hom_ext
    intro i
    rw [ι_map_assoc, ι_desc]
    fin_cases i
    exact X.ι_prepend_zero f g
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    intro g
    change X.cosimplicial.map (SimplexCategory.δ 0) ≫ X.prepend f (n := n) g = g
    apply X.hom_ext
    intro i
    rw [ι_map_assoc]
    change X.ι ((0 : Fin (n + 2)).succAbove i) ≫ _ = _
    erw [Fin.succAbove_zero, ι_prepend_succ]
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    intro g
    change X.cosimplicial.map (SimplexCategory.δ i.succ) ≫ X.prepend f (n := n + 1) g =
      X.prepend f (X.cosimplicial.map (SimplexCategory.δ i) ≫ g)
    apply X.hom_ext
    intro j
    rw [ι_map_assoc]
    change X.ι (i.succ.succAbove j) ≫ _ = _
    cases j using Fin.cases with
    | zero => erw [Fin.succ_succAbove_zero, ι_prepend_zero, ι_prepend_zero]
    | succ j => erw [Fin.succ_succAbove_succ, ι_prepend_succ, ι_prepend_succ, ι_map_assoc]; rfl
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    intro g
    change X.cosimplicial.map (SimplexCategory.σ i.succ) ≫ X.prepend f (n := n) g =
      X.prepend f (X.cosimplicial.map (SimplexCategory.σ i) ≫ g)
    apply X.hom_ext
    intro j
    rw [ι_map_assoc]
    change X.ι (i.succ.predAbove j) ≫ _ = _
    cases j using Fin.cases with
    | zero => erw [Fin.predAbove_right_zero, ι_prepend_zero, ι_prepend_zero]
    | succ j => erw [Fin.succ_predAbove_succ, ι_prepend_succ, ι_prepend_succ, ι_map_assoc]; rfl

end CategoryTheory.CechCoproduct
