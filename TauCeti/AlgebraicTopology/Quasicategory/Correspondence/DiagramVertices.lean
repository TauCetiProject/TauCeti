/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramAnima

/-!
# Vertices and evaluation of a diagram anima

A point of a relative diagram anima is precisely a diagram with the
prescribed restriction and object condition. Restricting a family at
a point of the parameter evaluates the corresponding diagram.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite

namespace SSet.diagramAnima

variable {A X C K : SSet.{u}} (i : A ⟶ X) (a : A ⟶ C) (P : (X ⟶ C) → Prop)

lemma mem_restrictionFiber_iff (x : (((ihom X).obj C).core : SSet) _⦋0⦌) :
    x ∈ (restrictionFiber i a).obj (op ⦋0⦌) ↔ i ≫ ihomObj₀Equiv X C x.val = a := by
  rw [restrictionFiber, mem_fiber_iff, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply,
    Subtype.ext_iff]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (core.map_ι ((pre i).app C))
    (op ⦋0⦌)) x
  change ((core.map ((pre i).app C)).app _ x).val = ((pre i).app C).app _ x.val at h
  rw [h]
  change ((pre i).app C).app _ x.val = (ihomObj₀Equiv A C).symm a ↔ _
  obtain ⟨g, hg⟩ := (ihomObj₀Equiv X C).symm.surjective x.val
  rw [← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq]

/-- The vertices are the diagrams satisfying the prescribed restriction and condition. -/
noncomputable def obj₀Equiv :
    (diagramAnima i a P) _⦋0⦌ ≃ {g : X ⟶ C // i ≫ g = a ∧ P g} where
  toFun x := ⟨_, (mem_restrictionFiber_iff i a _).1 x.val.property,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property⟩
  invFun g := by
    let v : (((ihom X).obj C).core : SSet) _⦋0⦌ :=
      ⟨(ihomObj₀Equiv X C).symm g.val, mem_core_obj_zero _⟩
    let w : (restrictionFiber i a : SSet) _⦋0⦌ :=
      ⟨v, (mem_restrictionFiber_iff i a _).2 (by
        simpa only [v, Equiv.apply_symm_apply] using g.property.1)⟩
    exact ⟨w, (mem_fullEnhancedSubcategory_obj_zero_iff _ w).2 (by
      simpa only [w, v, Equiv.apply_symm_apply] using g.property.2)⟩
  left_inv x := Subtype.ext (Subtype.ext (Subtype.ext (Equiv.symm_apply_apply _ _)))
  right_inv g := Subtype.ext (Equiv.apply_symm_apply _ _)

lemma obj₀Equiv_val (x : (diagramAnima i a P) _⦋0⦌) :
    (obj₀Equiv i a P x).val = ihomObj₀Equiv X C ((ι i a P).app _ x) := rfl

variable [Quasicategory C]

lemma obj₀Equiv_app (f : K ⟶ diagramAnima i a P) (k : K _⦋0⦌) :
    (obj₀Equiv i a P (f.app _ k)).val =
      lift (𝟙 X) (const k) ≫ (homEquiv i a P f).val := by
  rw [obj₀Equiv_val, homEquiv_apply]
  exact ihomObj₀Equiv_app (f ≫ ι i a P) k

lemma homEquiv_const (z : (diagramAnima i a P) _⦋0⦌) :
    (homEquiv i a P (const z : K ⟶ _)).val = fst X K ≫ (obj₀Equiv i a P z).val := by
  rw [homEquiv_apply, const_comp, obj₀Equiv_val, ← eq_curry_iff,
    ← const_ihomObj₀Equiv_symm, Equiv.symm_apply_apply]

end SSet.diagramAnima
