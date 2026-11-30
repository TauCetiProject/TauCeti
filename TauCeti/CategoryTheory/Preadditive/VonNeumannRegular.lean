/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.VonNeumannRegular
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Von Neumann regular preadditive categories

A category is von Neumann regular if every morphism has an inner inverse.
In a regular preadditive category a finite family of arrows with common
source admits a common projection at that source, built from the arrows and
fixing each of them. The Jacobson radical of a regular category is zero.

See D. Simson, *On pure global dimension of locally finitely presented
Grothendieck categories*, §1, p. 93, for the inner-inverse condition.
-/

public section

open CategoryTheory Limits Opposite BigOperators

universe v u

namespace TauCeti

namespace IsVonNeumannRegularCategory

variable {C : Type u} [Category.{v} C]
variable [Preadditive C] [IsVonNeumannRegularCategory C]

/-- A finite row `β` in a von Neumann regular category admits an endomorphism of its
common source, of the form `∑ j, β j ≫ γ j`, that acts as the identity on the row. -/
theorem exists_sum_comp_comp_eq_self {X : C} {n : ℕ} {Y : Fin n → C}
    (β : ∀ j, X ⟶ Y j) : ∃ γ : ∀ j, Y j ⟶ X, ∀ k, (∑ j, β j ≫ γ j) ≫ β k = β k := by
  induction n with
  | zero => exact ⟨fun j ↦ j.elim0, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := ih (fun j ↦ β j.succ)
    let e : X ⟶ X := ∑ j, β j.succ ≫ γ j
    have he (j : Fin n) : e ≫ β j.succ = β j.succ := hγ j
    -- Correct the projection for the tail by splitting off the residual head.
    let f := (𝟙 X - e) ≫ β 0
    obtain ⟨g, hg⟩ := exists_comp_comp_eq_self f
    let a := g ≫ (𝟙 X - e)
    let γ' : ∀ j, Y j ⟶ X := Fin.cases a fun j ↦ γ j - γ j ≫ β 0 ≫ a
    have hsum : (∑ j, β j ≫ γ' j) = e + f ≫ a := by
      simp only [γ', Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Preadditive.comp_sub,
        Finset.sum_sub_distrib, ← Category.assoc _ (γ _) _, ← Preadditive.sum_comp, f, e,
        Preadditive.sub_comp, Category.id_comp]
      simp only [Category.assoc]
      abel
    refine ⟨γ', Fin.cases ?_ fun j ↦ ?_⟩
    · have hfa : a ≫ β 0 = g ≫ f := Category.assoc _ _ _
      rw [hsum, Preadditive.add_comp, Category.assoc f a, hfa, hg]
      simp [f, Preadditive.sub_comp]
    · have hj : (𝟙 X - e) ≫ β j.succ = 0 := by simp [Preadditive.sub_comp, he]
      rw [hsum, Preadditive.add_comp, he]
      simp only [a, Category.assoc, hj, comp_zero, add_zero]

/-- Every radical morphism in a von Neumann regular preadditive category is zero. -/
@[simp] theorem jacobsonRadical_eq_bot (X Y : C) : jacobsonRadical X Y = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ AddSubgroup.mem_bot.mpr ?_
  obtain ⟨g, hg⟩ := exists_comp_comp_eq_self f
  have := (mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hf) g
  apply (cancel_epi (𝟙 X - f ≫ g)).mp
  rw [comp_zero, Preadditive.sub_comp, Category.id_comp, Category.assoc f g f, hg, sub_self]

/-- The Jacobson radical ideal vanishes in a von Neumann regular preadditive category. -/
@[simp] theorem jacobsonRadicalIdeal_eq_bot : jacobsonRadicalIdeal C = ⊥ := by
  ext X Y f
  simp

end IsVonNeumannRegularCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A preadditive category with zero radical and semisimple endomorphism rings is
von Neumann regular, even in the absence of biproducts. -/
theorem isVonNeumannRegularCategory_of_jacobsonRadicalIdeal_eq_bot
    (hJ : jacobsonRadicalIdeal C = ⊥) (hEnd : ∀ X : C, IsSemisimpleRing (End X)) :
    IsVonNeumannRegularCategory C where
  exists_comp_comp_eq_self {X Y} f := by
    let composite : (Y ⟶ X) →+ End X :=
      End.addEquiv.symm.toAddMonoidHom.comp (Preadditive.leftComp X f)
    -- `leftComp` composes with `f`, and `End.addEquiv.symm` bundles the resulting morphism.
    have composite_asHom (g : Y ⟶ X) : (composite g).asHom = f ≫ g := rfl
    let I : Ideal (End X) :=
      { composite.range.toAddSubmonoid with
        smul_mem' := by
          rintro a b ⟨g, rfl⟩
          refine ⟨g ≫ a.asHom, End.ext ?_⟩
          simp only [smul_eq_mul, End.mul_asHom, composite_asHom, Category.assoc] }
    have := hEnd X
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    have hfix (g : Y ⟶ X) : e.asHom ≫ f ≫ g = f ≫ g := by
      have hfg : composite g ∈ I := ⟨g, rfl⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hI ▸ hfg)
      have hae : e.asHom ≫ a.asHom = f ≫ g := by
        simpa only [End.mul_asHom, composite_asHom] using congrArg End.asHom ha
      have hee : e.asHom ≫ e.asHom = e.asHom := by
        simpa only [End.mul_asHom] using congrArg End.asHom he.eq
      rw [← hae, ← Category.assoc, hee]
    -- Removing the part fixed by the idempotent leaves a morphism annihilated by all returns.
    have hrad : f - e.asHom ≫ f ∈ (jacobsonRadicalIdeal C).hom X Y := by
      rw [jacobsonRadicalIdeal_hom]
      exact mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mpr fun g ↦ by
        have hzero : (f - e.asHom ≫ f) ≫ g = 0 := by
          rw [Preadditive.sub_comp, Category.assoc, hfix g, sub_self]
        simpa only [hzero, sub_zero] using (inferInstance : IsIso (𝟙 X))
    have hf : f = e.asHom ≫ f := by
      rw [hJ] at hrad
      exact sub_eq_zero.mp (MorphismIdeal.mem_bot.mp hrad)
    have hemem : e ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self e
    obtain ⟨g, hg⟩ := hemem
    have hfg : f ≫ g = e.asHom := by
      simpa only [composite_asHom] using congrArg End.asHom hg
    exact ⟨g, by rw [← Category.assoc, hfg, ← hf]⟩

end TauCeti
