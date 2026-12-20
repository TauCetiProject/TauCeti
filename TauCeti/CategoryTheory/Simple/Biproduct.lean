/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Epimorphisms onto finite biproducts of pairwise orthogonal simple objects

In an abelian category, a morphism into a finite biproduct `⨁ L` of simple objects with no nonzero
morphisms between distinct summands is an epimorphism as soon as each coordinate projection is
nonzero. This is proved by splitting off one summand at a time and applying the fact that any
nonzero map into a simple object is an epimorphism.

## Main results

* `TauCeti.epi_biprod_lift_of_epi_of_simple`: if `S` is simple, `g₂ : N ⟶ Y` is an epimorphism,
  `g₁ : N ⟶ S` is nonzero, and every morphism `Y ⟶ S` is zero, then `biprod.lift g₁ g₂` is an
  epimorphism.
* `TauCeti.epi_of_forall_comp_π_ne_zero`: a morphism `g : N ⟶ ⨁ L` into a finite biproduct of
  pairwise Hom-orthogonal simple objects whose compositions with all projections are nonzero is an
  epimorphism.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- In an abelian category, if `S` is simple, `g₂ : N ⟶ Y` is an epimorphism, `g₁ : N ⟶ S` is
nonzero, and `Y ⟶ S` is subsingleton, then `biprod.lift g₁ g₂ : N ⟶ S ⊞ Y` is an epimorphism. -/
theorem epi_biprod_lift_of_epi_of_simple {N S Y : C} [Simple S] (g₁ : N ⟶ S) (g₂ : N ⟶ Y)
    [Epi g₂] (hg₁ : g₁ ≠ 0) (hYS : Subsingleton (Y ⟶ S)) :
    Epi (biprod.lift g₁ g₂) := by
  have hk_ne : kernel.ι g₂ ≫ g₁ ≠ 0 := by
    intro hzero
    obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc'
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel g₂)) g₁ hzero
    have hu0 : u = 0 := hYS.elim u 0
    exact hg₁ (by rw [← hu, hu0, comp_zero])
  have : Epi (kernel.ι g₂ ≫ g₁) := epi_of_ne_zero_to_simple hk_ne
  refine Preadditive.epi_of_cancel_zero _ fun h hh ↦ ?_
  have hsum : g₁ ≫ (biprod.inl ≫ h) + g₂ ≫ (biprod.inr ≫ h) = 0 := by
    simpa [biprod.lift_eq, Preadditive.add_comp, Category.assoc] using hh
  have hinl : biprod.inl ≫ h = 0 := by
    have := congrArg (kernel.ι g₂ ≫ ·) hsum
    rw [comp_zero, Preadditive.comp_add, kernel.condition_assoc, zero_comp, add_zero] at this
    exact (cancel_epi (kernel.ι g₂ ≫ g₁)).mp (by simpa [Category.assoc] using this)
  have hinr : biprod.inr ≫ h = 0 := by
    rw [hinl, comp_zero, zero_add] at hsum
    exact (cancel_epi g₂).mp (by simpa using hsum)
  exact biprod.hom_ext' _ _ (by simpa using hinl) (by simpa using hinr)

/-- In an abelian category, a morphism into a finite biproduct of pairwise Hom-orthogonal simple
objects is an epimorphism whenever its composite with every coordinate projection is nonzero. -/
theorem epi_of_forall_comp_π_ne_zero [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (L : ι → C)
    [∀ i, Simple (L i)] (hL : HomOrthogonal L) {N : C} (g : N ⟶ ⨁ L)
    (hg : ∀ i, g ≫ biproduct.π L i ≠ 0) : Epi g := by
  refine @Finite.induction_empty_option (fun ι ↦
    ∀ [Finite ι] (L : ι → C) [∀ i, Simple (L i)],
      (HomOrthogonal L) →
      ∀ {N : C} (g : N ⟶ ⨁ L), (∀ i, g ≫ biproduct.π L i ≠ 0) → Epi g)
    ?_ ?_ ?_ ι inferInstance inferInstance L inferInstance hL N g hg
  · intro α β e ih _ L _ hL N g hg
    have : Finite α := Finite.of_equiv β e.symm
    let L' := L ∘ e
    have : ∀ j, Simple (L' j) := fun j ↦ inferInstanceAs (Simple (L (e j)))
    let i := biproduct.whiskerEquiv (f := L') (g := L) e fun _ ↦ Iso.refl _
    have : Epi (g ≫ i.inv) := ih L' (fun ⦃j k⦄ hjk ↦ hL (e.injective.ne hjk)) _
      fun j ↦ by
        dsimp only [i]
        rw [Category.assoc, biproduct.whiskerEquiv_inv_eq_lift, biproduct.lift_π, Iso.refl_hom,
          Category.comp_id]
        exact hg (e j)
    rw [← Category.comp_id g, ← i.inv_hom_id, ← Category.assoc]
    infer_instance
  · intro _ L _ _ N g _
    have hz : IsZero (⨁ L) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ isEmptyElim)
    exact Preadditive.epi_of_cancel_zero _ fun h _ ↦ hz.eq_of_src h 0
  · intro α _ ih _ L _ hL N g hg
    let L' := L ∘ some
    have : ∀ j, Simple (L' j) := fun j ↦ inferInstanceAs (Simple (L (some j)))
    let g₁ := g ≫ biproduct.π L none
    let g₂ := g ≫ (biproductOptionIso L).hom ≫ biprod.snd
    have : Epi g₂ := ih L' (fun ⦃j k⦄ hjk ↦ hL (mt Option.some.inj hjk)) _
      fun j ↦ by simpa [g₂, L', Function.comp_def] using hg (some j)
    have hsub : Subsingleton (⨁ L' ⟶ L none) :=
      ⟨fun u v ↦ biproduct.hom_ext' _ _ fun j ↦ (hL (i := some j) (j := none) (by simp)).elim _ _⟩
    have : Epi (g ≫ (biproductOptionIso L).hom) := by
      have he : g ≫ (biproductOptionIso L).hom = biprod.lift g₁ g₂ := by
        apply biprod.hom_ext <;> simp [g₁, g₂]
      rw [he]
      exact epi_biprod_lift_of_epi_of_simple g₁ g₂ (hg none) hsub
    rw [← Category.comp_id g, ← (biproductOptionIso L).hom_inv_id, ← Category.assoc]
    infer_instance

end TauCeti
