/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple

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

private noncomputable def biproductSplitIso [HasFiniteBiproducts C] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : ι → C) (i₀ : ι) :
    (L i₀ ⊞ ⨁ fun j : {j : ι // j ≠ i₀} ↦ L j.val) ≅ ⨁ L where
  hom := biprod.desc (biproduct.ι L i₀) (biproduct.desc fun j ↦ biproduct.ι L j.val)
  inv := biprod.lift (biproduct.π L i₀) (biproduct.lift fun j ↦ biproduct.π L j.val)
  hom_inv_id := by
    refine biprod.hom_ext' _ _ ?_ (biproduct.hom_ext' _ _ fun j ↦ ?_)
    · refine biprod.hom_ext _ _ (by simp) (biproduct.hom_ext _ _ fun k ↦ ?_)
      simp [biproduct.ι_π_ne _ k.property.symm]
    · refine biprod.hom_ext _ _ (by simp [biproduct.ι_π_ne _ j.property])
        (biproduct.hom_ext _ _ fun k ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [biproduct.ι_π_ne _ (Subtype.coe_ne_coe.mpr hjk), biproduct.ι_π_ne _ hjk]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp,
      Category.comp_id]
    by_cases hi : i = i₀
    · subst i₀
      have hl : biproduct.ι L i ≫
          biproduct.lift (fun k : {x : ι // x ≠ i} ↦ biproduct.π L k.val) = 0 :=
        biproduct.hom_ext _ _ fun k ↦ by simp [biproduct.ι_π_ne _ k.property.symm]
      rw [← Category.assoc (biproduct.ι L i) (biproduct.lift _), hl, zero_comp, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [biproduct.ι_π_ne _ hij]
    · have h1 : biproduct.ι L i ≫ biproduct.π L i₀ = 0 := biproduct.ι_π_ne _ hi
      have h2 : biproduct.ι L i ≫
          biproduct.lift (fun k : {x : ι // x ≠ i₀} ↦ biproduct.π L k.val) =
          biproduct.ι (fun k : {x : ι // x ≠ i₀} ↦ L k.val) ⟨i, hi⟩ := by
        refine biproduct.hom_ext _ _ fun k ↦ ?_
        by_cases hik : (⟨i, hi⟩ : {x : ι // x ≠ i₀}) = k
        · subst hik; simp
        · simp [biproduct.ι_π_ne _ (Subtype.coe_ne_coe.mpr hik), biproduct.ι_π_ne _ hik]
      rw [← Category.assoc (biproduct.ι L i) (biproduct.π L i₀), h1, zero_comp, zero_add,
        ← Category.assoc (biproduct.ι L i) (biproduct.lift _), h2, biproduct.ι_desc_assoc]

private theorem epi_of_forall_comp_π_ne_zero_aux [HasFiniteBiproducts C] :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (L : ι → C) (_ : Fintype.card ι = n)
      [∀ i, Simple (L i)] (_ : ∀ i j, i ≠ j → Subsingleton (L i ⟶ L j))
      {N : C} (g : N ⟶ ⨁ L) (_ : ∀ i, g ≫ biproduct.π L i ≠ 0), Epi g := by
  classical
  intro n
  induction n with
  | zero =>
    intro ι _ L hcard _ _ N g _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hz : IsZero (⨁ L) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ isEmptyElim)
    exact Preadditive.epi_of_cancel_zero _ fun h _ ↦ hz.eq_of_src h 0
  | succ n ih =>
    intro ι _ L hcard _ hL N g hg
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let L' : {j : ι // j ≠ i₀} → C := fun j ↦ L j.val
    let g₁ : N ⟶ L i₀ := g ≫ biproduct.π L i₀
    let g₂ : N ⟶ ⨁ L' := biproduct.lift fun j ↦ g ≫ biproduct.π L j.val
    have hcard' : Fintype.card {j : ι // j ≠ i₀} = n := by
      simp [Fintype.card_subtype_compl, hcard]
    have : Epi g₂ := ih L' hcard' (fun i j hij ↦ hL i.val j.val (Subtype.coe_ne_coe.mpr hij))
      g₂ (fun j ↦ by simpa [g₂] using hg j.val)
    have hsub : Subsingleton (⨁ L' ⟶ L i₀) :=
      ⟨fun u v ↦ biproduct.hom_ext' _ _ fun j ↦ (hL j.val i₀ j.property).elim _ _⟩
    have : Epi (biprod.lift g₁ g₂) := epi_biprod_lift_of_epi_of_simple g₁ g₂ (hg i₀) hsub
    have hg_eq : biprod.lift g₁ g₂ ≫ (biproductSplitIso L i₀).hom = g := by
      have hinv : (biproductSplitIso L i₀).inv =
          biprod.lift (biproduct.π L i₀)
            (biproduct.lift fun j : {j : ι // j ≠ i₀} ↦ biproduct.π L j.val) := (rfl)
      have : biprod.lift g₁ g₂ = g ≫ (biproductSplitIso L i₀).inv := by
        refine biprod.hom_ext _ _ ?_ (biproduct.hom_ext _ _ fun j ↦ ?_)
        · rw [hinv, Category.assoc, biprod.lift_fst, biprod.lift_fst]
        · rw [hinv, Category.assoc, Category.assoc, biprod.lift_snd_assoc, biproduct.lift_π,
            Category.assoc, biprod.lift_snd_assoc, biproduct.lift_π]
      rw [this, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hg_eq]
    infer_instance

/-- In an abelian category, a morphism into a finite biproduct of pairwise Hom-orthogonal simple
objects is an epimorphism whenever its composite with every coordinate projection is nonzero. -/
theorem epi_of_forall_comp_π_ne_zero [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (L : ι → C)
    [∀ i, Simple (L i)] (hL : ∀ i j, i ≠ j → Subsingleton (L i ⟶ L j)) {N : C} (g : N ⟶ ⨁ L)
    (hg : ∀ i, g ≫ biproduct.π L i ≠ 0) : Epi g :=
  haveI := Fintype.ofFinite ι
  epi_of_forall_comp_π_ne_zero_aux (Fintype.card ι) L rfl hL g hg

end TauCeti
