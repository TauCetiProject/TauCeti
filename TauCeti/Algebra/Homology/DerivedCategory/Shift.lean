/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Natural transformations of the derived category and shifts

A natural transformation between functors out of the derived category `D(C)` is determined by its
values on complexes, that is, after composition with the localization functor `DerivedCategory.Q`.
This file uses this to lift a compatibility with shifts from complexes to `D(C)`.

## Main declarations

* `DerivedCategory.app_comp_shift_map_app_of_Q`: a transformation `G (X⟦n⟧) ⟶ (G X)⟦n⟧` is
  compatible with a transformation `G ⟶ 𝟭` if it is so on complexes.
-/

public section

open CategoryTheory CategoryTheory.Functor HomologicalComplex

universe w

namespace DerivedCategory

/-- A transformation `σ : G (X⟦n⟧) ⟶ (G X)⟦n⟧` is compatible with a transformation `u : G ⟶ 𝟭` as
soon as the corresponding statement holds on complexes, where `u` is given by a comparison `c` of
`G` with an operation `g` on complexes followed by maps `ρ K : g K ⟶ K`, and `σ` by maps
`s K : g (K⟦n⟧) ⟶ (g K)⟦n⟧`. For example, `G` can be the derived tensor product with the unit and
`u` its unitor. -/
lemma app_comp_shift_map_app_of_Q {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {n : ℤ} {G : DerivedCategory C ⥤ DerivedCategory C}
    (u : G ⟶ 𝟭 _) (σ : shiftFunctor (DerivedCategory C) n ⋙ G ⟶ G ⋙ shiftFunctor _ n)
    (g : CochainComplex C ℤ → CochainComplex C ℤ) (c : ∀ K, G.obj (Q.obj K) ⟶ Q.obj (g K))
    (ρ : ∀ K, g K ⟶ K) (s : ∀ K, g (K⟦n⟧) ⟶ (g K)⟦n⟧)
    (hu : ∀ K, u.app (Q.obj K) = c K ≫ Q.map (ρ K))
    (hσ : ∀ K, σ.app (Q.obj K) ≫ (c K)⟦n⟧' = G.map ((Q.commShiftIso n).inv.app K) ≫
      c (K⟦n⟧) ≫ Q.map (s K) ≫ (Q.commShiftIso n).hom.app (g K))
    (hs : ∀ K, s K ≫ (ρ K)⟦n⟧' = ρ (K⟦n⟧)) (X : DerivedCategory C) :
    σ.app X ≫ (u.app X)⟦n⟧' = u.app (X⟦n⟧) := by
  suffices h : σ ≫ whiskerRight u (shiftFunctor _ n) ≫ (leftUnitor _).hom =
      whiskerLeft _ u ≫ (rightUnitor _).hom by
    simpa using congr_app h X
  refine Localization.natTrans_ext Q (quasiIso C (.up ℤ)) fun K ↦ ?_
  have h₁ := u.naturality ((Q.commShiftIso n).inv.app K)
  have h₂ := (Q.commShiftIso n).hom.naturality (ρ K)
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, leftUnitor_hom_app,
    rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id]
  dsimp at h₁ h₂
  rw [← cancel_mono ((Q.commShiftIso n).inv.app K), ← h₁, hu, hu, ← hs, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hσ, ← reassoc_of% h₂, Iso.hom_inv_id_app]
  simp

end DerivedCategory
