/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Natural transformations of a localized category and shifts

Let `L : C ⥤ D` be a localization functor which commutes with shifts. A natural transformation
between functors out of `D` is determined by its values on the objects `L.obj K`. This file uses
this to lift a compatibility with shifts from `C` to `D`.

## Main declarations

* `CategoryTheory.Functor.app_comp_shift_map_app_of_isLocalization`: a transformation
  `G (X⟦a⟧) ⟶ (G X)⟦a⟧` is compatible with a transformation `G ⟶ 𝟭` if it is so on `C`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- Let `L : C ⥤ D` be a localization functor which commutes with shifts, and `G : D ⥤ D`. A
transformation `σ : G (X⟦a⟧) ⟶ (G X)⟦a⟧` is compatible with a transformation `u : G ⟶ 𝟭` as soon as
the corresponding statement holds on `C`, where `u` is given by a comparison `c` of `G` with an
operation `g` on the objects of `C` followed by maps `ρ K : g K ⟶ K`, and `σ` by maps
`s K : g (K⟦a⟧) ⟶ (g K)⟦a⟧`. For example, `L` can be the localization functor from cochain complexes
to the derived category, `G` the derived tensor product with the unit and `u` its unitor. -/
lemma app_comp_shift_map_app_of_isLocalization (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [L.CommShift A] {a : A} {G : D ⥤ D}
    (u : G ⟶ 𝟭 D) (σ : shiftFunctor D a ⋙ G ⟶ G ⋙ shiftFunctor D a)
    (g : C → C) (c : ∀ K, G.obj (L.obj K) ⟶ L.obj (g K))
    (ρ : ∀ K, g K ⟶ K) (s : ∀ K, g (K⟦a⟧) ⟶ (g K)⟦a⟧)
    (hu : ∀ K, u.app (L.obj K) = c K ≫ L.map (ρ K))
    (hσ : ∀ K, σ.app (L.obj K) ≫ (c K)⟦a⟧' = G.map ((L.commShiftIso a).inv.app K) ≫
      c (K⟦a⟧) ≫ L.map (s K) ≫ (L.commShiftIso a).hom.app (g K))
    (hs : ∀ K, s K ≫ (ρ K)⟦a⟧' = ρ (K⟦a⟧)) (X : D) :
    σ.app X ≫ (u.app X)⟦a⟧' = u.app (X⟦a⟧) := by
  suffices h : σ ≫ whiskerRight u (shiftFunctor D a) ≫ (leftUnitor _).hom =
      whiskerLeft _ u ≫ (rightUnitor _).hom by
    simpa using congr_app h X
  refine Localization.natTrans_ext L W fun K ↦ ?_
  have h₁ := u.naturality ((L.commShiftIso a).inv.app K)
  have h₂ := (L.commShiftIso a).hom.naturality (ρ K)
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, leftUnitor_hom_app,
    rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id]
  dsimp at h₁ h₂
  rw [← cancel_mono ((L.commShiftIso a).inv.app K), ← h₁, hu, hu, ← hs, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hσ, ← reassoc_of% h₂, Iso.hom_inv_id_app]
  simp

end CategoryTheory.Functor
