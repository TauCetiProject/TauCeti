/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Truncation of transition isomorphisms

For a t-exact triangulated functor `F` and an isomorphism `F.obj X ≅ Y`, the isomorphisms
`Functor.truncLETransitionIso` and `Functor.truncGETransitionIso` identify the corresponding
good truncations. They respect the inclusion and projection respectively. The lemmas
`Functor.truncLETransitionIso_comp` and `Functor.truncGETransitionIso_comp` identify the
direct transition with the successive transitions under a specified comparison of functors.
The identity and naturality laws give coherence for identity maps and commuting squares.

## References

* Beilinson, Bernstein, Deligne and Gabber, *Faisceaux pervers*, 1.3.17.
* Bhatt and Scholze, *The pro-étale topology for schemes*, Proposition 3.3.6,
  for the use of Cartesian systems on hypercovers.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (t₁ : TStructure C) (t₂ : TStructure D)
  [F.TExact t₁ t₂] (n : ℤ) {X : C} {Y : D}

/-- A transition isomorphism for a t-exact triangulated functor induces a transition on
`τ^{≤ n}`. -/
noncomputable def truncLETransitionIso (e : F.obj X ≅ Y) :
    F.obj ((t₁.truncLE n).obj X) ≅ (t₂.truncLE n).obj Y :=
  (F.truncLECompIso t₁ t₂ n).app X ≪≫ (t₂.truncLE n).mapIso e

@[simp]
lemma truncLETransitionIso_hom (e : F.obj X ≅ Y) :
    (F.truncLETransitionIso t₁ t₂ n e).hom =
      (F.truncLECompIso t₁ t₂ n).hom.app X ≫ (t₂.truncLE n).map e.hom := by
  simp [truncLETransitionIso]

@[simp]
lemma truncLETransitionIso_inv (e : F.obj X ≅ Y) :
    (F.truncLETransitionIso t₁ t₂ n e).inv =
      (t₂.truncLE n).map e.inv ≫ (F.truncLECompIso t₁ t₂ n).inv.app X := by
  simp [truncLETransitionIso]

/-- A transition isomorphism for a t-exact triangulated functor induces a transition on
`τ^{≥ n}`. -/
noncomputable def truncGETransitionIso (e : F.obj X ≅ Y) :
    F.obj ((t₁.truncGE n).obj X) ≅ (t₂.truncGE n).obj Y :=
  (F.truncGECompIso t₁ t₂ n).app X ≪≫ (t₂.truncGE n).mapIso e

@[simp]
lemma truncGETransitionIso_hom (e : F.obj X ≅ Y) :
    (F.truncGETransitionIso t₁ t₂ n e).hom =
      (F.truncGECompIso t₁ t₂ n).hom.app X ≫ (t₂.truncGE n).map e.hom := by
  simp [truncGETransitionIso]

@[simp]
lemma truncGETransitionIso_inv (e : F.obj X ≅ Y) :
    (F.truncGETransitionIso t₁ t₂ n e).inv =
      (t₂.truncGE n).map e.inv ≫ (F.truncGECompIso t₁ t₂ n).inv.app X := by
  simp [truncGETransitionIso]

@[reassoc]
lemma truncLETransitionIso_hom_truncLEι_app (e : F.obj X ≅ Y) :
    (F.truncLETransitionIso t₁ t₂ n e).hom ≫ (t₂.truncLEι n).app Y =
      F.map ((t₁.truncLEι n).app X) ≫ e.hom := by
  rw [truncLETransitionIso_hom, Category.assoc, (t₂.truncLEι n).naturality]
  simp

@[reassoc]
lemma map_truncGEπ_app_truncGETransitionIso_hom (e : F.obj X ≅ Y) :
    F.map ((t₁.truncGEπ n).app X) ≫ (F.truncGETransitionIso t₁ t₂ n e).hom =
      e.hom ≫ (t₂.truncGEπ n).app Y := by
  rw [truncGETransitionIso_hom, ← Category.assoc, map_truncGEπ_app_truncGECompIso_hom_app]
  exact ((t₂.truncGEπ n).naturality e.hom).symm

/-- A natural isomorphism to the identity induces its component at the lower truncation. -/
lemma truncLETransitionIso_of_iso_id (t : TStructure C) (J : C ⥤ C)
    [J.CommShift ℤ] [J.IsTriangulated] [J.TExact t t] (α : J ≅ 𝟭 C) (X : C) :
    J.truncLETransitionIso t t n (α.app X) = α.app ((t.truncLE n).obj X) := by
  apply Iso.ext
  have : t.IsLE (J.obj ((t.truncLE n).obj X)) n := J.isLE_obj t t _ n
  apply t.to_truncLE_obj_ext
  rw [truncLETransitionIso_hom_truncLEι_app]
  exact α.hom.naturality ((t.truncLEι n).app X)

/-- The identity transition stays the identity on the lower truncation. -/
@[simp]
lemma truncLETransitionIso_id (t : TStructure C) (X : C) :
    (𝟭 C).truncLETransitionIso t t n (Iso.refl X) = Iso.refl _ := by
  have h (Y : C) : (Iso.refl (𝟭 C)).app Y = Iso.refl Y := Iso.ext (NatTrans.id_app _ _)
  rw [← h X]
  refine (truncLETransitionIso_of_iso_id n t (𝟭 C) (Iso.refl _) X).trans ?_
  exact Iso.ext (NatTrans.id_app (𝟭 C) ((t.truncLE n).obj X))

/-- A commuting square of transitions induces a commuting square on lower truncations. -/
@[reassoc]
lemma truncLETransitionIso_naturality {X' : C} {Y' : D} (e : F.obj X ≅ Y) (e' : F.obj X' ≅ Y')
    (φ : X ⟶ X') (ψ : Y ⟶ Y') (h : F.map φ ≫ e'.hom = e.hom ≫ ψ) :
    F.map ((t₁.truncLE n).map φ) ≫ (F.truncLETransitionIso t₁ t₂ n e').hom =
      (F.truncLETransitionIso t₁ t₂ n e).hom ≫ (t₂.truncLE n).map ψ := by
  have nat := (F.truncLECompIso t₁ t₂ n).hom.naturality φ
  dsimp only [comp_map] at nat
  rw [truncLETransitionIso_hom, truncLETransitionIso_hom, reassoc_of% nat]
  simp only [Category.assoc, ← map_comp, h]

/-- A natural isomorphism to the identity induces its component at the upper truncation. -/
lemma truncGETransitionIso_of_iso_id (t : TStructure C) (J : C ⥤ C)
    [J.CommShift ℤ] [J.IsTriangulated] [J.TExact t t] (α : J ≅ 𝟭 C) (X : C) :
    J.truncGETransitionIso t t n (α.app X) = α.app ((t.truncGE n).obj X) := by
  apply Iso.ext
  rw [← cancel_epi ((J.truncGECompIso t t n).inv.app X)]
  apply t.from_truncGE_obj_ext (X := J.obj X) (n := n)
  calc
    _ = J.map ((t.truncGEπ n).app X) ≫ (J.truncGETransitionIso t t n (α.app X)).hom :=
      truncGEπ_app_truncGECompIso_inv_app_assoc J t t n X _
    _ = (α.app X).hom ≫ (t.truncGEπ n).app X :=
      map_truncGEπ_app_truncGETransitionIso_hom J t t n (α.app X)
    _ = J.map ((t.truncGEπ n).app X) ≫ (α.app ((t.truncGE n).obj X)).hom := by
      have h := (α.hom.naturality ((t.truncGEπ n).app X)).symm
      rw [Functor.id_map] at h
      exact h
    _ = _ := (truncGEπ_app_truncGECompIso_inv_app_assoc J t t n X _).symm

/-- The identity transition stays the identity on the upper truncation. -/
@[simp]
lemma truncGETransitionIso_id (t : TStructure C) (X : C) :
    (𝟭 C).truncGETransitionIso t t n (Iso.refl X) = Iso.refl _ := by
  have h (Y : C) : (Iso.refl (𝟭 C)).app Y = Iso.refl Y := Iso.ext (NatTrans.id_app _ _)
  rw [← h X]
  refine (truncGETransitionIso_of_iso_id n t (𝟭 C) (Iso.refl _) X).trans ?_
  exact Iso.ext (NatTrans.id_app (𝟭 C) ((t.truncGE n).obj X))

/-- A commuting square of transitions induces a commuting square on upper truncations. -/
@[reassoc]
lemma truncGETransitionIso_naturality {X' : C} {Y' : D} (e : F.obj X ≅ Y) (e' : F.obj X' ≅ Y')
    (φ : X ⟶ X') (ψ : Y ⟶ Y') (h : F.map φ ≫ e'.hom = e.hom ≫ ψ) :
    F.map ((t₁.truncGE n).map φ) ≫ (F.truncGETransitionIso t₁ t₂ n e').hom =
      (F.truncGETransitionIso t₁ t₂ n e).hom ≫ (t₂.truncGE n).map ψ := by
  have nat := (F.truncGECompIso t₁ t₂ n).hom.naturality φ
  dsimp only [comp_map] at nat
  rw [truncGETransitionIso_hom, truncGETransitionIso_hom, reassoc_of% nat]
  simp only [Category.assoc, ← map_comp, h]

variable {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]
  (G : D ⥤ E) [G.CommShift ℤ] [G.IsTriangulated] (t₃ : TStructure E)
  [G.TExact t₂ t₃] {Z : E}
  (H : C ⥤ E) [H.CommShift ℤ] [H.IsTriangulated] [H.TExact t₁ t₃]

/-- The direct transition on `τ^{≤ n}` agrees with the successive transitions under
the specified comparison of functors. -/
lemma truncLETransitionIso_comp (α : H ≅ F ⋙ G) (e : F.obj X ≅ Y) (f : G.obj Y ≅ Z) :
    H.truncLETransitionIso t₁ t₃ n (α.app X ≪≫ G.mapIso e ≪≫ f) =
      α.app ((t₁.truncLE n).obj X) ≪≫ G.mapIso (F.truncLETransitionIso t₁ t₂ n e) ≪≫
        G.truncLETransitionIso t₂ t₃ n f := by
  apply Iso.ext
  have : t₃.IsLE (H.obj ((t₁.truncLE n).obj X)) n := H.isLE_obj t₁ t₃ _ n
  apply t₃.to_truncLE_obj_ext
  rw [truncLETransitionIso_hom_truncLEι_app]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    truncLETransitionIso_hom_truncLEι_app]
  have nat : H.map ((t₁.truncLEι n).app X) ≫ (α.app X).hom =
      (α.app ((t₁.truncLE n).obj X)).hom ≫ G.map (F.map ((t₁.truncLEι n).app X)) :=
    α.hom.naturality ((t₁.truncLEι n).app X)
  rw [reassoc_of% nat]
  simp only [← G.map_comp_assoc, truncLETransitionIso_hom_truncLEι_app]

/-- The direct transition on `τ^{≥ n}` agrees with the successive transitions under
the specified comparison of functors. -/
lemma truncGETransitionIso_comp (α : H ≅ F ⋙ G) (e : F.obj X ≅ Y) (f : G.obj Y ≅ Z) :
    H.truncGETransitionIso t₁ t₃ n (α.app X ≪≫ G.mapIso e ≪≫ f) =
      α.app ((t₁.truncGE n).obj X) ≪≫ G.mapIso (F.truncGETransitionIso t₁ t₂ n e) ≪≫
        G.truncGETransitionIso t₂ t₃ n f := by
  apply Iso.ext
  rw [← cancel_epi ((H.truncGECompIso t₁ t₃ n).inv.app X)]
  apply t₃.from_truncGE_obj_ext (X := H.obj X) (n := n)
  simp only [Category.assoc, truncGEπ_app_truncGECompIso_inv_app_assoc,
    map_truncGEπ_app_truncGETransitionIso_hom, Iso.trans_hom, Functor.mapIso_hom]
  have nat : H.map ((t₁.truncGEπ n).app X) ≫ (α.app ((t₁.truncGE n).obj X)).hom =
      (α.app X).hom ≫ G.map (F.map ((t₁.truncGEπ n).app X)) :=
    α.hom.naturality ((t₁.truncGEπ n).app X)
  rw [reassoc_of% nat, ← G.map_comp_assoc,
    map_truncGEπ_app_truncGETransitionIso_hom]
  simp only [G.map_comp, Category.assoc, map_truncGEπ_app_truncGETransitionIso_hom]

end CategoryTheory.Functor
