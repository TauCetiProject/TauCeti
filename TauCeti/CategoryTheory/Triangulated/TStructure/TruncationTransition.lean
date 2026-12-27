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
transition for a composite of two such functors with the composite of the truncated transitions.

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

variable {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]
  (G : D ⥤ E) [G.CommShift ℤ] [G.IsTriangulated] (t₃ : TStructure E)
  [G.TExact t₂ t₃] {Z : E}

/-- For two t-exact triangulated functors the direct transition on `τ^{≤ n}` agrees with
the two successive transitions. -/
lemma truncLETransitionIso_comp (e : F.obj X ≅ Y) (f : G.obj Y ≅ Z) :
    let : (F ⋙ G).TExact t₁ t₃ := TExact.comp (inferInstance : F.TExact t₁ t₂) inferInstance
    (F ⋙ G).truncLETransitionIso t₁ t₃ n (G.mapIso e ≪≫ f) =
      G.mapIso (F.truncLETransitionIso t₁ t₂ n e) ≪≫ G.truncLETransitionIso t₂ t₃ n f := by
  let : (F ⋙ G).TExact t₁ t₃ := TExact.comp (inferInstance : F.TExact t₁ t₂) inferInstance
  apply Iso.ext
  have : t₃.IsLE ((F ⋙ G).obj ((t₁.truncLE n).obj X)) n := (F ⋙ G).isLE_obj t₁ t₃ _ n
  apply t₃.to_truncLE_obj_ext
  rw [truncLETransitionIso_hom_truncLEι_app]
  simp [← Functor.map_comp]

/-- For two t-exact triangulated functors the direct transition on `τ^{≥ n}` agrees with
the two successive transitions. -/
lemma truncGETransitionIso_comp (e : F.obj X ≅ Y) (f : G.obj Y ≅ Z) :
    let : (F ⋙ G).TExact t₁ t₃ := TExact.comp (inferInstance : F.TExact t₁ t₂) inferInstance
    (F ⋙ G).truncGETransitionIso t₁ t₃ n (G.mapIso e ≪≫ f) =
      G.mapIso (F.truncGETransitionIso t₁ t₂ n e) ≪≫ G.truncGETransitionIso t₂ t₃ n f := by
  let : (F ⋙ G).TExact t₁ t₃ := TExact.comp (inferInstance : F.TExact t₁ t₂) inferInstance
  apply Iso.ext
  have : t₃.IsGE ((t₃.truncGE n).obj Z) n := inferInstance
  rw [← cancel_epi (((F ⋙ G).truncGECompIso t₁ t₃ n).inv.app X)]
  apply t₃.from_truncGE_obj_ext (X := (F ⋙ G).obj X) (n := n)
  rw [← Category.assoc, ← Category.assoc,
    ← map_truncGEπ_app_truncGECompIso_hom_app (F ⋙ G) t₁ t₃ n X]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [map_truncGEπ_app_truncGETransitionIso_hom (F ⋙ G) t₁ t₃ n (G.mapIso e ≪≫ f)]
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
  rw [← G.map_comp_assoc, map_truncGEπ_app_truncGETransitionIso_hom]
  simp only [G.map_comp, Category.assoc, map_truncGEπ_app_truncGETransitionIso_hom]

end CategoryTheory.Functor

