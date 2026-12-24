/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.ConstMaps
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.InternalHom
import TauCeti.AlgebraicTopology.SimplicialSet.Product
import TauCeti.CategoryTheory.EqToHom

/-!
# Morphisms between constant functors

Let `K` be a simplicial set. A map `f : X ⟶ Y` sends the constant functor `K ⟶ X` at a vertex `x` to
the constant functor at `f x`. It therefore acts on the morphisms between constant functors in the
homotopy categories of `Fun(K, X)` and `Fun(K, Y)`, as the functor induced by postcomposition with
`f` up to these identifications of the endpoints. The endpoints agree only propositionally, and the
action `SSet.HomotopyCategory.mapConstHom` takes care of this once and for all.

## Main definitions and results

* `SSet.HomotopyCategory.mapConstHom K f`: the action of `f` on the morphisms between constant
  functors, computed on classes of edges by `SSet.HomotopyCategory.mapConstHom_homMk` and compatible
  with composition of morphisms and of maps.
* `SSet.HomotopyCategory.mapConstHom_comp_homMk_component`: a homotopy from `f` to `g` gives a
  natural transformation from the action of `f` to that of `g`.
* `SSet.HomotopyCategory.bijective_mapConstHom`: the action of `f` is bijective when postcomposition
  with `f` is fully faithful on homotopy categories.
* `SSet.HomotopyCategory.bijective_mapConstHom_π`: morphisms between constant functors to a product
  of quasicategories are families of morphisms.
* `SSet.HomotopyCategory.bijective_mapConstHom_of_comp_π`: the two results combined, for a map to a
  product given by its components.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and §1.2.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial

namespace SSet.HomotopyCategory

variable {X Y Z : SSet.{u}}

variable (K : SSet.{u})

/-- The action of a map `f : X ⟶ Y` on the morphisms between constant functors `K ⟶ X` in the
homotopy category of `Fun(K, X)`. -/
noncomputable def mapConstHom (f : X ⟶ Y) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mk ((constMaps K Y).app _ (f.app _ x)) ⟶ mk ((constMaps K Y).app _ (f.app _ y)) :=
  eqToHom (congrArg mk (ihom_map_app_constMaps_app K f x).symm) ≫
    (mapHomotopyCategory ((ihom K).map f)).map θ ≫
    eqToHom (congrArg mk (ihom_map_app_constMaps_app K f y))

variable {K}

/-- The action of `f`, in terms of the functor induced by postcomposition with `f`. -/
lemma mapConstHom_eq (f : X ⟶ Y) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K f θ = eqToHom (congrArg mk (ihom_map_app_constMaps_app K f x).symm) ≫
      (mapHomotopyCategory ((ihom K).map f)).map θ ≫
      eqToHom (congrArg mk (ihom_map_app_constMaps_app K f y)) :=
  (rfl)

/-- The action of `f` on the class of an edge `e` is the class of the image of `e`, with endpoints
written as constant functors. -/
lemma mapConstHom_homMk (f : X ⟶ Y) {x y : X _⦋0⦌}
    (e : Edge ((constMaps K X).app _ x) ((constMaps K X).app _ y))
    {e' : Edge ((constMaps K Y).app _ (f.app _ x)) ((constMaps K Y).app _ (f.app _ y))}
    (h : e'.edge = (e.map ((ihom K).map f)).edge) : mapConstHom K f (homMk e) = homMk e' := by
  rw [mapConstHom_eq, mapHomotopyCategory_map_homMk]
  exact (congr_eqToHom_comp_homMk_comp_eqToHom _ e' h.symm _ _ rfl rfl).trans (by simp)

/-- The action of `f` is compatible with composition of morphisms. -/
@[simp]
lemma mapConstHom_comp (f : X ⟶ Y) {x y z : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y))
    (θ' : mk ((constMaps K X).app _ y) ⟶ mk ((constMaps K X).app _ z)) :
    mapConstHom K f (θ ≫ θ') = mapConstHom K f θ ≫ mapConstHom K f θ' := by
  rw [mapConstHom_eq, mapConstHom_eq, mapConstHom_eq, Functor.map_comp]
  exact (TauCeti.eqToHom_conjugate_eq_comp_iff _
    (congrArg mk (ihom_map_app_constMaps_app K f y).symm)
    (congrArg mk (ihom_map_app_constMaps_app K f z).symm) _ _ _).2 rfl

/-- The action of `f` sends the constant edge at `e` to the constant edge at `f e`. -/
@[simp]
lemma mapConstHom_homMk_map (f : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    mapConstHom K f (homMk (e.map (constMaps K X))) = homMk ((e.map f).map (constMaps K Y)) :=
  mapConstHom_homMk f _ (by
    simp only [Edge.map_edge, ← NatTrans.comp_app_apply, constMaps_ihom_map])

/-- Acting on an identity gives an identity. -/
@[simp]
lemma mapConstHom_id (f : X ⟶ Y) (x : X _⦋0⦌) :
    mapConstHom K f (𝟙 (mk ((constMaps K X).app _ x))) = 𝟙 _ := by
  rw [mapConstHom_eq]
  exact (TauCeti.eqToHom_conjugate_eq_id_iff _ _).2 (CategoryTheory.Functor.map_id _ _)

/-- The identity map acts as the identity. -/
@[simp]
lemma mapConstHom_id_map {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K (𝟙 X) θ = θ := by
  have h : mapHomotopyCategory ((ihom K).map (𝟙 X)) = 𝟭 _ := by
    rw [CategoryTheory.Functor.map_id, mapHomotopyCategory_id]
  rw [mapConstHom_eq, ← heq_iff_eq, eqToHom_comp_heq_iff]
  exact (comp_eqToHom_heq_iff _ _ _).2 (Functor.hcongr_hom h θ)

/-- Acting by `f` and then by `g` is acting by `f ≫ g`. -/
@[simp]
lemma mapConstHom_mapConstHom (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K g (mapConstHom K f θ) = mapConstHom K (f ≫ g) θ := by
  have h : mapHomotopyCategory ((ihom K).map f) ⋙ mapHomotopyCategory ((ihom K).map g) =
      mapHomotopyCategory ((ihom K).map (f ≫ g)) := by
    rw [Functor.map_comp, mapHomotopyCategory_comp]
  rw [mapConstHom_eq g, mapConstHom_eq f, mapConstHom_eq (f ≫ g)]
  refine (Functor.eqToHom_conjugate_map_conjugate (mapHomotopyCategory ((ihom K).map g))
    (congrArg mk (ihom_map_app_constMaps_app K f x).symm)
    (congrArg mk (ihom_map_app_constMaps_app K f y).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g (f.app _ x)).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g (f.app _ y)).symm) _).trans ?_
  rw [← heq_iff_eq, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
  exact (heq_comp_eqToHom_iff _ _ _).2 (Functor.hcongr_hom h θ)

/-- A homotopy `H` from `f` to `g` gives a natural transformation between their actions, whose
components are the constant edges at the components of `H`. -/
lemma mapConstHom_comp_homMk_component {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K f θ ≫ homMk ((H.component y).map (constMaps K Y)) =
      homMk ((H.component x).map (constMaps K Y)) ≫ mapConstHom K g θ := by
  have hc (z : X _⦋0⦌) := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      (congr_eqToHom_comp_homMk_comp_eqToHom _ _ (H.component_ihomMap_constMaps_edge K z)
        (congrArg mk (ihom_map_app_constMaps_app K f z).symm)
        (congrArg mk (ihom_map_app_constMaps_app K g z)) rfl rfl).symm
  have key := (H.ihomMap K).mapHomotopyCategory_map_comp_homMk_component θ
  rw [hc, hc, mapConstHom_eq, mapConstHom_eq]
  exact (TauCeti.eqToHom_conjugate_square _
    (congrArg mk (ihom_map_app_constMaps_app K f y).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g y).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g x).symm) _ _ _ _).2 key

/-- The action of `f` identifies two morphisms exactly when the functor induced by postcomposition
with `f` does. -/
lemma mapConstHom_eq_iff (f : X ⟶ Y) {x y : X _⦋0⦌}
    {θ θ' : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)} :
    mapConstHom K f θ = mapConstHom K f θ' ↔ (mapHomotopyCategory ((ihom K).map f)).map θ =
      (mapHomotopyCategory ((ihom K).map f)).map θ' := by
  rw [mapConstHom_eq, mapConstHom_eq]
  exact TauCeti.eqToHom_conjugate_inj _ _

/-- The action of `f` sends `θ` to the class of an edge exactly when the functor induced by
postcomposition with `f` sends `θ` to the class of the same edge. -/
lemma mapConstHom_eq_homMk_iff (f : X ⟶ Y) {x y : X _⦋0⦌}
    {θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)}
    {e : Edge (((ihom K).map f).app _ ((constMaps K X).app _ x))
      (((ihom K).map f).app _ ((constMaps K X).app _ y))}
    {e' : Edge ((constMaps K Y).app _ (f.app _ x)) ((constMaps K Y).app _ (f.app _ y))}
    (h : e'.edge = e.edge) :
    mapConstHom K f θ = homMk e' ↔ (mapHomotopyCategory ((ihom K).map f)).map θ = homMk e := by
  have he : homMk e' = eqToHom (congrArg mk (ihom_map_app_constMaps_app K f x).symm) ≫ homMk e ≫
      eqToHom (congrArg mk (ihom_map_app_constMaps_app K f y)) := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      (congr_eqToHom_comp_homMk_comp_eqToHom e e' h.symm _ _ rfl rfl).symm
  rw [he, mapConstHom_eq]
  exact TauCeti.eqToHom_conjugate_inj _ _

/-- If postcomposition with `f` induces a fully faithful functor of homotopy categories, the action
of `f` on the morphisms between constant functors is bijective. -/
lemma bijective_mapConstHom (f : X ⟶ Y) [(mapHomotopyCategory ((ihom K).map f)).Full]
    [(mapHomotopyCategory ((ihom K).map f)).Faithful] (x y : X _⦋0⦌) :
    Function.Bijective (mapConstHom K f (x := x) (y := y)) := by
  -- The action is the functor's map on morphisms, followed by transport along endpoint equalities.
  exact (Iso.homCongr (eqToIso (congrArg mk (ihom_map_app_constMaps_app K f x)))
    (eqToIso (congrArg mk (ihom_map_app_constMaps_app K f y)))).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)

section Pi

variable {ι : Type*} {G : ι → SSet.{u}} [HasProduct G]

/-- For a product of quasicategories, the morphisms between constant functors `K ⟶ ∏ᵢ G i` are the
families of morphisms between their components. -/
theorem bijective_mapConstHom_π [∀ i, Quasicategory (G i)] (x y : (∏ᶜ G : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun (θ : mk ((constMaps K _).app _ x) ⟶ mk ((constMaps K _).app _ y)) i ↦
      mapConstHom K (Pi.π G i) θ := by
  -- The functor `Fun(K, -)` preserves the product, being a right adjoint. The cone point and the
  -- projections of the resulting fan are `Fun(K, ∏ᵢ G i)` and its maps to `Fun(K, G i)` by
  -- definition, so the two facts about its simplices are first stated in these terms.
  have hG := isLimitOfHasProductOfPreservesLimit (ihom K) G
  have hext {n : ℕ} {s t : ((ihom K).obj (∏ᶜ G)) _⦋n⦌} (h : ∀ i,
      ((ihom K).map (Pi.π G i)).app _ s = ((ihom K).map (Pi.π G i)).app _ t) : s = t :=
    simplex_ext_of_isLimit_fan hG h
  have hlift {n : ℕ} (s : ∀ i, ((ihom K).obj (G i)) _⦋n⦌) :
      ∃ t : ((ihom K).obj (∏ᶜ G)) _⦋n⦌, ∀ i, ((ihom K).map (Pi.π G i)).app _ t = s i :=
    (exists_simplex_iff_of_isLimit_fan hG fun i y ↦ y = s i).2 fun i ↦ ⟨_, rfl⟩
  refine ⟨fun θ θ' h ↦ ?_, fun χ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := homMk_surjective θ
    obtain ⟨e', rfl⟩ := homMk_surjective θ'
    have c (i : ι) : Nonempty (Edge.CompStruct (.id _) (e.map ((ihom K).map (Pi.π G i)))
        (e'.map ((ihom K).map (Pi.π G i)))) :=
      -- The endpoints agree with those of the images of classes of edges only by definition, so
      -- these images are computed by transitivity rather than by rewriting.
      (homMk_eq_homMk_iff _ _).1 ((mapHomotopyCategory_map_homMk _ _).symm.trans
        (((mapConstHom_eq_iff _).1 (congrFun h i)).trans (mapHomotopyCategory_map_homMk _ _)))
    obtain ⟨t, ht⟩ := hlift fun i ↦ (c i).some.simplex
    refine (homMk_eq_homMk_iff _ _).2 ⟨.mk t (hext fun i ↦ ?_) (hext fun i ↦ ?_)
      (hext fun i ↦ ?_)⟩ <;> rw [δ_naturality_apply, ht]
    · exact (c i).some.d₂.trans (congrArg Edge.edge (Edge.map_id _ _)).symm
    · exact (c i).some.d₀
    · exact (c i).some.d₁
  · choose e he using fun i ↦ homMk_surjective (χ i)
    obtain ⟨t, ht⟩ := hlift fun i ↦ (e i).edge
    refine ⟨homMk (.mk t (hext fun i ↦ ?_) (hext fun i ↦ ?_)), funext fun i ↦ ?_⟩
    · rw [δ_naturality_apply, ht, (e i).src_eq, ihom_map_app_constMaps_app]
    · rw [δ_naturality_apply, ht, (e i).tgt_eq, ihom_map_app_constMaps_app]
    · exact (mapConstHom_homMk _ _ (ht i).symm).trans (he i)

/-- A map `f : X ⟶ ∏ᵢ G i` with components `F i` which induces a fully faithful functor on the
homotopy categories of `Fun(K, -)` identifies the morphisms between constant functors `K ⟶ X` with
the families of morphisms between their images in the `G i`. -/
theorem bijective_mapConstHom_of_comp_π [∀ i, Quasicategory (G i)] (f : X ⟶ ∏ᶜ G)
    [(mapHomotopyCategory ((ihom K).map f)).Full]
    [(mapHomotopyCategory ((ihom K).map f)).Faithful] {F : ∀ i, X ⟶ G i}
    (hf : ∀ i, f ≫ Pi.π G i = F i) (x y : X _⦋0⦌) :
    Function.Bijective fun (θ : mk ((constMaps K _).app _ x) ⟶ mk ((constMaps K _).app _ y)) i ↦
      mapConstHom K (F i) θ := by
  obtain rfl : (fun i ↦ f ≫ Pi.π G i) = F := funext hf
  have h := (bijective_mapConstHom_π (f.app _ x) (f.app _ y)).comp
    (bijective_mapConstHom (K := K) f x y)
  exact funext (fun θ ↦ funext fun i ↦ mapConstHom_mapConstHom f (Pi.π G i) θ) ▸ h

end Pi

end SSet.HomotopyCategory
