/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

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

/-- Edges with the same underlying simplex have the same class in the homotopy category, up to the
identification of their endpoints. -/
lemma homMk_eq_of_edge_eq {v w v' w' : X _⦋0⦌} {e : Edge v w} {e' : Edge v' w'}
    (h : e'.edge = e.edge) (hv : mk v' = mk v) (hw : mk w = mk w') :
    homMk e' = eqToHom hv ≫ homMk e ≫ eqToHom hw := by
  obtain rfl : v' = v := by rw [← e'.src_eq, h, e.src_eq]
  obtain rfl : w' = w := by rw [← e'.tgt_eq, h, e.tgt_eq]
  obtain rfl := Edge.ext h
  simp

variable (K : SSet.{u})

/-- Postcomposition with `f` sends the constant functor at `x` to the constant functor at `f x`. -/
lemma ihom_map_app_constMaps_app (f : X ⟶ Y) (x : X _⦋0⦌) :
    ((ihom K).map f).app _ ((constMaps K X).app _ x) = (constMaps K Y).app _ (f.app _ x) := by
  rw [← NatTrans.comp_app_apply, constMaps_ihom_map, NatTrans.comp_app_apply]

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
    (h : e'.edge = (e.map ((ihom K).map f)).edge) : mapConstHom K f (homMk e) = homMk e' :=
  (homMk_eq_of_edge_eq h _ _).symm

/-- Conjugation by equalities of objects is compatible with composition. -/
private lemma eqToHom_comp_comp_eqToHom {C : Type*} [Category* C] {a b c a' b' c' : C} (α : a ⟶ b)
    (β : b ⟶ c) (ha : a' = a) (hb : b = b') (hc : c = c') :
    eqToHom ha ≫ (α ≫ β) ≫ eqToHom hc =
      (eqToHom ha ≫ α ≫ eqToHom hb) ≫ eqToHom hb.symm ≫ β ≫ eqToHom hc := by
  simp

/-- Conjugation by equalities of objects is injective on morphisms. -/
private lemma eqToHom_comp_comp_eqToHom_inj {C : Type*} [Category* C] {a b a' b' : C} {α β : a ⟶ b}
    (ha : a' = a) (hb : b = b') :
    eqToHom ha ≫ α ≫ eqToHom hb = eqToHom ha ≫ β ≫ eqToHom hb ↔ α = β := by
  subst ha hb
  simp

/-- The action of `f` is compatible with composition of morphisms. -/
@[simp]
lemma mapConstHom_comp (f : X ⟶ Y) {x y z : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y))
    (θ' : mk ((constMaps K X).app _ y) ⟶ mk ((constMaps K X).app _ z)) :
    mapConstHom K f (θ ≫ θ') = mapConstHom K f θ ≫ mapConstHom K f θ' := by
  rw [mapConstHom, Functor.map_comp]
  exact eqToHom_comp_comp_eqToHom _ _ _ _ _

/-- The action of `f` sends the constant edge at `e` to the constant edge at `f e`. -/
@[simp]
lemma mapConstHom_homMk_map (f : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    mapConstHom K f (homMk (e.map (constMaps K X))) = homMk ((e.map f).map (constMaps K Y)) :=
  mapConstHom_homMk f _ (by
    simp only [Edge.map_edge, ← NatTrans.comp_app_apply, constMaps_ihom_map])

/-- Functors acting up to equalities of objects compose. -/
private lemma map_map_eq_of_comp_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (h : F ⋙ G = H) {a b : C} (θ : a ⟶ b) {a' b' : D}
    {a'' b'' : E} (ha : a' = F.obj a) (hb : F.obj b = b') (ha' : a'' = G.obj a')
    (hb' : G.obj b' = b'') :
    eqToHom ha' ≫ G.map (eqToHom ha ≫ F.map θ ≫ eqToHom hb) ≫ eqToHom hb' =
      eqToHom (by rw [ha', ha, ← h, Functor.comp_obj]) ≫ H.map θ ≫
        eqToHom (by rw [← hb', ← hb, ← h, Functor.comp_obj]) := by
  subst h ha hb ha' hb'
  simp

/-- Acting by `f` and then by `g` is acting by `f ≫ g`. -/
lemma mapConstHom_mapConstHom (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K g (mapConstHom K f θ) = mapConstHom K (f ≫ g) θ := by
  have h : mapHomotopyCategory ((ihom K).map f) ⋙ mapHomotopyCategory ((ihom K).map g) =
      mapHomotopyCategory ((ihom K).map (f ≫ g)) := by
    rw [Functor.map_comp]
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  exact map_map_eq_of_comp_eq h θ (congrArg mk (ihom_map_app_constMaps_app K f x).symm)
    (congrArg mk (ihom_map_app_constMaps_app K f y))
    (congrArg mk (ihom_map_app_constMaps_app K g (f.app _ x)).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g (f.app _ y)))

/-- A homotopy `H` from `f` to `g` gives a natural transformation between their actions, whose
components are the constant edges at the components of `H`. -/
lemma mapConstHom_comp_homMk_component {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) {x y : X _⦋0⦌}
    (θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    mapConstHom K f θ ≫ homMk ((H.component y).map (constMaps K Y)) =
      homMk ((H.component x).map (constMaps K Y)) ≫ mapConstHom K g θ := by
  have hc (z : X _⦋0⦌) := homMk_eq_of_edge_eq (H.component_ihomMap_constMaps K z).symm
    (congrArg mk (ihom_map_app_constMaps_app K f z).symm)
    (congrArg mk (ihom_map_app_constMaps_app K g z))
  have key := (H.ihomMap K).mapHomotopyCategory_map_comp_homMk_component θ
  rw [hc, hc, mapConstHom, mapConstHom]
  exact (eqToHom_comp_comp_eqToHom _ _ _ _ _).symm.trans
    ((congrArg (fun γ ↦ _ ≫ γ ≫ _) key).trans (eqToHom_comp_comp_eqToHom _ _ _ _ _))

/-- The action of `f` identifies two morphisms exactly when the functor induced by postcomposition
with `f` does. -/
lemma mapConstHom_eq_iff (f : X ⟶ Y) {x y : X _⦋0⦌}
    {θ θ' : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)} :
    mapConstHom K f θ = mapConstHom K f θ' ↔ (mapHomotopyCategory ((ihom K).map f)).map θ =
      (mapHomotopyCategory ((ihom K).map f)).map θ' := by
  exact eqToHom_comp_comp_eqToHom_inj _ _

/-- The action of `f` sends `θ` to the class of an edge exactly when the functor induced by
postcomposition with `f` sends `θ` to the class of the same edge. -/
lemma mapConstHom_eq_homMk_iff (f : X ⟶ Y) {x y : X _⦋0⦌}
    {θ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)}
    {e : Edge (((ihom K).map f).app _ ((constMaps K X).app _ x))
      (((ihom K).map f).app _ ((constMaps K X).app _ y))}
    {e' : Edge ((constMaps K Y).app _ (f.app _ x)) ((constMaps K Y).app _ (f.app _ y))}
    (h : e'.edge = e.edge) :
    mapConstHom K f θ = homMk e' ↔ (mapHomotopyCategory ((ihom K).map f)).map θ = homMk e := by
  rw [homMk_eq_of_edge_eq h (congrArg mk (ihom_map_app_constMaps_app K f x).symm)
    (congrArg mk (ihom_map_app_constMaps_app K f y))]
  exact eqToHom_comp_comp_eqToHom_inj _ _

/-- If postcomposition with `f` induces a fully faithful functor of homotopy categories, the action
of `f` on the morphisms between constant functors is bijective. -/
lemma bijective_mapConstHom (f : X ⟶ Y) [(mapHomotopyCategory ((ihom K).map f)).Full]
    [(mapHomotopyCategory ((ihom K).map f)).Faithful] (x y : X _⦋0⦌) :
    Function.Bijective (mapConstHom K f (x := x) (y := y)) := by
  refine ⟨fun θ θ' h ↦ (mapHomotopyCategory ((ihom K).map f)).map_injective
    ((mapConstHom_eq_iff f).1 h), fun χ ↦ ?_⟩
  let χ' : mk (((ihom K).map f).app _ ((constMaps K X).app _ x)) ⟶
      mk (((ihom K).map f).app _ ((constMaps K X).app _ y)) :=
    eqToHom (congrArg mk (ihom_map_app_constMaps_app K f x)) ≫ χ ≫
      eqToHom (congrArg mk (ihom_map_app_constMaps_app K f y).symm)
  obtain ⟨θ, hθ⟩ := (mapHomotopyCategory ((ihom K).map f)).map_surjective
    (X := mk ((constMaps K X).app _ x)) (Y := mk ((constMaps K X).app _ y)) χ'
  refine ⟨θ, ?_⟩
  rw [mapConstHom, hθ]
  simp [χ']

section Pi

variable {ι : Type*} {G : ι → SSet.{u}} [HasProduct G]

/-- Simplices of a functor simplicial set into a product agree if their components do. -/
private lemma ihom_pi_ext {n : ℕ} {s t : ((ihom K).obj (∏ᶜ G)) _⦋n⦌}
    (h : ∀ i, ((ihom K).map (Pi.π G i)).app _ s = ((ihom K).map (Pi.π G i)).app _ t) : s = t :=
  (ihomObjEquiv K _).injective (Pi.hom_ext _ _ fun i ↦ by
    rw [← ihomObjEquiv_ihom_map_app, h, ihomObjEquiv_ihom_map_app])

/-- A family of simplices of the `Fun(K, G i)` is a simplex of `Fun(K, ∏ᵢ G i)`. -/
private lemma exists_ihom_pi {n : ℕ} (s : ∀ i, ((ihom K).obj (G i)) _⦋n⦌) :
    ∃ t : ((ihom K).obj (∏ᶜ G)) _⦋n⦌, ∀ i, ((ihom K).map (Pi.π G i)).app _ t = s i :=
  ⟨(ihomObjEquiv K _).symm (Pi.lift fun i ↦ ihomObjEquiv K _ (s i)), fun i ↦
    (ihomObjEquiv K _).injective (by
      rw [ihomObjEquiv_ihom_map_app, Equiv.apply_symm_apply]
      exact limit.lift_π _ _)⟩

/-- For a product of quasicategories, the morphisms between constant functors `K ⟶ ∏ᵢ G i` are the
families of morphisms between their components. -/
theorem bijective_mapConstHom_π [∀ i, Quasicategory (G i)] (x y : (∏ᶜ G : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun (θ : mk ((constMaps K _).app _ x) ⟶ mk ((constMaps K _).app _ y)) i ↦
      mapConstHom K (Pi.π G i) θ := by
  refine ⟨fun θ θ' h ↦ ?_, fun χ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := homMk_surjective θ
    obtain ⟨e', rfl⟩ := homMk_surjective θ'
    have c (i : ι) : Nonempty (Edge.CompStruct (.id _) (e.map ((ihom K).map (Pi.π G i)))
        (e'.map ((ihom K).map (Pi.π G i)))) :=
      (homMk_eq_homMk_iff _ _).1 ((mapConstHom_eq_iff _).1 (congrFun h i))
    obtain ⟨t, ht⟩ := exists_ihom_pi fun i ↦ (c i).some.simplex
    refine (homMk_eq_homMk_iff _ _).2 ⟨.mk t (ihom_pi_ext fun i ↦ ?_) (ihom_pi_ext fun i ↦ ?_)
      (ihom_pi_ext fun i ↦ ?_)⟩ <;> rw [δ_naturality_apply, ht]
    · exact (c i).some.d₂.trans (congrArg Edge.edge (Edge.map_id _ _)).symm
    · exact (c i).some.d₀
    · exact (c i).some.d₁
  · choose e he using fun i ↦ homMk_surjective (χ i)
    obtain ⟨t, ht⟩ := exists_ihom_pi fun i ↦ (e i).edge
    refine ⟨homMk (.mk t (ihom_pi_ext fun i ↦ ?_) (ihom_pi_ext fun i ↦ ?_)), funext fun i ↦ ?_⟩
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
