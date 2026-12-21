/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# The homotopy category `2`-functor on quasicategories

Mathlib's strict bicategory `SSet.QCat.bicategory` has quasicategories as objects, maps of
simplicial sets as `1`-morphisms and the homotopy categories `ho Fun(X, Y)` as hom-categories.
Taking homotopy categories is a strict `2`-functor from it to the bicategory of categories: on
hom-categories it is `SSet.QCat.homotopyCategoryFunctor`, induced by the comparison
`ho Fun(X, Y) ⥤ (ho X ⥤ ho Y)`.

The content is the compatibility with whiskering. Horizontal composition in `SSet.QCat.bicategory`
is induced by the composition `Fun(X, Y) × Fun(Y, Z) ⟶ Fun(X, Z)` of internal homs. Whiskering a
`2`-morphism, represented by an edge of `Fun(X, Y)` or `Fun(Y, Z)`, by a map is therefore
represented by the image of that edge under postcomposition or precomposition, and evaluating at a
vertex of `X` shows that the induced natural transformations of homotopy categories are the
whiskered ones.

Into the nerve of a category the comparison `ho Fun(X, N D) ⥤ (ho X ⥤ ho (N D))` is an
equivalence, so the `2`-functor is fully faithful on these hom-categories.

## Main declarations

* `SSet.QCat.homotopyCategoryFunctor_map_whiskerLeft`,
  `SSet.QCat.homotopyCategoryFunctor_map_whiskerRight`: `homotopyCategoryFunctor` turns whiskering
  in the bicategory of quasicategories into whiskering of functors.
* `SSet.QCat.homotopyCategoryMap₂`: the natural transformation `ho f ⟶ ho g` given by a
  `2`-morphism `f ⟶ g`.
* `SSet.Homotopy.homotopyClass₂`: the 2-morphism represented by a simplicial homotopy.
* `SSet.QCat.exists_homotopy_app_eq_homMk`: for a `2`-morphism of quasicategories there is a
  homotopy whose edges represent the components of the induced natural transformation of
  homotopy categories.
* `SSet.QCat.homotopyCategoryPseudofunctor`: the homotopy category `2`-functor, a strict
  pseudofunctor from quasicategories to categories.
* `SSet.QCat.fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor`: it is fully faithful on the
  hom-category `X ⟶ Y` when `ho Fun(X, Y) ⥤ (ho X ⥤ ho Y)` is, for example when `Y` is a nerve.

## References

* E. Riehl and D. Verity, *The 2-category theory of quasi-categories*, Adv. Math. 280 (2015),
  §3.2 and Example 4.0.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

namespace QCat

variable {X Y Z : QCat.{u}}

/-- Every `2`-morphism of the bicategory of quasicategories is the class of an edge of the
internal hom between the vertices corresponding to its source and target. -/
private lemma exists_base_eq {f f' : X ⟶ Y} (α : f ⟶ f') :
    ∃ e : Edge (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f'.hom)),
      α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl := by
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective (X := (ihom X.obj).obj Y.obj) α.base
  exact ⟨e, he.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The functor of homotopy categories induced by a composite, as a composite with `ho g`. -/
lemma homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homotopyCategoryFunctor X Z).obj (f ≫ g) =
      (homotopyCategoryFunctor X Y).obj f ⋙ mapHomotopyCategory g.hom := by
  rw [homotopyCategoryFunctor_obj f, ← mapHomotopyCategory_comp]
  exact homotopyCategoryFunctor_obj (f ≫ g)

/-- The functor of homotopy categories induced by a composite, as a composite with `ho f`. -/
lemma homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (homotopyCategoryFunctor X Z).obj (f ≫ g) =
      mapHomotopyCategory f.hom ⋙ (homotopyCategoryFunctor Y Z).obj g := by
  rw [homotopyCategoryFunctor_obj g, ← mapHomotopyCategory_comp]
  exact homotopyCategoryFunctor_obj (f ≫ g)

/-! ### Whiskering

In these proofs the composites and identities of `SSet.QCat.bicategory` live over the quiver
structure of the bicategory, while `X ⟶ Y` elaborates with the one coming from `Cat`; the two
agree only up to unfolding instances. Goals mixing them are not type-correct at reducible
transparency, so `rw` and `simp` fail on them, and the proofs use `erw` and `change`, or state
generic helper lemmas with the composites replaced by arbitrary maps.
-/

/-- Evaluate the image of a transported edge class at a vertex. -/
private lemma homotopyCategoryFunctor_map_app_eq {f f' : X ⟶ Y} (α : f ⟶ f')
    {v v' : ((ihom X.obj).obj Y.obj) _⦋0⦌} (e : Edge v v')
    (hv : CatEnrichedOrdinary.homEquiv f = HomotopyCategory.mk v)
    (hv' : CatEnrichedOrdinary.homEquiv f' = HomotopyCategory.mk v')
    (hα : α.base = eqToHom hv ≫ HomotopyCategory.homMk e ≫ eqToHom hv'.symm)
    (x : X.obj _⦋0⦌) :
    ((homotopyCategoryFunctor X Y).map α).app (.mk x) =
      eqToHom (congrArg (fun F ↦ F.obj (.mk x))
        ((homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f).trans
          (congrArg (ihomHoFunctor X.obj Y.obj).obj hv))) ≫
      ((ihomHoFunctor X.obj Y.obj).map (HomotopyCategory.homMk e)).app (.mk x) ≫
      eqToHom (congrArg (fun F ↦ F.obj (.mk x))
        ((homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f').trans
          (congrArg (ihomHoFunctor X.obj Y.obj).obj hv'))).symm := by
  rw [homotopyCategoryFunctor_map, hα]
  -- The quiver instances of the bicategory and of `Cat` differ syntactically.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [NatTrans.comp_app, eqToHom_app, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The base edge class of right whiskering is obtained by postcomposition. -/
lemma whiskerRight_base_eq {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z)
    (e : Edge (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f'.hom)))
    (he : α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl) :
    (Bicategory.whiskerRight α g).base =
      eqToHom rfl ≫ HomotopyCategory.homMk (e.map ((ihom X.obj).map g.hom)) ≫ eqToHom rfl := by
  -- Expose the horizontal composition in the underlying enriched category.
  change (CatEnrichedOrdinary.hComp α (𝟙 g)).base = _
  refine (CatEnrichedOrdinary.base_mk _).trans ?_
  simp only [he]
  -- The transported composition acts on the product of the edge and the degenerate edge at `g`.
  rfl

/-- Pair a degenerate edge at a map with the edge to be whiskered on the left. -/
def leftWhiskerEdge (f : X ⟶ Y) {v v' : ((ihom Y.obj).obj Z.obj) _⦋0⦌} (e : Edge v v') :
    let w := unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom)
    Edge (X := ((ihom X.obj).obj Y.obj) ⊗ ((ihom Y.obj).obj Z.obj)) (w, v) (w, v') := by
  intro w
  exact Edge.mk (((ihom X.obj).obj Y.obj).σ 0 w, e.edge)
    (Prod.ext (Edge.id w).src_eq e.src_eq) (Prod.ext (Edge.id w).tgt_eq e.tgt_eq)

@[simp]
lemma leftWhiskerEdge_edge (f : X ⟶ Y) {v v' : ((ihom Y.obj).obj Z.obj) _⦋0⦌} (e : Edge v v') :
    (leftWhiskerEdge f e).edge = (((ihom X.obj).obj Y.obj).σ 0
      (unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom)), e.edge) := (rfl)

/-- The base edge class of left whiskering is obtained by composing with a degenerate edge. -/
lemma whiskerLeft_base_eq (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g')
    (e : Edge (unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g.hom))
      (unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g'.hom)))
    (he : α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl) :
    (Bicategory.whiskerLeft f α).base =
      eqToHom rfl ≫ HomotopyCategory.homMk
        ((leftWhiskerEdge f e).map (eComp SSet X.obj Y.obj Z.obj)) ≫ eqToHom rfl := by
  -- Expose the horizontal composition in the underlying enriched category.
  change (CatEnrichedOrdinary.hComp (𝟙 f) α).base = _
  refine (CatEnrichedOrdinary.base_mk _).trans ?_
  simp only [he]
  -- The transported composition acts on the product of the degenerate edge at `f` and the edge.
  rfl

/-- Evaluation of a left-whiskered edge at a vertex is evaluation at its image under the map. -/
private lemma eval_leftWhiskerEdge (f : X ⟶ Y) {v v' : ((ihom Y.obj).obj Z.obj) _⦋0⦌}
    (e : Edge v v') (x : X.obj _⦋0⦌) :
    ((ihom.ev X.obj).app Z.obj).app _
        (X.obj.σ 0 x, ((leftWhiskerEdge f e).map (eComp SSet X.obj Y.obj Z.obj)).edge) =
      ((ihom.ev Y.obj).app Z.obj).app _ (Y.obj.σ 0 (f.hom.app _ x), e.edge) := by
  have h : X.obj ◁ eComp SSet X.obj Y.obj Z.obj ≫ (ihom.ev X.obj).app Z.obj =
      compTranspose X.obj Y.obj Z.obj := by
    -- The simplicial enrichment uses internal-hom composition.
    change X.obj ◁ MonoidalClosed.comp X.obj Y.obj Z.obj ≫ (ihom.ev X.obj).app Z.obj = _
    rw [MonoidalClosed.comp_eq, whiskerLeft_curry_ihom_ev_app]
  rw [compTranspose_eq] at h
  have hσ := ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋1⦌))
    ((X.obj.σ 0 x, (leftWhiskerEdge f e).edge) :
      (X.obj ⊗ (((ihom X.obj).obj Y.obj) ⊗ ((ihom Y.obj).obj Z.obj))) _⦋1⦌)
  rw [← σ_naturality_apply]
  exact hσ

/-- The computation behind `homotopyCategoryFunctor_map_whiskerRight`, for `2`-morphisms given by
edges and with the composites replaced by arbitrary maps `h` and `h'`. -/
private lemma homotopyCategoryFunctor_map_eq_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f')
    (g : Y ⟶ Z) {h h' : X ⟶ Z} (β : h ⟶ h') {u u' : ((ihom X.obj).obj Y.obj) _⦋0⦌}
    (e : Edge u u') (hu : CatEnrichedOrdinary.homEquiv f = HomotopyCategory.mk u)
    (hu' : CatEnrichedOrdinary.homEquiv f' = HomotopyCategory.mk u')
    (hα : α.base = eqToHom hu ≫ HomotopyCategory.homMk e ≫ eqToHom hu'.symm)
    (hh : CatEnrichedOrdinary.homEquiv h =
      HomotopyCategory.mk (((ihom X.obj).map g.hom).app _ u))
    (hh' : CatEnrichedOrdinary.homEquiv h' =
      HomotopyCategory.mk (((ihom X.obj).map g.hom).app _ u'))
    (hβ : β.base = eqToHom hh ≫ HomotopyCategory.homMk (e.map ((ihom X.obj).map g.hom)) ≫
      eqToHom hh'.symm)
    (hobj : (homotopyCategoryFunctor X Z).obj h =
      (homotopyCategoryFunctor X Y).obj f ⋙ mapHomotopyCategory g.hom)
    (hobj' : (homotopyCategoryFunctor X Z).obj h' =
      (homotopyCategoryFunctor X Y).obj f' ⋙ mapHomotopyCategory g.hom) :
    (homotopyCategoryFunctor X Z).map β = eqToHom hobj ≫
      Functor.whiskerRight ((homotopyCategoryFunctor X Y).map α) (mapHomotopyCategory g.hom) ≫
      eqToHom hobj'.symm := by
  ext a
  induction a with | mk x => ?_
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app]
  rw [homotopyCategoryFunctor_map_app_eq α e hu hu' hα,
    homotopyCategoryFunctor_map_app_eq β _ hh hh' hβ]
  simp only [Functor.map_comp, eqToHom_map, ihomHoFunctor_map_homMk_app,
    mapHomotopyCategory_map_homMk, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Category.assoc, eqToHom_trans]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((ihom.ev X.obj).naturality g.hom) (Opposite.op ⦋1⦌))
    ((X.obj.σ 0 x, e.edge) : (MonoidalCategory.tensorObj X.obj ((ihom X.obj).obj Y.obj)) _⦋1⦌)

/-- **Whiskering on the right in the bicategory of quasicategories** is whiskering of functors
between homotopy categories. -/
lemma homotopyCategoryFunctor_map_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    (homotopyCategoryFunctor X Z).map (Bicategory.whiskerRight α g) =
      eqToHom (homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory f g) ≫
        Functor.whiskerRight ((homotopyCategoryFunctor X Y).map α) (mapHomotopyCategory g.hom) ≫
        eqToHom (homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory f' g).symm := by
  -- `α ▷ g` is the class of the image of an edge `e` representing `α` under postcomposition
  -- with `g`.
  obtain ⟨e, he⟩ := exists_base_eq α
  exact homotopyCategoryFunctor_map_eq_whiskerRight α g _ e rfl rfl he rfl rfl
    (whiskerRight_base_eq α g e he)
    (homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory f g)
    (homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory f' g)

/-- The computation behind `homotopyCategoryFunctor_map_whiskerLeft`, for `2`-morphisms given by
edges and with the composites replaced by arbitrary maps `h` and `h'`. -/
private lemma homotopyCategoryFunctor_map_eq_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g')
    {h h' : X ⟶ Z} (β : h ⟶ h') {u u' : ((ihom Y.obj).obj Z.obj) _⦋0⦌}
    (e : Edge u u') (hu : CatEnrichedOrdinary.homEquiv g = HomotopyCategory.mk u)
    (hu' : CatEnrichedOrdinary.homEquiv g' = HomotopyCategory.mk u')
    (hα : α.base = eqToHom hu ≫ HomotopyCategory.homMk e ≫ eqToHom hu'.symm)
    {w w' : ((ihom X.obj).obj Z.obj) _⦋0⦌} (e' : Edge w w')
    (hh : CatEnrichedOrdinary.homEquiv h = HomotopyCategory.mk w)
    (hh' : CatEnrichedOrdinary.homEquiv h' = HomotopyCategory.mk w')
    (hβ : β.base = eqToHom hh ≫ HomotopyCategory.homMk e' ≫ eqToHom hh'.symm)
    (he' : ∀ x : X.obj _⦋0⦌, ((ihom.ev X.obj).app Z.obj).app _ (X.obj.σ 0 x, e'.edge) =
      ((ihom.ev Y.obj).app Z.obj).app _ (Y.obj.σ 0 (f.hom.app _ x), e.edge))
    (hobj : (homotopyCategoryFunctor X Z).obj h =
      mapHomotopyCategory f.hom ⋙ (homotopyCategoryFunctor Y Z).obj g)
    (hobj' : (homotopyCategoryFunctor X Z).obj h' =
      mapHomotopyCategory f.hom ⋙ (homotopyCategoryFunctor Y Z).obj g') :
    (homotopyCategoryFunctor X Z).map β = eqToHom hobj ≫
      Functor.whiskerLeft (mapHomotopyCategory f.hom) ((homotopyCategoryFunctor Y Z).map α) ≫
      eqToHom hobj'.symm := by
  ext a
  induction a with | mk x => ?_
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app, Functor.comp_obj,
    mapHomotopyCategory_obj_mk]
  rw [homotopyCategoryFunctor_map_app_eq α e hu hu' hα,
    homotopyCategoryFunctor_map_app_eq β e' hh hh' hβ]
  simp only [ihomHoFunctor_map_homMk_app, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc, eqToHom_trans]
  apply HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom
  exact he' x

/-- **Whiskering on the left in the bicategory of quasicategories** is whiskering of functors
between homotopy categories. -/
lemma homotopyCategoryFunctor_map_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g') :
    (homotopyCategoryFunctor X Z).map (Bicategory.whiskerLeft f α) =
      eqToHom (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g) ≫
        Functor.whiskerLeft (mapHomotopyCategory f.hom) ((homotopyCategoryFunctor Y Z).map α) ≫
        eqToHom (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g').symm := by
  -- `f ◁ α` is the class of the image of the edge `(σ₀ f, e)` of `Fun(X, Y) × Fun(Y, Z)` under
  -- composition, whose component at `x` evaluates `e` at `f x`.
  obtain ⟨e, he⟩ := exists_base_eq α
  exact homotopyCategoryFunctor_map_eq_whiskerLeft f α _ e rfl rfl he
    ((leftWhiskerEdge f e).map (eComp SSet X.obj Y.obj Z.obj)) rfl rfl
    (whiskerLeft_base_eq f α e he) (eval_leftWhiskerEdge f e)
    (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g)
    (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g')

/-! ### The homotopy category `2`-functor -/

/-- The action on `2`-morphisms of the homotopy category `2`-functor
`homotopyCategoryPseudofunctor`: the natural transformation `ho f ⟶ ho g` given by
`homotopyCategoryFunctor`. -/
noncomputable def homotopyCategoryMap₂ {f g : X ⟶ Y} (α : f ⟶ g) :
    hoFunctor.map f.hom ⟶ hoFunctor.map g.hom :=
  NatTrans.toCatHom₂ (eqToHom (homotopyCategoryFunctor_obj f).symm ≫
    (homotopyCategoryFunctor X Y).map α ≫ eqToHom (homotopyCategoryFunctor_obj g))

/-- The underlying natural transformation of `homotopyCategoryMap₂ α`. -/
@[simp]
lemma homotopyCategoryMap₂_toNatTrans {f g : X ⟶ Y} (α : f ⟶ g) :
    (homotopyCategoryMap₂ α).toNatTrans =
      eqToHom (homotopyCategoryFunctor_obj f).symm ≫ (homotopyCategoryFunctor X Y).map α ≫
        eqToHom (homotopyCategoryFunctor_obj g) :=
  (rfl)

end QCat

namespace Homotopy

open QCat

variable {X Y : QCat.{u}} {f g : X ⟶ Y}

/-- The 2-morphism represented by a simplicial homotopy. -/
noncomputable def homotopyClass₂ (H : Homotopy f.hom g.hom) : f ⟶ g :=
  CatEnrichedOrdinary.Hom.mk (eqToHom (homEquiv_eq_mk f) ≫
    HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      eqToHom (homEquiv_eq_mk g).symm)

@[simp]
lemma homotopyClass₂_base (H : Homotopy f.hom g.hom) : (homotopyClass₂ H).base =
    eqToHom (homEquiv_eq_mk f) ≫ HomotopyCategory.homMk ((ihomEdgeEquiv f.hom g.hom).symm H) ≫
      eqToHom (homEquiv_eq_mk g).symm :=
  CatEnrichedOrdinary.base_mk _

/-- Each 2-morphism of quasicategories can be represented by a simplicial homotopy. -/
lemma homotopyClass₂_surjective : Function.Surjective (homotopyClass₂ (f := f) (g := g)) := by
  intro α
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective (X := (ihom X.obj).obj Y.obj)
    (eqToHom (homEquiv_eq_mk f).symm ≫ α.base ≫ eqToHom (homEquiv_eq_mk g))
  refine ⟨ihomEdgeEquiv _ _ e, ?_⟩
  apply CatEnrichedOrdinary.Hom.ext
  rw [homotopyClass₂_base, Equiv.symm_apply_apply]
  have hα : α.base = (eqToHom (homEquiv_eq_mk f) ≫ HomotopyCategory.homMk e) ≫
      eqToHom (homEquiv_eq_mk g).symm :=
    (comp_eqToHom_iff _ _ _).1 ((eqToHom_comp_iff _ _ _).1 he.symm)
  exact (Category.assoc _ _ _).symm.trans hα.symm

end Homotopy

namespace QCat

variable {X Y Z : QCat.{u}}

open CartesianMonoidalCategory in
/-- Evaluation of a homotopy representing a 2-morphism gives the components of the
induced natural transformation of homotopy categories. -/
lemma homotopyCategoryMap₂_homotopyClass₂_app {f g : X ⟶ Y}
    (H : Homotopy f.hom g.hom) (x : X.obj _⦋0⦌) :
    (homotopyCategoryMap₂ (H.homotopyClass₂)).toNatTrans.app (HomotopyCategory.mk x) =
      HomotopyCategory.homMk (H.component x) := by
  let e := (ihomEdgeEquiv f.hom g.hom).symm H
  rw [homotopyCategoryMap₂_toNatTrans, homotopyCategoryFunctor_map, Homotopy.homotopyClass₂_base]
  -- The quiver instances of the bicategory and of `Cat` differ syntactically.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [NatTrans.comp_app, eqToHom_app, Category.assoc]
  rw [ihomHoFunctor_map_homMk_app]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine (HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom _ (H.component x)
    ?_ _ _ rfl rfl).trans (by simp)
  have hc : (const x : (ihom X.obj).obj Y.obj ⟶ X.obj).app _ e.edge = X.obj.σ 0 x := by
    rw [const_app_one, Edge.id_edge]
  -- The edge from `ihomHoFunctor_map_homMk_app` is the evaluation of the pair `(σ 0 x, e)`:
  -- `Edge.mk` and `Edge.map` only wrap that `1`-simplex.
  calc _ = ((ihom.ev X.obj).app Y.obj).app _ (X.obj.σ 0 x, e.edge) := rfl
    _ = ((ihom.ev X.obj).app Y.obj).app _
        ((const x : (ihom X.obj).obj Y.obj ⟶ X.obj).app _ e.edge, e.edge) := by rw [hc]
    -- Simplices of a product are pairs, and `lift` is the pairing of its components.
    _ = (lift (const x) (𝟙 _) ≫ (ihom.ev X.obj).app Y.obj).app _ e.edge := rfl
    -- `Edge.ofEq` and `Edge.map` leave the underlying `1`-simplex unchanged.
    _ = (H.component x).edge := by rw [Homotopy.component_def, ← evalAt_eq]; rfl

open CartesianMonoidalCategory in
/-- **The components of a `2`-morphism of quasicategories come from a homotopy.** For a
`2`-morphism `α : f ⟶ f'` of the bicategory of quasicategories there is a homotopy from `f` to `f'`
whose edge at each vertex `x` represents the component at `x` of the natural transformation
`homotopyCategoryMap₂ α` of homotopy categories. The statement only concerns these evaluated
components, not the class of the homotopy in `ho Fun(X, Y)`. -/
lemma exists_homotopy_app_eq_homMk {f f' : X ⟶ Y} (α : f ⟶ f') :
    ∃ H : Homotopy f.hom f'.hom, ∀ x : X.obj _⦋0⦌,
      ∃ e : Edge (f.hom.app _ x) (f'.hom.app _ x),
        e.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) ∧
        (homotopyCategoryMap₂ α).toNatTrans.app (HomotopyCategory.mk x) =
          HomotopyCategory.homMk e := by
  obtain ⟨H, rfl⟩ := Homotopy.homotopyClass₂_surjective α
  exact ⟨H, fun x ↦ ⟨H.component x, H.component_edge x,
    homotopyCategoryMap₂_homotopyClass₂_app H x⟩⟩

/-- The `2`-morphisms whose image under `homotopyCategoryFunctor` is an identity. -/
private lemma map₂_eq_id {f : X ⟶ Y} (β : f ⟶ f) (hβ : (homotopyCategoryFunctor X Y).map β = 𝟙 _) :
    homotopyCategoryMap₂ β = 𝟙 _ := by
  ext1
  simp only [homotopyCategoryMap₂_toNatTrans]
  rw [hβ]
  simp

/-- The `2`-morphisms whose image under `homotopyCategoryFunctor` is a composite. -/
private lemma map₂_eq_comp {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) (γ : f ⟶ h)
    (hγ : (homotopyCategoryFunctor X Y).map γ =
      (homotopyCategoryFunctor X Y).map α ≫ (homotopyCategoryFunctor X Y).map β) :
    homotopyCategoryMap₂ γ = homotopyCategoryMap₂ α ≫ homotopyCategoryMap₂ β := by
  ext1
  simp only [homotopyCategoryMap₂_toNatTrans, Cat.Hom.toNatTrans_comp]
  rw [hγ]
  simp

/-- `homotopyCategoryMap₂` on `2`-morphisms whose image under `homotopyCategoryFunctor` is a
whiskering on the left; stated for arbitrary maps `h` and `h'` in place of the composites. -/
private lemma map₂_eq_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g') {h h' : X ⟶ Z}
    (β : h ⟶ h') (hobj : (homotopyCategoryFunctor X Z).obj h =
      mapHomotopyCategory f.hom ⋙ (homotopyCategoryFunctor Y Z).obj g)
    (hobj' : (homotopyCategoryFunctor X Z).obj h' =
      mapHomotopyCategory f.hom ⋙ (homotopyCategoryFunctor Y Z).obj g')
    (hβ : (homotopyCategoryFunctor X Z).map β = eqToHom hobj ≫
      Functor.whiskerLeft (mapHomotopyCategory f.hom) ((homotopyCategoryFunctor Y Z).map α) ≫
      eqToHom hobj'.symm)
    (hh : hoFunctor.map h.hom = hoFunctor.map f.hom ≫ hoFunctor.map g.hom)
    (hh' : hoFunctor.map h'.hom = hoFunctor.map f.hom ≫ hoFunctor.map g'.hom) :
    homotopyCategoryMap₂ β = eqToHom hh ≫
      Bicategory.whiskerLeft (hoFunctor.map f.hom) (homotopyCategoryMap₂ α) ≫ eqToHom hh'.symm := by
  ext1
  simp only [homotopyCategoryMap₂_toNatTrans]
  rw [hβ]
  ext x
  simp [Cat.Hom₂.eqToHom_toNatTrans]

/-- `eqToHom_map` for `mapHomotopyCategory`, with `eqToHom` taken in the category
`hoFunctor.obj A`, the form in which it appears after unfolding whiskering in `Cat`. -/
private lemma mapHomotopyCategory_map_eqToHom {A B : SSet.{u}} (g : A ⟶ B)
    {x y : hoFunctor.obj A} (p : x = y) :
    (mapHomotopyCategory g).map (eqToHom p) = eqToHom (congrArg (mapHomotopyCategory g).obj p) :=
  eqToHom_map _ _

/-- `homotopyCategoryMap₂` on `2`-morphisms whose image under `homotopyCategoryFunctor` is a
whiskering on the right; stated for arbitrary maps `h` and `h'` in place of the composites. -/
private lemma map₂_eq_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) {h h' : X ⟶ Z}
    (β : h ⟶ h') (hobj : (homotopyCategoryFunctor X Z).obj h =
      (homotopyCategoryFunctor X Y).obj f ⋙ mapHomotopyCategory g.hom)
    (hobj' : (homotopyCategoryFunctor X Z).obj h' =
      (homotopyCategoryFunctor X Y).obj f' ⋙ mapHomotopyCategory g.hom)
    (hβ : (homotopyCategoryFunctor X Z).map β = eqToHom hobj ≫
      Functor.whiskerRight ((homotopyCategoryFunctor X Y).map α) (mapHomotopyCategory g.hom) ≫
      eqToHom hobj'.symm)
    (hh : hoFunctor.map h.hom = hoFunctor.map f.hom ≫ hoFunctor.map g.hom)
    (hh' : hoFunctor.map h'.hom = hoFunctor.map f'.hom ≫ hoFunctor.map g.hom) :
    homotopyCategoryMap₂ β = eqToHom hh ≫
      Bicategory.whiskerRight (homotopyCategoryMap₂ α) (hoFunctor.map g.hom) ≫
      eqToHom hh'.symm := by
  ext1
  simp only [homotopyCategoryMap₂_toNatTrans]
  rw [hβ]
  ext x
  simp [Cat.Hom₂.eqToHom_toNatTrans, mapHomotopyCategory_map_eqToHom]

/-- `homotopyCategoryMap₂` preserves identities. -/
@[simp]
lemma homotopyCategoryMap₂_id (f : X ⟶ Y) : homotopyCategoryMap₂ (𝟙 f) = 𝟙 _ :=
  map₂_eq_id _ ((homotopyCategoryFunctor X Y).map_id f)

/-- `homotopyCategoryMap₂` preserves composites. -/
@[simp]
lemma homotopyCategoryMap₂_comp {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    homotopyCategoryMap₂ (α ≫ β) = homotopyCategoryMap₂ α ≫ homotopyCategoryMap₂ β :=
  map₂_eq_comp α β _ ((homotopyCategoryFunctor X Y).map_comp α β)

/-- `homotopyCategoryMap₂` turns whiskering on the left into whiskering on the left. -/
lemma homotopyCategoryMap₂_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (α : g ⟶ g') :
    homotopyCategoryMap₂ (Bicategory.whiskerLeft f α) =
      eqToHom (hoFunctor.map_comp f.hom g.hom) ≫
        Bicategory.whiskerLeft (hoFunctor.map f.hom) (homotopyCategoryMap₂ α) ≫
        eqToHom (hoFunctor.map_comp f.hom g'.hom).symm :=
  map₂_eq_whiskerLeft f α _ _ (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g')
    (homotopyCategoryFunctor_map_whiskerLeft f α) (hoFunctor.map_comp f.hom g.hom)
    (hoFunctor.map_comp f.hom g'.hom)

/-- `homotopyCategoryMap₂` turns whiskering on the right into whiskering on the right. -/
lemma homotopyCategoryMap₂_whiskerRight {f f' : X ⟶ Y} (α : f ⟶ f') (g : Y ⟶ Z) :
    homotopyCategoryMap₂ (Bicategory.whiskerRight α g) =
      eqToHom (hoFunctor.map_comp f.hom g.hom) ≫
        Bicategory.whiskerRight (homotopyCategoryMap₂ α) (hoFunctor.map g.hom) ≫
        eqToHom (hoFunctor.map_comp f'.hom g.hom).symm :=
  map₂_eq_whiskerRight α g _ _ (homotopyCategoryFunctor_obj_comp_eq_comp_mapHomotopyCategory f' g)
    (homotopyCategoryFunctor_map_whiskerRight α g) (hoFunctor.map_comp f.hom g.hom)
    (hoFunctor.map_comp f'.hom g.hom)

/-- **The homotopy category `2`-functor** from the bicategory of quasicategories to the bicategory
of categories: it sends a quasicategory `X` to its homotopy category, a map `f` to
`mapHomotopyCategory f`, and a `2`-morphism to `homotopyCategoryMap₂`, given by
`homotopyCategoryFunctor`. It is strict: it preserves identities and composites of `1`-morphisms on
the nose. -/
@[expose] noncomputable def homotopyCategoryPseudofunctor :
    StrictPseudofunctor QCat.{u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj X := hoFunctor.obj X.obj
      map f := hoFunctor.map f.hom
      map₂ := homotopyCategoryMap₂
      map₂_id := homotopyCategoryMap₂_id
      map₂_comp := homotopyCategoryMap₂_comp
      map_id X := hoFunctor.map_id X.obj
      map_comp f g := hoFunctor.map_comp f.hom g.hom
      map₂_whisker_left f _ _ α := homotopyCategoryMap₂_whiskerLeft f α
      map₂_whisker_right α g := homotopyCategoryMap₂_whiskerRight α g }

/-- The homotopy category `2`-functor sends a quasicategory to its homotopy category. -/
@[simp]
lemma homotopyCategoryPseudofunctor_obj (X : QCat.{u}) :
    homotopyCategoryPseudofunctor.obj X = hoFunctor.obj X.obj :=
  rfl

/-- The homotopy category `2`-functor sends a map to the induced functor. -/
@[simp]
lemma homotopyCategoryPseudofunctor_map (f : X ⟶ Y) :
    homotopyCategoryPseudofunctor.map f = hoFunctor.map f.hom :=
  rfl

/-- The homotopy category `2`-functor acts on `2`-morphisms by `homotopyCategoryMap₂`. -/
@[simp]
lemma homotopyCategoryPseudofunctor_map₂ {f g : X ⟶ Y} (α : f ⟶ g) :
    homotopyCategoryPseudofunctor.map₂ α = homotopyCategoryMap₂ α :=
  rfl

/-! ### Full faithfulness -/

/-- The comparison `ho Fun(X, Y) ⥤ (ho X ⥤ ho Y)` sends the object of a map `f` to `ho f`. -/
private lemma eq_ihomHoFunctor_obj_homEquiv (f : X ⟶ Y) :
    (ihomHoFunctor X.obj Y.obj).obj (CatEnrichedOrdinary.homEquiv f) =
      (hoFunctor.map f.hom).toFunctor :=
  (homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f).symm.trans (homotopyCategoryFunctor_obj f)

/-- `homotopyCategoryMap₂` of a preimage under a fully faithful comparison. -/
private lemma homotopyCategoryMap₂_mk_preimage (h : (ihomHoFunctor X.obj Y.obj).FullyFaithful)
    {f g : X ⟶ Y} (φ : hoFunctor.map f.hom ⟶ hoFunctor.map g.hom) :
    homotopyCategoryMap₂ (CatEnrichedOrdinary.Hom.mk (h.preimage
      (eqToHom (eq_ihomHoFunctor_obj_homEquiv f) ≫ φ.toNatTrans ≫
        eqToHom (eq_ihomHoFunctor_obj_homEquiv g).symm))) = φ := by
  ext1
  rw [homotopyCategoryMap₂_toNatTrans, homotopyCategoryFunctor_map]
  -- `erw`: the functor `ihomHoFunctor` is only seen up to the instance of its source category.
  erw [h.map_preimage]
  simp

/-- The preimage of `homotopyCategoryMap₂ α` under a fully faithful comparison is `α`. -/
private lemma preimage_homotopyCategoryMap₂ (h : (ihomHoFunctor X.obj Y.obj).FullyFaithful)
    {f g : X ⟶ Y} (α : f ⟶ g) :
    CatEnrichedOrdinary.Hom.mk (h.preimage
      (eqToHom (eq_ihomHoFunctor_obj_homEquiv f) ≫ (homotopyCategoryMap₂ α).toNatTrans ≫
        eqToHom (eq_ihomHoFunctor_obj_homEquiv g).symm)) = α := by
  refine CatEnrichedOrdinary.Hom.ext _ _ (h.map_injective ?_)
  -- `erw`: the functor `ihomHoFunctor` is only seen up to the instance of its source category.
  erw [h.map_preimage]
  rw [homotopyCategoryMap₂_toNatTrans, homotopyCategoryFunctor_map]
  simp

/-- The homotopy category `2`-functor is fully faithful on the hom-category `X ⟶ Y` when the
comparison `ho Fun(X, Y) ⥤ (ho X ⥤ ho Y)` is. -/
noncomputable def fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor
    (h : (ihomHoFunctor X.obj Y.obj).FullyFaithful) :
    (homotopyCategoryPseudofunctor.toPseudofunctor.mapFunctor X Y).FullyFaithful where
  preimage {f g} φ := CatEnrichedOrdinary.Hom.mk (h.preimage
    (eqToHom (eq_ihomHoFunctor_obj_homEquiv f) ≫ φ.toNatTrans ≫
      eqToHom (eq_ihomHoFunctor_obj_homEquiv g).symm))
  map_preimage φ := homotopyCategoryMap₂_mk_preimage h φ
  preimage_map α := preimage_homotopyCategoryMap₂ h α

end QCat

end SSet
