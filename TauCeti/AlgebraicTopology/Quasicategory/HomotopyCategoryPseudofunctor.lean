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
* `SSet.QCat.homotopyCategoryPseudofunctor`: the homotopy category `2`-functor, a strict
  pseudofunctor from quasicategories to categories.
* `SSet.QCat.fullyFaithfulMapFunctorHomotopyCategoryPseudofunctor`: it is fully faithful on the
  hom-category `X ⟶ Y` when `ho Fun(X, Y) ⥤ (ho X ⥤ ho Y)` is, for example when `Y` is a nerve.

## References

* E. Riehl and D. Verity, *The 2-category theory of quasi-categories*, Adv. Math. 280 (2015),
  §1.4.
-/

public section

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

namespace HomotopyCategory

/-- Two edges with the same underlying `1`-simplex have the same class in the homotopy category,
up to identifications of their endpoints. -/
private lemma eqToHom_comp_homMk_comp_eqToHom {V : SSet.{u}} {a b : V.HomotopyCategory}
    {x y x' y' : V _⦋0⦌} (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge)
    (hx : a = mk x) (hy : mk y = b) (hx' : a = mk x') (hy' : mk y' = b) :
    eqToHom hx ≫ homMk e ≫ eqToHom hy = eqToHom hx' ≫ homMk e' ≫ eqToHom hy' := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := by cases e; cases e'; cases h; rfl
  rfl

end HomotopyCategory

namespace QCat

variable {X Y Z : QCat.{u}}

/-- Every `2`-morphism of the bicategory of quasicategories is the class of an edge of the
internal hom between the vertices corresponding to its source and target. -/
private lemma exists_base_eq {f f' : X ⟶ Y} (α : f ⟶ f') :
    ∃ e : Edge (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom))
      (SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f'.hom)),
      α.base = eqToHom rfl ≫ HomotopyCategory.homMk e ≫ eqToHom rfl := by
  have := Y.property
  obtain ⟨e, he⟩ := HomotopyCategory.homMk_surjective (X := (ihom X.obj).obj Y.obj) α.base
  exact ⟨e, he.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

private lemma mapHomotopyCategory_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g).hom = mapHomotopyCategory f.hom ⋙ mapHomotopyCategory g.hom :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f.hom g.hom)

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
  rw [homotopyCategoryFunctor_map, homotopyCategoryFunctor_map, hα, hβ]
  -- `erw`: the quiver instances of the bicategory and of `Cat` differ syntactically.
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [NatTrans.comp_app, eqToHom_app,
    Functor.whiskerRight_app, Functor.map_comp, eqToHom_map, ihomHoFunctor_map_homMk_app,
    mapHomotopyCategory_map_homMk, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Category.assoc, eqToHom_trans]
  apply HomotopyCategory.eqToHom_comp_homMk_comp_eqToHom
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
    -- `change` exposes the `eqToHom` conjugation hidden behind the bicategory's instances.
    (by change eqToHom _ ≫ _ ≫ eqToHom _ = _; rw [he]; rfl)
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
  rw [homotopyCategoryFunctor_map, homotopyCategoryFunctor_map, hα, hβ]
  -- `erw`: the quiver instances of the bicategory and of `Cat` differ syntactically.
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map, eqToHom_map, eqToHom_map]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app, ihomHoFunctor_map_homMk_app,
    mapHomotopyCategory_obj_mk, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  apply HomotopyCategory.eqToHom_comp_homMk_comp_eqToHom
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
  let v := SSet.unitHomEquiv ((ihom X.obj).obj Y.obj) (eHomEquiv SSet f.hom)
  let e₀ : Edge (X := MonoidalCategory.tensorObj ((ihom X.obj).obj Y.obj) ((ihom Y.obj).obj Z.obj))
      (v, SSet.unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g.hom))
      (v, SSet.unitHomEquiv ((ihom Y.obj).obj Z.obj) (eHomEquiv SSet g'.hom)) :=
    Edge.mk (((ihom X.obj).obj Y.obj).σ 0 v, e.edge) (Prod.ext (Edge.id v).src_eq e.src_eq)
      (Prod.ext (Edge.id v).tgt_eq e.tgt_eq)
  refine homotopyCategoryFunctor_map_eq_whiskerLeft f α _ e rfl rfl he
    (e₀.map (eComp SSet X.obj Y.obj Z.obj)) rfl rfl
    -- `change` exposes the `eqToHom` conjugation hidden behind the bicategory's instances.
    (by change eqToHom _ ≫ _ ≫ eqToHom _ = _; rw [he]; rfl) (fun x ↦ ?_)
    (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g)
    (homotopyCategoryFunctor_obj_comp_eq_mapHomotopyCategory_comp f g')
  -- Composition of internal homs evaluates by definition, which `change` unfolds.
  change (ConcreteCategory.hom (e.edge.app _ (𝟙 _))) (f.hom.app _ (X.obj.σ 0 x)) =
    (ConcreteCategory.hom (e.edge.app _ (𝟙 _))) (Y.obj.σ 0 (f.hom.app _ x))
  rw [σ_naturality_apply]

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

/-- The `2`-morphisms whose image under `homotopyCategoryFunctor` is an `eqToHom`. -/
private lemma map₂_eq_eqToHom {f g : X ⟶ Y} (β : f ⟶ g) (p : f = g)
    (hβ : (homotopyCategoryFunctor X Y).map β = eqToHom (congrArg _ p)) :
    homotopyCategoryMap₂ β =
      eqToHom (congrArg (fun h ↦ hoFunctor.map (InducedCategory.Hom.hom h)) p) := by
  subst p
  exact map₂_eq_id β hβ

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
  simp only [homotopyCategoryFunctor_map, hoFunctor_obj, Cat.of_α, Functor.whiskerRight_comp,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, NatTrans.comp_app, Functor.comp_obj,
    eqToHom_app, Functor.whiskerRight_app, hoFunctor_map, Cat.Hom.toNatTrans_comp,
    Functor.toCatHom_toFunctor, Cat.Hom.comp_toFunctor, Cat.Hom₂.eqToHom_toNatTrans,
    Cat.whiskerRight_toNatTrans, homotopyCategoryMap₂_toNatTrans]
  -- The `eqToHom` images under `ho g` are only seen up to the instance of their category.
  repeat erw [eqToHom_map]
  simp

/-- `homotopyCategoryMap₂` preserves identities. -/
@[simp]
lemma homotopyCategoryMap₂_id (f : X ⟶ Y) : homotopyCategoryMap₂ (𝟙 f) = 𝟙 _ :=
  map₂_eq_id _ ((homotopyCategoryFunctor X Y).map_id f)

/-- `homotopyCategoryMap₂` preserves composites. -/
@[simp]
lemma homotopyCategoryMap₂_comp {f g h : X ⟶ Y} (α : f ⟶ g) (β : g ⟶ h) :
    homotopyCategoryMap₂ (α ≫ β) = homotopyCategoryMap₂ α ≫ homotopyCategoryMap₂ β :=
  map₂_eq_comp α β _ ((homotopyCategoryFunctor X Y).map_comp α β)

/-- `homotopyCategoryMap₂` sends identifications of `1`-morphisms to identifications. -/
lemma homotopyCategoryMap₂_eqToHom {f g : X ⟶ Y} (p : f = g) :
    homotopyCategoryMap₂ (eqToHom p) =
      eqToHom (congrArg (fun h ↦ hoFunctor.map (InducedCategory.Hom.hom h)) p) :=
  map₂_eq_eqToHom _ p (eqToHom_map (homotopyCategoryFunctor X Y) p)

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
  StrictPseudofunctor.mk'
    { obj X := hoFunctor.obj X.obj
      map f := hoFunctor.map f.hom
      map₂ := homotopyCategoryMap₂
      map₂_id := homotopyCategoryMap₂_id
      map₂_comp := homotopyCategoryMap₂_comp
      map_id X := hoFunctor.map_id X.obj
      map_comp f g := hoFunctor.map_comp f.hom g.hom
      map₂_whisker_left f _ _ α := homotopyCategoryMap₂_whiskerLeft f α
      map₂_whisker_right α g := homotopyCategoryMap₂_whiskerRight α g
      map₂_left_unitor f := (homotopyCategoryMap₂_eqToHom (Category.id_comp f)).trans
        (by ext x; simp [Cat.Hom₂.eqToHom_toNatTrans]; rfl)
      map₂_right_unitor f := (homotopyCategoryMap₂_eqToHom (Category.comp_id f)).trans
        (by ext x; simp [Cat.Hom₂.eqToHom_toNatTrans]; rfl)
      map₂_associator f g h := (homotopyCategoryMap₂_eqToHom (Category.assoc f g h)).trans
        (by ext x; simp [Cat.Hom₂.eqToHom_toNatTrans]; rfl) }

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
