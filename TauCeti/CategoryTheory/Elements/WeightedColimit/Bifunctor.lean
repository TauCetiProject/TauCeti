/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Elements.WeightedColimit.BaseChange
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Weighted colimits as a bifunctor

For a weight `W : C ⥤ Type w` and a presheaf `P : Cᵒᵖ ⥤ A`, the `W`-weighted colimit of `P` is the
colimit of `P` over the opposite of the category of elements of `W`. This file assembles these
colimits into a bifunctor `(C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ A` of the weight and the presheaf, dual to
Mathlib's `CategoryTheory.Limits.weightedLim`, and proves its basic properties.

The proof of cocontinuity in the presheaf follows the dual of Mathlib's
`Functor.weightedLimObj.preservesLimit` in
`Mathlib.CategoryTheory.Limits.Weighted.PreservesLimit`. Here only pointwise colimits are assumed.

For `C = Bᵒᵖ`, and with presheaves on `Bᵒᵖ` read as diagrams `X : B ⥤ A`, this is the bifunctor
sending `W : Bᵒᵖ ⥤ Type w` and `X` to the weighted colimit `W ∗_B X`.

## Main definitions

* `CategoryTheory.Functor.weightedColimObj`: the colimit functor for a single weight.
* `TauCeti.weightedColim`: the weighted colimit bifunctor. Its value on maps
  is `CategoryTheory.Functor.Elements.mapWeightedColimit` along the identity functor.
* `CategoryTheory.Functor.weightedColimFlipObjIso`: for a fixed presheaf it is
  `CategoryTheory.Functor.Elements.colimitWithWeight`.
* `TauCeti.coyonedaCompWeightedColimIso`: the co-Yoneda isomorphism, natural
  in the representing object and in the presheaf.
* `TauCeti.weightedColimObjConstIso`: the colimit weighted by the constant
  weight at a point is the colimit.
* `CategoryTheory.Functor.isColimitMapCoconeWeightedColimObj`: weighted colimits are
  cocontinuous in the presheaf.
* `CategoryTheory.Functor.weightedColimObjAdjunction`: the colimit weighted by `W` is left
  adjoint to the functor sending `M` to the presheaf of powers `c ↦ ∏ᶜ fun _ : W.obj c ↦ M`.
* `TauCeti.weightedColimIsoCoend`: the weighted colimit is the coend of the
  copowers `∐ fun _ : W.obj c' ↦ P.obj (op c)`, naturally in the weight and the presheaf.

The constructions of `powerPresheaf` and `weightedColimObjAdjunction` generalize Mathlib's
`CategoryTheory.GrothendieckTopology.Point.skyscraperPresheafFunctor` and
`skyscraperPresheafAdjunction` in `Mathlib/CategoryTheory/Sites/Point/Skyscraper.lean`.
The hom-set equivalence and its component formulas adapt the same argument. The presheaf
fibre `Φ.presheafFiber` is the weighted colimit for `W = Φ.fiber`.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Definitions 2.6 and 2.7,
  Example 2.9.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Functor CategoryTheory.Functor.Elements Limits Opposite

universe w v

variable {C : Type*} [Category* C] {A : Type*} [Category* A]

section Bifunctor

/-- Colimits for a fixed weight, functorial in the presheaf. Only the colimits for this
weight are required. -/
@[expose, implicit_reducible, simps]
def _root_.CategoryTheory.Functor.weightedColimObj (W : C ⥤ Type w)
    [∀ P : Cᵒᵖ ⥤ A, HasColimit ((π W).op ⋙ P)] :
    (Cᵒᵖ ⥤ A) ⥤ A where
  obj P := colimit ((π W).op ⋙ P)
  map {P Q} φ := mapWeightedColimit (P := P) (Q := Q) (𝟭 C) (𝟙 W) φ
  map_id _ := mapWeightedColimit_id
  map_comp φ ψ := by
    simpa only [Category.id_comp] using
      (NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id (𝟙 W) (𝟙 W) φ ψ).symm

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]

variable (C A) in
/-- The weighted colimit bifunctor. Its value at a weight `W` and a presheaf `P` is the colimit of
`P` over the opposite of the category of elements of `W`, and it acts on maps of weights and of
presheaves by `mapWeightedColimit` along the identity functor. -/
@[expose, implicit_reducible, simps obj map_app]
def weightedColim : (C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ A where
  obj W := weightedColimObj (A := A) W
  map {W V} α :=
    { app P := mapWeightedColimit (W := W) (V := V) (𝟭 C) α (𝟙 P)
      naturality P Q φ := by
        simp only [weightedColimObj_map]
        simpa only [Category.id_comp, Category.comp_id] using
          (NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id (𝟙 W) α φ (𝟙 Q)).trans
            (by simpa only [Category.id_comp, Category.comp_id] using
              (NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id α (𝟙 V) (𝟙 P) φ).symm) }
  map_id W := by
    ext P : 2
    exact mapWeightedColimit_id
  map_comp α β := by
    ext P : 2
    rw [NatTrans.comp_app]
    simpa only [Category.id_comp] using
      (NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id α β (𝟙 P) (𝟙 P)).symm

/-- On a map of weights and a map of presheaves together, the weighted colimit bifunctor is
`mapWeightedColimit` along the identity functor. -/
theorem _root_.CategoryTheory.NatTrans.uncurry_weightedColim_map
    {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A} (α : W ⟶ V) (φ : P ⟶ Q) :
    (uncurry.obj (weightedColim C A)).map (X := (W, P)) (Y := (V, Q)) (α, φ) =
      mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ := by
  -- Uncurrying first maps the weight and then the presheaf.
  refine (NatTrans.mapWeightedColimit_id_comp_mapWeightedColimit_id α (𝟙 V) (𝟙 P) φ).trans ?_
  rw [Category.comp_id, Category.id_comp]

/-- For a fixed presheaf `P`, the weighted colimit bifunctor is the functor
`colimitWithWeight P` of the weight. -/
def _root_.CategoryTheory.Functor.weightedColimFlipObjIso (P : Cᵒᵖ ⥤ A) :
    (weightedColim.{w} C A).flip.obj P ≅ colimitWithWeight P :=
  NatIso.ofComponents (fun W ↦ Iso.refl (colimit ((π W).op ⋙ P))) fun {W V} α ↦ by
    apply colimit.hom_ext
    intro a
    -- The components are identities. Both maps take the summand at a to that at α(a).
    change colimit.ι _ a ≫
      mapWeightedColimit (W := W) (V := V) (P := P) (Q := P) (𝟭 C) α (𝟙 P) ≫ 𝟙 _ =
        colimit.ι _ a ≫ 𝟙 _ ≫ (colimitWithWeight P).map α
    rw [Category.comp_id, Category.id_comp]
    exact ((NatTrans.ι_mapWeightedColimit_id α (𝟙 P) a).trans (Category.id_comp _)).trans
      (ι_colimitWithWeight_map P α a).symm

/-- The comparison with `colimitWithWeight` is the identity on each weighted colimit. -/
@[simp]
theorem _root_.CategoryTheory.Functor.weightedColimFlipObjIso_hom_app
    (P : Cᵒᵖ ⥤ A) (W : C ⥤ Type w) :
    (weightedColimFlipObjIso P).hom.app W = 𝟙 (colimit ((π W).op ⋙ P)) := (rfl)

/-- The inverse comparison with `colimitWithWeight` is the identity on each weighted colimit. -/
@[simp]
theorem _root_.CategoryTheory.Functor.weightedColimFlipObjIso_inv_app
    (P : Cᵒᵖ ⥤ A) (W : C ⥤ Type w) :
    (weightedColimFlipObjIso P).inv.app W = 𝟙 (colimit ((π W).op ⋙ P)) := (rfl)

end Bifunctor

section Coyoneda

variable {C : Type*} [Category.{v} C] {A : Type*} [Category* A] (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ)

/-- The colimit of `P` weighted by `Hom(c, -)` is the value of `P` at `c`. -/
def _root_.CategoryTheory.Functor.weightedColimitCoyonedaIso :
    colimit ((π (coyoneda.obj c)).op ⋙ P) ≅ P.obj c :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (terminalOpOfInitial (isInitialCoyonedaObj c.unop))
      ((π (coyoneda.obj c)).op ⋙ P))

/-- The co-Yoneda isomorphism is the restriction map of the presheaf on each element of the
representable weight. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Functor.ι_weightedColimitCoyonedaIso_hom
    (a : (coyoneda.obj c).Elementsᵒᵖ) :
    colimit.ι ((π (coyoneda.obj c)).op ⋙ P) a ≫ (weightedColimitCoyonedaIso P c).hom =
      P.map (Quiver.Hom.op (X := c.unop) (Y := a.unop.obj) a.unop.val) := by
  refine (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _).trans ?_
  -- The terminal cocone leg applies P to the opposite of the initial arrow to a.unop.
  exact congrArg (fun f ↦ P.map (Quiver.Hom.op f)) (isInitialCoyonedaObj_to_hom c.unop a.unop)

/-- The inverse includes the summand indexed by the identity. -/
@[simp]
theorem _root_.CategoryTheory.Functor.weightedColimitCoyonedaIso_inv :
    (weightedColimitCoyonedaIso P c).inv =
      colimit.ι ((π (coyoneda.obj c)).op ⋙ P) (op ((coyoneda.obj c).elementsMk c.unop (𝟙 _))) := by
  rw [← cancel_mono (weightedColimitCoyonedaIso P c).hom, Iso.inv_hom_id,
    ι_weightedColimitCoyonedaIso_hom]
  -- The opposite of the identity on c.unop is definitionally the identity on c.
  exact (P.map_id c).symm

variable [∀ (W : C ⥤ Type v) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]

variable (C A) in
/-- The co-Yoneda isomorphism: the colimit of `P` weighted by `Hom(c, -)` is `P.obj c`, naturally
in `c` and `P`. -/
def coyonedaCompWeightedColimIso :
    coyoneda ⋙ weightedColim C A ≅ evaluation Cᵒᵖ A :=
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents (fun P ↦ weightedColimitCoyonedaIso P c) fun φ ↦ by
      apply colimit.hom_ext
      intro a
      simp)
    fun f ↦ by
      ext P : 2
      apply colimit.hom_ext
      intro a
      simp

/-- The co-Yoneda isomorphism has components `weightedColimitCoyonedaIso`. -/
@[simp]
theorem _root_.CategoryTheory.Functor.coyonedaCompWeightedColimIso_hom_app_app :
    ((coyonedaCompWeightedColimIso C A).hom.app c).app P =
      (weightedColimitCoyonedaIso P c).hom := (rfl)

/-- The components of the inverse co-Yoneda isomorphism are the inverses of
`weightedColimitCoyonedaIso`. -/
@[simp]
theorem _root_.CategoryTheory.Functor.coyonedaCompWeightedColimIso_inv_app_app :
    ((coyonedaCompWeightedColimIso C A).inv.app c).app P =
      (weightedColimitCoyonedaIso P c).inv := (rfl)

end Coyoneda

section Const


variable [HasColimitsOfShape Cᵒᵖ A]

variable (C A) in
/-- The colimit weighted by the constant weight at a point is the colimit, naturally in the
presheaf. -/
def weightedColimObjConstIso :
    weightedColimObj (A := A) ((Functor.const C).obj PUnit.{w + 1}) ≅ colim :=
  NatIso.ofComponents
    (fun P ↦ Final.colimitIso (π ((Functor.const C).obj PUnit.{w + 1})).op P) fun {P Q} φ ↦ by
      apply colimit.hom_ext
      intro a
      simp

/-- The comparison of the colimit weighted by a point with the colimit matches the inclusions. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Functor.ι_weightedColimObjConstIso_hom_app (P : Cᵒᵖ ⥤ A)
    (a : ((Functor.const C).obj PUnit.{w + 1}).Elementsᵒᵖ) :
    colimit.ι ((π ((Functor.const C).obj PUnit.{w + 1})).op ⋙ P) a ≫
        (weightedColimObjConstIso C A).hom.app P =
      colimit.ι P (op a.unop.obj) :=
  Final.ι_colimitIso_hom _ P a

/-- The inverse includes each summand with the unique element of the constant weight. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Functor.ι_weightedColimObjConstIso_inv_app (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ) :
    colimit.ι P c ≫ (weightedColimObjConstIso C A).inv.app P =
      colimit.ι ((π ((Functor.const C).obj PUnit.{w + 1})).op ⋙ P)
        (op (((Functor.const C).obj PUnit.{w + 1}).elementsMk c.unop PUnit.unit)) := by
  rw [← cancel_mono ((weightedColimObjConstIso C A).hom.app P), Category.assoc,
    Iso.inv_hom_id_app, ι_weightedColimObjConstIso_hom_app]
  exact Category.comp_id (colimit.ι P c)

end Const

section Preservation


variable {J : Type*} [Category* J] {X : J ⥤ Cᵒᵖ ⥤ A} (W : C ⥤ Type w)
  [∀ P : Cᵒᵖ ⥤ A, HasColimit ((π W).op ⋙ P)] (t : Cocone X)
variable (ht : ∀ c : Cᵒᵖ, IsColimit (((evaluation Cᵒᵖ A).obj c).mapCocone t))

/-- The cocone on the values at `c` induced by an element of the weight at `c` and a cocone on
weighted colimits. -/
private def evaluationCocone (s : Cocone (X ⋙ weightedColimObj (A := A) W)) (c : C) (x : W.obj c) :
    Cocone (X ⋙ (evaluation Cᵒᵖ A).obj (op c)) where
  pt := s.pt
  ι.app j := colimit.ι ((π W).op ⋙ X.obj j) (op (W.elementsMk c x)) ≫ s.ι.app j
  ι.naturality i j f := by
    -- Evaluation sends X.map f to its component at op c. The identity of W fixes x.
    -- The map of the weighted diagram in s.w is mapWeightedColimit by definition.
    refine (NatTrans.ι_mapWeightedColimit_id_assoc (𝟙 W) (X.map f) (op (W.elementsMk c x))
      (s.ι.app j)).symm.trans ?_
    exact (congrArg (_ ≫ ·) (s.w f)).trans (Category.comp_id _).symm

private theorem map_comp_desc_evaluationCocone (s : Cocone (X ⋙ weightedColimObj (A := A) W))
    {c d : C} (g : c ⟶ d) (x : W.obj c) :
    t.pt.map g.op ≫ (ht (op c)).desc (evaluationCocone W s c x) =
      (ht (op d)).desc (evaluationCocone W s d (W.map g x)) := by
  refine (ht (op d)).hom_ext fun j ↦ ?_
  -- The legs of the cocone mapped by evaluation at op d are (t.ι.app j).app (op d).
  -- At op c the same identification lets us apply the universal property after naturality.
  refine Eq.trans ?_ ((ht (op d)).fac (evaluationCocone W s d _) j).symm
  refine ((t.ι.app j).naturality_assoc g.op _).symm.trans ?_
  refine (congrArg (_ ≫ ·) ((ht (op c)).fac (evaluationCocone W s c x) j)).trans ?_
  exact map_comp_ι_weightedColimit_assoc W (X.obj j) g x (s.ι.app j)

/-- The colimit weighted by a fixed weight sends pointwise colimits of presheaves to colimits. The
analogous statement in the weight is `isColimitMapCoconeColimitWithWeight`. -/
def _root_.CategoryTheory.Functor.isColimitMapCoconeWeightedColimObj :
    IsColimit ((weightedColimObj (A := A) W).mapCocone t) where
  desc s := weightedColimitDesc (fun c x ↦ (ht (op c)).desc (evaluationCocone W s c x))
    fun _ _ g x ↦ map_comp_desc_evaluationCocone W t ht s g x
  fac s j := by
    apply colimit.hom_ext
    intro a
    -- The mapped cocone leg acts by the identity on the weight, fixing the element a.
    simp only [Functor.mapCocone_ι_app, weightedColimObj_map]
    refine (NatTrans.ι_mapWeightedColimit_id_assoc (𝟙 W) (t.ι.app j) a _).trans ?_
    refine (congrArg (_ ≫ ·) (ι_weightedColimitDesc _ _ _)).trans ?_
    exact (ht (op a.unop.obj)).fac (evaluationCocone W s _ _) j
  uniq s m hm := by
    apply colimit.hom_ext (F := (π W).op ⋙ t.pt)
    intro a
    refine Eq.trans ?_ (ι_weightedColimitDesc _ _ a).symm
    refine (ht (op a.unop.obj)).uniq (evaluationCocone W s _ _) _ fun j ↦ ?_
    -- Evaluating the j-th cocone leg gives (t.ι.app j).app (op a.unop.obj).
    -- The identity transformation on W preserves a.unop.val.
    simp only [Functor.mapCocone_ι_app, weightedColimObj_map] at hm
    refine (NatTrans.ι_mapWeightedColimit_id_assoc (𝟙 W) (t.ι.app j) a m).symm.trans ?_
    exact congrArg (colimit.ι ((π W).op ⋙ X.obj j) a ≫ ·) (hm j)

/-- Weighted colimits are cocontinuous in the presheaf. -/
instance [HasColimitsOfShape J A] : PreservesColimitsOfShape J (weightedColimObj (A := A) W) where
  preservesColimit := ⟨fun ht ↦
    ⟨isColimitMapCoconeWeightedColimObj W _ fun c ↦
      isColimitOfPreserves ((evaluation Cᵒᵖ A).obj c) ht⟩⟩

end Preservation

/-- Evaluating the bifunctor at a weight preserves colimits in the presheaf variable. -/
instance {J : Type*} [Category* J] [HasColimitsOfShape J A]
    [∀ (V : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π V).op ⋙ P)] (W : C ⥤ Type w) :
    PreservesColimitsOfShape J ((weightedColim C A).obj W) :=
  inferInstanceAs (PreservesColimitsOfShape J (weightedColimObj (A := A) W))

section Adjunction

variable [HasProducts.{w} A]

variable (A) in
/-- For a weight `W`, the functor sending an object `M` to the presheaf `c ↦ ∏ᶜ fun _ : W.obj c ↦ M`
of powers of `M` by the values of the weight. -/
@[expose]
def powerPresheaf (W : C ⥤ Type w) : A ⥤ Cᵒᵖ ⥤ A :=
  (W.op ⋙ piConst.flip).flip

-- Only the proofs here need implicit unfolding when simplifying dependent map formulas.
attribute [local implicit_reducible] powerPresheaf

/-- The values of the presheaf of powers are the powers by the values of the weight. -/
@[simp]
theorem _root_.CategoryTheory.Functor.powerPresheaf_obj_obj (W : C ⥤ Type w) (M : A) (c : Cᵒᵖ) :
    ((powerPresheaf A W).obj M).obj c = ∏ᶜ fun _ : W.obj c.unop ↦ M := (rfl)

/-- The presheaf of powers restricts by reindexing along the maps of the weight. -/
@[simp]
theorem _root_.CategoryTheory.Functor.powerPresheaf_obj_map
    (W : C ⥤ Type w) (M : A) {c d : Cᵒᵖ} (g : c ⟶ d) :
    ((powerPresheaf A W).obj M).map g = Pi.map' (W.map g.unop) fun _ ↦ 𝟙 M := (rfl)

/-- The presheaf of powers acts on a morphism factorwise. -/
@[simp]
theorem _root_.CategoryTheory.Functor.powerPresheaf_map_app
    (W : C ⥤ Type w) {M N : A} (f : M ⟶ N) (c : Cᵒᵖ) :
    ((powerPresheaf A W).map f).app c = Limits.Pi.map fun _ : W.obj c.unop ↦ f := (rfl)

/-- Maps out of the weighted colimit of `P` correspond to maps from `P` to the presheaf of
powers. -/
private def weightedColimitHomEquiv (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) [HasColimit ((π W).op ⋙ P)]
    (M : A) : (colimit ((π W).op ⋙ P) ⟶ M) ≃ (P ⟶ (powerPresheaf A W).obj M) where
  toFun f :=
    { app c := Pi.lift fun x : W.obj c.unop ↦
        colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c.unop x)) ≫ f
      naturality c d g := Pi.hom_ext _ _ fun x ↦ by
        simpa using map_comp_ι_weightedColimit_assoc W P g.unop x f }
  invFun g := weightedColimitDesc (fun c x ↦ g.app (op c) ≫ Pi.π (fun _ : W.obj c ↦ M) x)
    fun _ _ h x ↦ by simp
  left_inv f := by
    apply colimit.hom_ext
    intro a
    simp
  right_inv g := by
    ext c : 2
    refine Pi.hom_ext _ _ fun x ↦ ?_
    simp

variable (W : C ⥤ Type w) [∀ P : Cᵒᵖ ⥤ A, HasColimit ((π W).op ⋙ P)]

/-- The colimit weighted by `W` is left adjoint to the functor sending `M` to the presheaf of powers
of `M` by the values of `W`. -/
def _root_.CategoryTheory.Functor.weightedColimObjAdjunction :
    weightedColimObj (A := A) W ⊣ powerPresheaf A W :=
  Adjunction.mkOfHomEquiv
    { homEquiv P M := weightedColimitHomEquiv W P M
      homEquiv_naturality_left_symm f g := by
        apply colimit.hom_ext
        intro a
        simp [weightedColimitHomEquiv]
      homEquiv_naturality_right f g := by
        ext c : 2
        refine Pi.hom_ext _ _ fun x ↦ ?_
        simp [weightedColimitHomEquiv] }

-- Both adjunct formulas are explicit rewrites. The weighted colimit object already simplifies
-- inside the dependent type of homEquiv, so neither left side is in simp normal form.
/-- The adjunct of a map out of the weighted colimit has as its factor at `x : W.obj c` the
restriction of that map along the inclusion at `x`. -/
@[reassoc]
theorem _root_.CategoryTheory.Functor.weightedColimObjAdjunction_homEquiv_app_π
    {P : Cᵒᵖ ⥤ A} {M : A}
    (f : colimit ((π W).op ⋙ P) ⟶ M) (c : Cᵒᵖ) (x : W.obj c.unop) :
    ((weightedColimObjAdjunction W).homEquiv P M f).app c ≫ Pi.π (fun _ : W.obj c.unop ↦ M) x =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c.unop x)) ≫ f := by
  simp [weightedColimObjAdjunction, weightedColimitHomEquiv]

/-- The inverse adjunct restricts to the corresponding projection at each element. -/
@[reassoc]
theorem _root_.CategoryTheory.Functor.ι_weightedColimObjAdjunction_homEquiv_symm
    {P : Cᵒᵖ ⥤ A} {M : A}
    (g : P ⟶ (powerPresheaf A W).obj M) (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ ((weightedColimObjAdjunction W).homEquiv P M).symm g =
      g.app (op a.unop.obj) ≫ Pi.π (fun _ : W.obj a.unop.obj ↦ M) a.unop.val := by
  simp [weightedColimObjAdjunction, weightedColimitHomEquiv]

end Adjunction

section Coend

variable [HasCoproducts.{w} A]

variable (C A) in
/-- The functor sending a weight `W` and a presheaf `P` to the bifunctor
`(c, c') ↦ ∐ fun _ : W.obj c' ↦ P.obj c` of copowers. -/
@[expose]
def copowerBifunctor : (C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ C ⥤ A :=
  whiskeringLeft C (Type w) A ⋙ whiskeringRight A (Type w ⥤ A) (C ⥤ A) ⋙
    (evaluation _ _).obj sigmaConst ⋙ whiskeringRight Cᵒᵖ A (C ⥤ A)

-- Only the proofs here need implicit unfolding when simplifying dependent map formulas.
attribute [local implicit_reducible] copowerBifunctor

/-- The values of the bifunctor of copowers. -/
@[simp]
theorem _root_.CategoryTheory.Functor.copowerBifunctor_obj_obj_obj_obj
    (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ) (c' : C) :
    ((((copowerBifunctor C A).obj W).obj P).obj c).obj c' = ∐ fun _ : W.obj c' ↦ P.obj c := (rfl)

/-- The bifunctor of copowers acts in its covariant variable by reindexing along the weight. -/
@[simp]
theorem _root_.CategoryTheory.Functor.copowerBifunctor_obj_obj_obj_map
    (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ) {d d' : C}
    (g : d ⟶ d') :
    ((((copowerBifunctor C A).obj W).obj P).obj c).map g =
      Sigma.map' (W.map g) fun _ ↦ 𝟙 (P.obj c) := (rfl)

/-- The bifunctor of copowers acts in its contravariant variable by the restriction maps of the
presheaf on each summand. -/
@[simp]
theorem _root_.CategoryTheory.Functor.copowerBifunctor_obj_obj_map_app
    (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) {c c' : Cᵒᵖ}
    (g : c ⟶ c') (d : C) :
    ((((copowerBifunctor C A).obj W).obj P).map g).app d =
      Limits.Sigma.map fun _ : W.obj d ↦ P.map g := (rfl)

/-- The bifunctor of copowers acts on maps of presheaves summandwise. -/
@[simp]
theorem _root_.CategoryTheory.Functor.copowerBifunctor_obj_map_app_app
    (W : C ⥤ Type w) {P Q : Cᵒᵖ ⥤ A} (φ : P ⟶ Q) (c : Cᵒᵖ)
    (d : C) :
    ((((copowerBifunctor C A).obj W).map φ).app c).app d =
      Limits.Sigma.map fun _ : W.obj d ↦ φ.app c := (rfl)

/-- The bifunctor of copowers acts on maps of weights by reindexing. -/
@[simp]
theorem _root_.CategoryTheory.NatTrans.copowerBifunctor_map_app_app_app
    {W V : C ⥤ Type w} (α : W ⟶ V) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ)
    (d : C) :
    ((((copowerBifunctor C A).map α).app P).app c).app d =
      Sigma.map' (α.app d) fun _ ↦ 𝟙 (P.obj c) := (rfl)

section

variable (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) [HasColimit ((π W).op ⋙ P)]

/-- The weighted colimit as a cowedge on the bifunctor of copowers. -/
private def weightedCowedge : Cowedge (((copowerBifunctor C A).obj W).obj P) :=
  Cowedge.mk (colimit ((π W).op ⋙ P))
    (fun c ↦ Sigma.desc fun x : W.obj c ↦ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)))
    fun c d g ↦ Sigma.hom_ext _ _ fun x ↦ by
      simp

@[simp]
private lemma ι_weightedCowedge_π (c : C) (x : W.obj c) :
    Sigma.ι (fun _ : W.obj c ↦ P.obj (op c)) x ≫ (weightedCowedge W P).π c =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)) := by
  -- The leg at c is the coproduct descent of the inclusions indexed by W.obj c.
  exact Sigma.ι_comp_desc _ x

private lemma ι_weightedCowedge_π_assoc (c : C) (x : W.obj c)
    {Z : A} (m : colimit ((π W).op ⋙ P) ⟶ Z) :
    Sigma.ι (fun _ : W.obj c ↦ P.obj (op c)) x ≫ (weightedCowedge W P).π c ≫ m =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)) ≫ m := by
  -- The point of weightedCowedge is the colimit over the category of elements.
  exact (Category.assoc (Sigma.ι (fun _ : W.obj c ↦ P.obj (op c)) x)
    ((weightedCowedge W P).π c) m).symm.trans (congrArg (· ≫ m) (ι_weightedCowedge_π W P c x))

/-- The weighted colimit is a coend of the bifunctor of copowers. -/
private def isColimitWeightedCowedge : IsColimit (weightedCowedge W P) :=
  Multicofork.IsColimit.mk _
    (fun s ↦ weightedColimitDesc (fun c x ↦ Sigma.ι (fun _ : W.obj c ↦ P.obj (op c)) x ≫ s.π c)
      fun c d g x ↦ by
        have h := Sigma.ι (fun _ : W.obj c ↦ P.obj (op d)) x ≫= Cowedge.condition s g
        simp only [copowerBifunctor_obj_obj_map_app, copowerBifunctor_obj_obj_obj_map] at h
        -- The copower at (op d, c) is the coproduct of copies of P.obj (op d)
        -- indexed by W.obj c. Its two structure maps are Sigma.map and Sigma.map'.
        refine (Limits.Sigma.ι_map_assoc (fun _ : W.obj c ↦ P.map g.op) x (s.π c)).symm.trans ?_
        refine h.trans ?_
        exact (Sigma.ι_comp_map'_assoc (W.map g) (fun _ ↦ 𝟙 (P.obj (op d))) x (s.π d)).trans
          (Category.id_comp _))
    (fun s c ↦ Sigma.hom_ext _ _ fun x ↦
      (ι_weightedCowedge_π_assoc W P c x _).trans
        (ι_weightedColimitDesc _ _ (op (W.elementsMk c x))))
    fun s m hm ↦ colimit.hom_ext (F := (π W).op ⋙ P) fun a ↦ by
      refine Eq.trans ?_ (ι_weightedColimitDesc _ _ a).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (hm a.unop.obj))
      exact (ι_weightedCowedge_π_assoc W P a.unop.obj a.unop.val m).symm

/-- The coend of the bifunctor of copowers exists as soon as the weighted colimit does. -/
instance : HasCoend (((copowerBifunctor C A).obj W).obj P) :=
  ⟨_, isColimitWeightedCowedge W P⟩

/-- The colimit of `P` weighted by `W` is the coend of `(c, c') ↦ ∐ fun _ : W.obj c' ↦ P.obj c`. -/
def _root_.CategoryTheory.Functor.weightedColimitIsoCoend :
    colimit ((π W).op ⋙ P) ≅ coend (((copowerBifunctor C A).obj W).obj P) :=
  (isColimitWeightedCowedge W P).coconePointUniqueUpToIso (colimit.isColimit _)

/-- The comparison with the coend sends the inclusion at `x : W.obj c` to the inclusion of the
summand at `x` in the copower at `c`. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Functor.ι_weightedColimitIsoCoend_hom (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ (weightedColimitIsoCoend W P).hom =
      Sigma.ι (fun _ : W.obj a.unop.obj ↦ P.obj (op a.unop.obj)) a.unop.val ≫
        coend.ι (((copowerBifunctor C A).obj W).obj P) a.unop.obj := by
  have h := (isColimitWeightedCowedge W P).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) (.right a.unop.obj)
  -- The right leg of the multicofork is the cowedge component at a.unop.obj.
  refine Eq.trans ?_ (congrArg (Sigma.ι (fun _ : W.obj a.unop.obj ↦
    P.obj (op a.unop.obj)) a.unop.val ≫ ·) h)
  exact (ι_weightedCowedge_π_assoc W P a.unop.obj a.unop.val _).symm

/-- The inverse takes the copower at each object to the inclusions indexed by its elements. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Functor.ι_weightedColimitIsoCoend_inv (c : C) :
    coend.ι (((copowerBifunctor C A).obj W).obj P) c ≫ (weightedColimitIsoCoend W P).inv =
      Sigma.desc fun x : W.obj c ↦ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)) :=
  -- The right leg at c of weightedCowedge is the coproduct descent Sigma.desc above.
  (isColimitWeightedCowedge W P).comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit _) (.right c)

/-- The comparison with the coend is natural in the weight and the presheaf. -/
@[reassoc]
theorem _root_.CategoryTheory.NatTrans.mapWeightedColimit_comp_weightedColimitIsoCoend_hom
    {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A}
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] (α : W ⟶ V) (φ : P ⟶ Q) :
    mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ ≫
        (weightedColimitIsoCoend V Q).hom =
      (weightedColimitIsoCoend W P).hom ≫ coend.map
        (((copowerBifunctor C A).obj W).map φ ≫ ((copowerBifunctor C A).map α).app Q) := by
  apply colimit.hom_ext
  intro a
  simp

end

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]
variable [∀ F : Cᵒᵖ ⥤ C ⥤ A, HasCoend F]

variable (C A) in
/-- The weighted colimit bifunctor is the coend of the bifunctor of copowers, naturally in the
weight and the presheaf. -/
def weightedColimIsoCoend :
    weightedColim.{w} C A ≅
      copowerBifunctor C A ⋙ (whiskeringRight _ _ _).obj (coendFunctor C A) :=
  NatIso.ofComponents
    (fun W ↦ NatIso.ofComponents (fun P ↦ weightedColimitIsoCoend W P) fun φ ↦ by
      refine (NatTrans.mapWeightedColimit_comp_weightedColimitIsoCoend_hom (𝟙 W) φ).trans ?_
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
      -- Whiskering evaluates the transformation at P and coendFunctor maps it by coend.map.
      rfl)
    fun α ↦ by
      ext P : 2
      refine (NatTrans.mapWeightedColimit_comp_weightedColimitIsoCoend_hom α (𝟙 P)).trans ?_
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      -- Whiskering evaluates the transformation at P and coendFunctor maps it by coend.map.
      rfl

/-- The hom component of the natural coend comparison at a weight and a presheaf. -/
@[simp]
theorem _root_.CategoryTheory.Functor.weightedColimIsoCoend_hom_app_app
    (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) :
    ((weightedColimIsoCoend C A).hom.app W).app P = (weightedColimitIsoCoend W P).hom := (rfl)

/-- The inv component of the natural coend comparison at a weight and a presheaf. -/
@[simp]
theorem _root_.CategoryTheory.Functor.weightedColimIsoCoend_inv_app_app
    (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) :
    ((weightedColimIsoCoend C A).inv.app W).app P = (weightedColimitIsoCoend W P).inv := (rfl)

end Coend

end TauCeti
