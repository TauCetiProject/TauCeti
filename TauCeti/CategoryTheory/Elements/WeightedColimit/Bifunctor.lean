/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Elements.WeightedColimit.BaseChange
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Basic
import Mathlib.CategoryTheory.Limits.Final

/-!
# Weighted colimits as a bifunctor

For a weight `W : C ⥤ Type w` and a presheaf `P : Cᵒᵖ ⥤ A`, the `W`-weighted colimit of `P` is the
colimit of `P` over the opposite of the category of elements of `W`. This file assembles these
colimits into a bifunctor `(C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ A` of the weight and the presheaf, dual to
Mathlib's `CategoryTheory.Limits.weightedLim`, and proves its basic properties.

For `C = Bᵒᵖ`, and with presheaves on `Bᵒᵖ` read as diagrams `X : B ⥤ A`, this is the bifunctor
sending `W : Bᵒᵖ ⥤ Type w` and `X` to the weighted colimit `W ∗_B X`.

## Main definitions

* `CategoryTheory.Functor.Elements.weightedColim`: the weighted colimit bifunctor. Its value on maps
  is `CategoryTheory.Functor.Elements.mapWeightedColimit` along the identity functor.
* `CategoryTheory.Functor.Elements.weightedColimFlipObjIso`: for a fixed presheaf it is
  `CategoryTheory.Functor.Elements.colimitWithWeight`.
* `CategoryTheory.Functor.Elements.coyonedaCompWeightedColimIso`: the co-Yoneda isomorphism, natural
  in the representing object and in the presheaf.
* `CategoryTheory.Functor.Elements.weightedColimObjConstIso`: the colimit weighted by the constant
  weight at a point is the colimit.
* `CategoryTheory.Functor.Elements.isColimitMapCoconeWeightedColimObj`: weighted colimits are
  cocontinuous in the presheaf.
* `CategoryTheory.Functor.Elements.weightedColimObjAdjunction`: the colimit weighted by `W` is left
  adjoint to the functor sending `M` to the presheaf of powers `c ↦ ∏ᶜ fun _ : W.obj c ↦ M`.
* `CategoryTheory.Functor.Elements.weightedColimIsoCoend`: the weighted colimit is the coend of the
  copowers `∐ fun _ : W.obj c' ↦ P.obj (op c)`, naturally in the weight and the presheaf.

## References

* E. Riehl, [*Inductive presentations of generalized Reedy
  categories*](https://emilyriehl.github.io/files/generalized-reedy.pdf), Definitions 2.6 and 2.7,
  Example 2.9.
-/

public noncomputable section

namespace CategoryTheory.Functor.Elements

open Limits Opposite

universe w v

variable {C : Type*} [Category* C] {A : Type*} [Category* A]

/-- Along the identity functor, the weighted colimit map sends the inclusion at an element `x` of
the weight to the map of presheaves followed by the inclusion at the image of `x`. -/
@[reassoc (attr := simp)]
theorem ι_mapWeightedColimit_id {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A}
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] (α : W ⟶ V) (φ : P ⟶ Q)
    (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫
        mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ =
      φ.app (op a.unop.obj) ≫
        colimit.ι ((π V).op ⋙ Q) (op (V.elementsMk a.unop.obj (α.app a.unop.obj a.unop.val))) :=
  ι_mapWeightedColimit (𝟭 C) α φ a

section Desc

variable {W : C ⥤ Type w} {P : Cᵒᵖ ⥤ A} [HasColimit ((π W).op ⋙ P)]

variable (W P) in
/-- The inclusions into a weighted colimit are compatible with the maps of the weight and the
restriction maps of the presheaf. -/
@[reassoc]
theorem map_comp_ι_weightedColimit {c d : C} (g : c ⟶ d) (x : W.obj c) :
    P.map g.op ≫ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)) =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk d (W.map g x))) :=
  colimit.w ((π W).op ⋙ P) (Quiver.Hom.op (homMk g rfl : W.elementsMk c x ⟶ W.elementsMk d _))

/-- A family of maps `P.obj (op c) ⟶ M` indexed by the elements of the weight and compatible with
its maps induces a map out of the weighted colimit. -/
def weightedColimitDesc {M : A} (f : ∀ c, W.obj c → (P.obj (op c) ⟶ M))
    (hf : ∀ ⦃c d : C⦄ (g : c ⟶ d) (x : W.obj c), P.map g.op ≫ f c x = f d (W.map g x)) :
    colimit ((π W).op ⋙ P) ⟶ M :=
  colimit.desc ((π W).op ⋙ P)
    { pt := M
      ι.app a := f a.unop.obj a.unop.val
      ι.naturality _ _ g := (hf g.unop.hom _).trans
        ((congrArg (f _) g.unop.map_val).trans (Category.comp_id _).symm) }

/-- The map induced by a compatible family restricts to the family along the inclusions. -/
@[reassoc (attr := simp)]
theorem ι_weightedColimitDesc {M : A} (f : ∀ c, W.obj c → (P.obj (op c) ⟶ M))
    (hf : ∀ ⦃c d : C⦄ (g : c ⟶ d) (x : W.obj c), P.map g.op ≫ f c x = f d (W.map g x))
    (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ weightedColimitDesc f hf = f a.unop.obj a.unop.val :=
  colimit.ι_desc _ _

end Desc

section Bifunctor

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]

variable (C A) in
/-- The weighted colimit bifunctor. Its value at a weight `W` and a presheaf `P` is the colimit of
`P` over the opposite of the category of elements of `W`, and it acts on maps of weights and of
presheaves by `mapWeightedColimit` along the identity functor. -/
@[expose, implicit_reducible, simps]
def weightedColim : (C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ A where
  obj W :=
    { obj P := colimit ((π W).op ⋙ P)
      map {P Q} φ := mapWeightedColimit (P := P) (Q := Q) (𝟭 C) (𝟙 W) φ
      map_id _ := mapWeightedColimit_id
      map_comp φ ψ := (mapWeightedColimit_comp (𝟭 C) (𝟭 C) (𝟙 W) (𝟙 W) φ ψ).symm }
  map {W V} α :=
    { app P := mapWeightedColimit (W := W) (V := V) (𝟭 C) α (𝟙 P)
      naturality P Q φ := by
        refine (mapWeightedColimit_comp (𝟭 C) (𝟭 C) (𝟙 W) α φ (𝟙 Q)).trans
          (Eq.trans ?_ (mapWeightedColimit_comp (𝟭 C) (𝟭 C) α (𝟙 V) (𝟙 P) φ).symm)
        congr 1
        cat_disch }
  map_id W := by
    ext P : 2
    exact mapWeightedColimit_id
  map_comp α β := by
    ext P : 2
    refine Eq.trans ?_ (mapWeightedColimit_comp (𝟭 C) (𝟭 C) α β (𝟙 P) (𝟙 P)).symm
    cat_disch

/-- On a map of weights and a map of presheaves together, the weighted colimit bifunctor is
`mapWeightedColimit` along the identity functor. -/
theorem uncurry_weightedColim_map {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A} (α : W ⟶ V) (φ : P ⟶ Q) :
    (uncurry.obj (weightedColim C A)).map (X := (W, P)) (Y := (V, Q)) (α, φ) =
      mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ := by
  refine (mapWeightedColimit_comp (𝟭 C) (𝟭 C) α (𝟙 V) (𝟙 P) φ).trans ?_
  congr 1
  cat_disch

/-- For a fixed presheaf `P`, the weighted colimit bifunctor is the functor
`colimitWithWeight P` of the weight. -/
def weightedColimFlipObjIso (P : Cᵒᵖ ⥤ A) :
    (weightedColim.{w} C A).flip.obj P ≅ colimitWithWeight P :=
  NatIso.ofComponents (fun W ↦ Iso.refl (colimit ((π W).op ⋙ P))) fun {W V} α ↦ by
    apply colimit.hom_ext
    intro a
    refine (congrArg (colimit.ι ((π W).op ⋙ P) a ≫ ·) (Category.comp_id _)).trans
      (Eq.trans ?_ (congrArg (colimit.ι ((π W).op ⋙ P) a ≫ ·) (Category.id_comp _)).symm)
    exact ((ι_mapWeightedColimit_id α (𝟙 P) a).trans (Category.id_comp _)).trans
      (ι_colimitWithWeight_map P α a).symm

/-- The comparison with `colimitWithWeight` is the identity on each weighted colimit. -/
@[simp]
theorem weightedColimFlipObjIso_hom_app (P : Cᵒᵖ ⥤ A) (W : C ⥤ Type w) :
    (weightedColimFlipObjIso P).hom.app W = 𝟙 (colimit ((π W).op ⋙ P)) := (rfl)

/-- The inverse comparison with `colimitWithWeight` is the identity on each weighted colimit. -/
@[simp]
theorem weightedColimFlipObjIso_inv_app (P : Cᵒᵖ ⥤ A) (W : C ⥤ Type w) :
    (weightedColimFlipObjIso P).inv.app W = 𝟙 (colimit ((π W).op ⋙ P)) := (rfl)

end Bifunctor

section Coyoneda

variable {C : Type*} [Category.{v} C] {A : Type*} [Category* A] (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ)

/-- The identity of `c` is initial in the category of elements of `Hom(c, -)`, so the colimit of `P`
weighted by `Hom(c, -)` exists. -/
instance : HasColimit ((π (coyoneda.obj c)).op ⋙ P) :=
  ⟨_, colimitOfDiagramTerminal (terminalOpOfInitial (isInitialCoyonedaObj c.unop)) _⟩

/-- The colimit of `P` weighted by `Hom(c, -)` is the value of `P` at `c`. -/
def colimitCoyonedaIso : colimit ((π (coyoneda.obj c)).op ⋙ P) ≅ P.obj c :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (terminalOpOfInitial (isInitialCoyonedaObj c.unop))
      ((π (coyoneda.obj c)).op ⋙ P))

/-- The co-Yoneda isomorphism is the restriction map of the presheaf on each element of the
representable weight. -/
@[reassoc (attr := simp)]
theorem ι_colimitCoyonedaIso_hom (a : (coyoneda.obj c).Elementsᵒᵖ) :
    colimit.ι ((π (coyoneda.obj c)).op ⋙ P) a ≫ (colimitCoyonedaIso P c).hom =
      P.map (Quiver.Hom.op (X := c.unop) (Y := a.unop.obj) a.unop.val) := by
  refine (IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _).trans ?_
  exact congrArg (fun f ↦ P.map (Quiver.Hom.op f)) (isInitialCoyonedaObj_to_hom c.unop a.unop)

variable [∀ (W : C ⥤ Type v) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]

variable (C A) in
/-- The co-Yoneda isomorphism: the colimit of `P` weighted by `Hom(c, -)` is `P.obj c`, naturally
in `c` and `P`. -/
def coyonedaCompWeightedColimIso :
    coyoneda ⋙ weightedColim C A ≅ evaluation Cᵒᵖ A :=
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents (fun P ↦ colimitCoyonedaIso P c) fun φ ↦ by
      apply colimit.hom_ext
      intro a
      simp)
    fun f ↦ by
      ext P : 2
      apply colimit.hom_ext
      intro a
      simp

/-- The components of the co-Yoneda isomorphism are the isomorphisms `colimitCoyonedaIso`. -/
@[simp]
theorem coyonedaCompWeightedColimIso_hom_app_app :
    ((coyonedaCompWeightedColimIso C A).hom.app c).app P = (colimitCoyonedaIso P c).hom := (rfl)

/-- The components of the inverse co-Yoneda isomorphism are the inverses of
`colimitCoyonedaIso`. -/
@[simp]
theorem coyonedaCompWeightedColimIso_inv_app_app :
    ((coyonedaCompWeightedColimIso C A).inv.app c).app P = (colimitCoyonedaIso P c).inv := (rfl)

end Coyoneda

section Const

/-- The category of elements of a weight whose values are all singletons is the base category. -/
theorem isEquivalence_π (W : C ⥤ Type w) [∀ c, Nonempty (W.obj c)]
    [∀ c, Subsingleton (W.obj c)] : (π W).IsEquivalence where
  full := ⟨fun f ↦ ⟨homMk f (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨W.elementsMk c (Classical.arbitrary _), ⟨Iso.refl _⟩⟩⟩

/-- The category of elements of the constant weight at a point is the base category. -/
instance : (π ((Functor.const C).obj PUnit.{w + 1})).IsEquivalence :=
  have (c : C) : Nonempty (((Functor.const C).obj PUnit.{w + 1}).obj c) := ⟨PUnit.unit⟩
  have (c : C) : Subsingleton (((Functor.const C).obj PUnit.{w + 1}).obj c) :=
    inferInstanceAs (Subsingleton PUnit)
  isEquivalence_π _

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]
variable [HasColimitsOfShape Cᵒᵖ A]

variable (C A) in
/-- The colimit weighted by the constant weight at a point is the colimit, naturally in the
presheaf. -/
def weightedColimObjConstIso :
    (weightedColim C A).obj ((Functor.const C).obj PUnit.{w + 1}) ≅ colim :=
  NatIso.ofComponents
    (fun P ↦ Final.colimitIso (π ((Functor.const C).obj PUnit.{w + 1})).op P) fun {P Q} φ ↦ by
      apply colimit.hom_ext
      intro a
      simp

/-- The comparison of the colimit weighted by a point with the colimit matches the inclusions. -/
@[reassoc (attr := simp)]
theorem ι_weightedColimObjConstIso_hom_app (P : Cᵒᵖ ⥤ A)
    (a : ((Functor.const C).obj PUnit.{w + 1}).Elementsᵒᵖ) :
    colimit.ι ((π ((Functor.const C).obj PUnit.{w + 1})).op ⋙ P) a ≫
        (weightedColimObjConstIso C A).hom.app P =
      colimit.ι P (op a.unop.obj) :=
  Final.ι_colimitIso_hom _ P a

end Const

section Preservation

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]
variable {J : Type*} [Category* J] {X : J ⥤ Cᵒᵖ ⥤ A} (W : C ⥤ Type w) (t : Cocone X)
variable (ht : ∀ c : Cᵒᵖ, IsColimit (((evaluation Cᵒᵖ A).obj c).mapCocone t))

/-- The cocone on the values at `c` induced by an element of the weight at `c` and a cocone on
weighted colimits. -/
private def evaluationCocone (s : Cocone (X ⋙ (weightedColim C A).obj W)) (c : C) (x : W.obj c) :
    Cocone (X ⋙ (evaluation Cᵒᵖ A).obj (op c)) where
  pt := s.pt
  ι.app j := colimit.ι ((π W).op ⋙ X.obj j) (op (W.elementsMk c x)) ≫ s.ι.app j
  ι.naturality i j f := by
    refine (ι_mapWeightedColimit_id_assoc (𝟙 W) (X.map f) (op (W.elementsMk c x))
      (s.ι.app j)).symm.trans ?_
    exact (congrArg (_ ≫ ·) (s.w f)).trans (Category.comp_id _).symm

private theorem map_comp_desc_evaluationCocone (s : Cocone (X ⋙ (weightedColim C A).obj W))
    {c d : C} (g : c ⟶ d) (x : W.obj c) :
    t.pt.map g.op ≫ (ht (op c)).desc (evaluationCocone W s c x) =
      (ht (op d)).desc (evaluationCocone W s d (W.map g x)) := by
  refine (ht (op d)).hom_ext fun j ↦ ?_
  refine Eq.trans ?_ ((ht (op d)).fac (evaluationCocone W s d _) j).symm
  refine ((t.ι.app j).naturality_assoc g.op _).symm.trans ?_
  refine (congrArg (_ ≫ ·) ((ht (op c)).fac (evaluationCocone W s c x) j)).trans ?_
  exact map_comp_ι_weightedColimit_assoc W (X.obj j) g x (s.ι.app j)

/-- The colimit weighted by a fixed weight sends pointwise colimits of presheaves to colimits. The
analogous statement in the weight is `isColimitMapCoconeColimitWithWeight`. -/
def isColimitMapCoconeWeightedColimObj :
    IsColimit (((weightedColim C A).obj W).mapCocone t) where
  desc s := weightedColimitDesc (fun c x ↦ (ht (op c)).desc (evaluationCocone W s c x))
    fun _ _ g x ↦ map_comp_desc_evaluationCocone W t ht s g x
  fac s j := by
    apply colimit.hom_ext
    intro a
    refine (ι_mapWeightedColimit_id_assoc (𝟙 W) (t.ι.app j) a _).trans ?_
    refine (congrArg (_ ≫ ·) (ι_weightedColimitDesc _ _ _)).trans ?_
    exact (ht (op a.unop.obj)).fac (evaluationCocone W s _ _) j
  uniq s m hm := by
    apply colimit.hom_ext (F := (π W).op ⋙ t.pt)
    intro a
    refine Eq.trans ?_ (ι_weightedColimitDesc _ _ a).symm
    refine (ht (op a.unop.obj)).uniq (evaluationCocone W s _ _) _ fun j ↦ ?_
    refine (ι_mapWeightedColimit_id_assoc (𝟙 W) (t.ι.app j) a m).symm.trans ?_
    exact congrArg (colimit.ι ((π W).op ⋙ X.obj j) a ≫ ·) (hm j)

/-- Weighted colimits are cocontinuous in the presheaf. -/
instance [HasColimitsOfShape J A] : PreservesColimitsOfShape J ((weightedColim C A).obj W) where
  preservesColimit := ⟨fun ht ↦
    ⟨isColimitMapCoconeWeightedColimObj W _ fun c ↦
      isColimitOfPreserves ((evaluation Cᵒᵖ A).obj c) ht⟩⟩

end Preservation

section Adjunction

variable [HasProducts.{w} A]

variable (A) in
/-- For a weight `W`, the functor sending an object `M` to the presheaf `c ↦ ∏ᶜ fun _ : W.obj c ↦ M`
of powers of `M` by the values of the weight. -/
@[expose, implicit_reducible]
def powerPresheaf (W : C ⥤ Type w) : A ⥤ Cᵒᵖ ⥤ A :=
  (W.op ⋙ piConst.flip).flip

/-- The values of the presheaf of powers are the powers by the values of the weight. -/
@[simp]
theorem powerPresheaf_obj_obj (W : C ⥤ Type w) (M : A) (c : Cᵒᵖ) :
    ((powerPresheaf A W).obj M).obj c = ∏ᶜ fun _ : W.obj c.unop ↦ M := rfl

/-- The presheaf of powers restricts by reindexing along the maps of the weight. -/
@[simp]
theorem powerPresheaf_obj_map (W : C ⥤ Type w) (M : A) {c d : Cᵒᵖ} (g : c ⟶ d) :
    ((powerPresheaf A W).obj M).map g = Pi.map' (W.map g.unop) fun _ ↦ 𝟙 M := rfl

/-- The presheaf of powers acts on a morphism factorwise. -/
@[simp]
theorem powerPresheaf_map_app (W : C ⥤ Type w) {M N : A} (f : M ⟶ N) (c : Cᵒᵖ) :
    ((powerPresheaf A W).map f).app c = Limits.Pi.map fun _ : W.obj c.unop ↦ f := rfl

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

variable [∀ (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A), HasColimit ((π W).op ⋙ P)]

/-- The colimit weighted by `W` is left adjoint to the functor sending `M` to the presheaf of powers
of `M` by the values of `W`. -/
def weightedColimObjAdjunction (W : C ⥤ Type w) :
    (weightedColim C A).obj W ⊣ powerPresheaf A W :=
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

/-- The adjunct of a map out of the weighted colimit has as its factor at `x : W.obj c` the
restriction of that map along the inclusion at `x`. -/
@[reassoc]
theorem weightedColimObjAdjunction_homEquiv_app_π (W : C ⥤ Type w) {P : Cᵒᵖ ⥤ A} {M : A}
    (f : colimit ((π W).op ⋙ P) ⟶ M) (c : Cᵒᵖ) (x : W.obj c.unop) :
    ((weightedColimObjAdjunction W).homEquiv P M f).app c ≫ Pi.π (fun _ : W.obj c.unop ↦ M) x =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c.unop x)) ≫ f := by
  simp [weightedColimObjAdjunction, weightedColimitHomEquiv]

end Adjunction

section Coend

variable [HasCoproducts.{w} A]

variable (C A) in
/-- The functor sending a weight `W` and a presheaf `P` to the bifunctor
`(c, c') ↦ ∐ fun _ : W.obj c' ↦ P.obj c` of copowers. -/
@[expose, implicit_reducible]
def copowerBifunctor : (C ⥤ Type w) ⥤ (Cᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ C ⥤ A :=
  whiskeringLeft C (Type w) A ⋙ whiskeringRight A (Type w ⥤ A) (C ⥤ A) ⋙
    (evaluation _ _).obj sigmaConst ⋙ whiskeringRight Cᵒᵖ A (C ⥤ A)

/-- The values of the bifunctor of copowers. -/
@[simp]
theorem copowerBifunctor_obj_obj_obj_obj (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ) (c' : C) :
    ((((copowerBifunctor C A).obj W).obj P).obj c).obj c' = ∐ fun _ : W.obj c' ↦ P.obj c := rfl

/-- The bifunctor of copowers acts in its covariant variable by reindexing along the weight. -/
@[simp]
theorem copowerBifunctor_obj_obj_obj_map (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ) {d d' : C}
    (g : d ⟶ d') :
    ((((copowerBifunctor C A).obj W).obj P).obj c).map g =
      Sigma.map' (W.map g) fun _ ↦ 𝟙 (P.obj c) := rfl

/-- The bifunctor of copowers acts in its contravariant variable by the restriction maps of the
presheaf on each summand. -/
@[simp]
theorem copowerBifunctor_obj_obj_map_app (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) {c c' : Cᵒᵖ}
    (g : c ⟶ c') (d : C) :
    ((((copowerBifunctor C A).obj W).obj P).map g).app d =
      Limits.Sigma.map fun _ : W.obj d ↦ P.map g := rfl

/-- The bifunctor of copowers acts on maps of presheaves summandwise. -/
@[simp]
theorem copowerBifunctor_obj_map_app_app (W : C ⥤ Type w) {P Q : Cᵒᵖ ⥤ A} (φ : P ⟶ Q) (c : Cᵒᵖ)
    (d : C) :
    ((((copowerBifunctor C A).obj W).map φ).app c).app d =
      Limits.Sigma.map fun _ : W.obj d ↦ φ.app c := rfl

/-- The bifunctor of copowers acts on maps of weights by reindexing. -/
@[simp]
theorem copowerBifunctor_map_app_app_app {W V : C ⥤ Type w} (α : W ⟶ V) (P : Cᵒᵖ ⥤ A) (c : Cᵒᵖ)
    (d : C) :
    ((((copowerBifunctor C A).map α).app P).app c).app d =
      Sigma.map' (α.app d) fun _ ↦ 𝟙 (P.obj c) := rfl

section

variable (W : C ⥤ Type w) (P : Cᵒᵖ ⥤ A) [HasColimit ((π W).op ⋙ P)]

/-- The weighted colimit as a cowedge on the bifunctor of copowers. -/
private def weightedCowedge : Cowedge (((copowerBifunctor C A).obj W).obj P) :=
  Cowedge.mk (colimit ((π W).op ⋙ P))
    (fun c ↦ Sigma.desc fun x : W.obj c ↦ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)))
    fun c d g ↦ Sigma.hom_ext _ _ fun x ↦ by
      simpa using map_comp_ι_weightedColimit W P g x

/-- The weighted colimit is a coend of the bifunctor of copowers. -/
private def isColimitWeightedCowedge : IsColimit (weightedCowedge W P) :=
  Multicofork.IsColimit.mk _
    (fun s ↦ weightedColimitDesc (fun c x ↦ Sigma.ι (fun _ : W.obj c ↦ P.obj (op c)) x ≫ s.π c)
      fun c d g x ↦ by
        refine (Limits.Sigma.ι_map_assoc (fun _ : W.obj c ↦ P.map g.op) x (s.π c)).symm.trans ?_
        refine (congrArg (_ ≫ ·) (Cowedge.condition s g)).trans ?_
        exact (Sigma.ι_comp_map'_assoc (W.map g) (fun _ ↦ 𝟙 (P.obj (op d))) x (s.π d)).trans
          (Category.id_comp _))
    (fun s c ↦ Sigma.hom_ext _ _ fun x ↦
      (Sigma.ι_comp_desc_assoc _ x _).trans (ι_weightedColimitDesc _ _ (op (W.elementsMk c x))))
    fun s m hm ↦ colimit.hom_ext (F := (π W).op ⋙ P) fun a ↦ by
      refine Eq.trans ?_ (ι_weightedColimitDesc _ _ a).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (hm a.unop.obj))
      exact (Sigma.ι_comp_desc_assoc
        (fun x : W.obj a.unop.obj ↦ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk a.unop.obj x)))
        a.unop.val m).symm

/-- The coend of the bifunctor of copowers exists as soon as the weighted colimit does. -/
instance : HasCoend (((copowerBifunctor C A).obj W).obj P) :=
  ⟨_, isColimitWeightedCowedge W P⟩

/-- The colimit of `P` weighted by `W` is the coend of `(c, c') ↦ ∐ fun _ : W.obj c' ↦ P.obj c`. -/
def colimitIsoCoend :
    colimit ((π W).op ⋙ P) ≅ coend (((copowerBifunctor C A).obj W).obj P) :=
  (isColimitWeightedCowedge W P).coconePointUniqueUpToIso (colimit.isColimit _)

/-- The comparison with the coend sends the inclusion at `x : W.obj c` to the inclusion of the
summand at `x` in the copower at `c`. -/
@[reassoc (attr := simp)]
theorem ι_colimitIsoCoend_hom (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ (colimitIsoCoend W P).hom =
      Sigma.ι (fun _ : W.obj a.unop.obj ↦ P.obj (op a.unop.obj)) a.unop.val ≫
        coend.ι (((copowerBifunctor C A).obj W).obj P) a.unop.obj := by
  have h := (isColimitWeightedCowedge W P).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit _) (.right a.unop.obj)
  exact (Sigma.ι_comp_desc_assoc
    (fun x : W.obj a.unop.obj ↦ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk a.unop.obj x)))
    a.unop.val _).symm.trans (congrArg (_ ≫ ·) h)

/-- The comparison with the coend is natural in the weight and the presheaf. -/
@[reassoc]
theorem mapWeightedColimit_comp_colimitIsoCoend_hom {W V : C ⥤ Type w} {P Q : Cᵒᵖ ⥤ A}
    [HasColimit ((π W).op ⋙ P)] [HasColimit ((π V).op ⋙ Q)] (α : W ⟶ V) (φ : P ⟶ Q) :
    mapWeightedColimit (W := W) (V := V) (P := P) (Q := Q) (𝟭 C) α φ ≫ (colimitIsoCoend V Q).hom =
      (colimitIsoCoend W P).hom ≫ coend.map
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
    (fun W ↦ NatIso.ofComponents (fun P ↦ colimitIsoCoend W P) fun φ ↦ by
      refine (mapWeightedColimit_comp_colimitIsoCoend_hom (𝟙 W) φ).trans ?_
      rw [Functor.map_id, NatTrans.id_app, Category.comp_id]
      rfl)
    fun α ↦ by
      ext P : 2
      refine (mapWeightedColimit_comp_colimitIsoCoend_hom α (𝟙 P)).trans ?_
      rw [Functor.map_id, Category.id_comp]
      rfl

end Coend

end CategoryTheory.Functor.Elements
