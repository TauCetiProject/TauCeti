/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation

/-!
# Colimits of strong transformations into `Cat`

Let `F` and `G` be pseudofunctors from a bicategory `B` to `Cat`. If the categories `G(a)` have
colimits of shape `J` and the functors `G(f)` preserve them, then the category of strong
transformations `F ⟶ G` has colimits of shape `J`, and they are computed pointwise: the value at an
object `x` of `F(a)` of the colimit of a diagram `K` is the colimit of the values `K_j(x)`. The
functors `G(f)` have to preserve the colimit because the colimit of the diagram must again have
isomorphisms `(colim K)_{f x} ≅ G(f)((colim K)_x)`.

A cocone is a colimit as soon as its evaluations are, without any assumption on `G`.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.StrongTrans`:

* `isColimitOfEvaluation`: a cocone whose evaluations are colimits is a colimit.
* `hasColimit` and `preservesColimit_evaluation`: colimits exist and evaluation preserves them;
  `hasColimitsOfShape` and `preservesColimitsOfShape_evaluation` are the versions for a shape `J`.
* `preservesColimitsOfShape_precomp`: precomposition with a strong transformation `E ⟶ F` preserves
  these colimits.
* `epi_iff_forall_epi_app`: a modification is an epimorphism if and only if its values are, when the
  categories `G(a)` have pushouts and the functors `G(f)` preserve them. The direction
  `epi_of_forall_epi_app`, from the values to the modification, needs no assumption on `G`.
-/

public section

universe w v w₁ v₁ u₁ w' v'

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory Limits

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E F G : B ⥤ᵖ Cat.{v, w}}
  {J : Type w'} [Category.{v'} J]

section IsColimit

variable {K : J ⥤ (F ⟶ G)} {c : Cocone K}
  (hc : ∀ (a : B) (x : F.obj a), IsColimit ((evaluation G x).mapCocone c))

include hc in
/-- Morphisms out of a value of a cocone whose evaluations are colimits are determined by their
composites with the values of the legs. -/
private lemma hom_ext_of_evaluation {a : B} {x : F.obj a} {M : G.obj a}
    {p q : (c.pt.app a).toFunctor.obj x ⟶ M}
    (h : ∀ j, ((c.ι.app j).as.app a).toNatTrans.app x ≫ p =
      ((c.ι.app j).as.app a).toNatTrans.app x ≫ q) : p = q :=
  (hc a x).hom_ext h

/-- The value at `x` of the morphism out of a cocone whose evaluations are colimits. -/
private def descApp (s : Cocone K) {a : B} (x : F.obj a) :
    (c.pt.app a).toFunctor.obj x ⟶ (s.pt.app a).toFunctor.obj x :=
  (hc a x).desc ((evaluation G x).mapCocone s)

@[reassoc]
private lemma ι_descApp (s : Cocone K) {a : B} (x : F.obj a) (j : J) :
    ((c.ι.app j).as.app a).toNatTrans.app x ≫ descApp hc s x =
      ((s.ι.app j).as.app a).toNatTrans.app x :=
  (hc a x).fac ((evaluation G x).mapCocone s) j

/-- The diagram chase behind the naturality of `descApp`. -/
private lemma desc_naturality {D : Type*} [Category* D] {A₁ A₂ L₁ L₂ M₁ M₂ : D} {k : A₁ ⟶ A₂}
    {ι₁ : A₁ ⟶ L₁} {ι₂ : A₂ ⟶ L₂} {l : L₁ ⟶ L₂} {d₁ : L₁ ⟶ M₁} {d₂ : L₂ ⟶ M₂} {m : M₁ ⟶ M₂}
    {s₁ : A₁ ⟶ M₁} {s₂ : A₂ ⟶ M₂} (h₁ : k ≫ ι₂ = ι₁ ≫ l) (h₂ : k ≫ s₂ = s₁ ≫ m)
    (e₁ : ι₁ ≫ d₁ = s₁) (e₂ : ι₂ ≫ d₂ = s₂) : ι₁ ≫ l ≫ d₂ = ι₁ ≫ d₁ ≫ m := by
  rw [← reassoc_of% h₁, e₂, h₂, reassoc_of% e₁]

/-- The diagram chase behind the compatibility of `descApp` with restriction. -/
private lemma desc_restrict {D : Type*} [Category* D] {A A' L L' M M' : D} {ι : A ⟶ L} {d : L ⟶ M}
    {n : M ⟶ M'} {n' : L ⟶ L'} {g : L' ⟶ M'} {s : A ⟶ M} {k : A ⟶ A'} {ι' : A' ⟶ L'}
    {s' : A' ⟶ M'} (h₁ : ι ≫ d = s) (h₂ : s ≫ n = k ≫ s') (h₃ : ι ≫ n' = k ≫ ι')
    (h₄ : ι' ≫ g = s') : ι ≫ d ≫ n = ι ≫ n' ≫ g := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, h₄]

/-- **Colimits of strong transformations are detected pointwise**: a cocone of strong
transformations into `Cat` is a colimit if its evaluation at every object is. -/
def isColimitOfEvaluation : IsColimit c where
  desc s := homOfNatTrans
    (fun _ ↦
      { app x := descApp hc s x
        naturality x y φ := hom_ext_of_evaluation hc fun j ↦
          desc_naturality (((c.ι.app j).as.app _).toNatTrans.naturality φ)
            (((s.ι.app j).as.app _).toNatTrans.naturality φ) (ι_descApp hc s x j)
            (ι_descApp hc s y j) })
    fun _ _ f x ↦ hom_ext_of_evaluation hc fun j ↦
      desc_restrict (ι_descApp hc s ((F.map f).toFunctor.obj x) j)
        (app_comp_naturalityObjIso_hom (s.ι.app j) f x)
        (app_comp_naturalityObjIso_hom (c.ι.app j) f x)
        (((G.map f).toFunctor.map_comp _ _).symm.trans
          (congrArg (G.map f).toFunctor.map (ι_descApp hc s x j)))
  fac s j := by
    ext a x
    simp [ι_descApp]
  uniq s m hm := by
    ext a x
    rw [homOfNatTrans_as_app]
    refine hom_ext_of_evaluation hc fun j ↦ ?_
    rw [ι_descApp, ← hm j]
    simp

end IsColimit

noncomputable section Colimit

/-- The diagram of the component functors at `a` of a diagram of strong transformations. -/
private def componentDiagram (K : J ⥤ (F ⟶ G)) (a : B) : J ⥤ F.obj a ⥤ G.obj a where
  obj j := ((K.obj j).app a).toFunctor
  map f := ((K.map f).as.app a).toNatTrans

variable (K : J ⥤ (F ⟶ G)) [∀ (a : B) (x : F.obj a), HasColimit (K ⋙ evaluation G x)]

/-- The pointwise colimit cocone of the component functors at `a`. The values at `x` of the diagram
`componentDiagram K a` are those of `K ⋙ evaluation G x` by definition. -/
private def componentCocone (a : B) : Cocone (componentDiagram K a) :=
  combineCocones (componentDiagram K a) fun x ↦
    ⟨colimit.cocone (K ⋙ evaluation G x), colimit.isColimit (K ⋙ evaluation G x)⟩

/-- The component at `a` of the pointwise colimit of a diagram of strong transformations. -/
private def colimitApp (a : B) : F.obj a ⥤ G.obj a :=
  (componentCocone K a).pt

/-- The value at `x` of the leg at `j` of the pointwise colimit cocone. -/
private def colimitι {a : B} (x : F.obj a) (j : J) :
    ((K.obj j).app a).toFunctor.obj x ⟶ (colimitApp K a).obj x :=
  ((componentCocone K a).ι.app j).app x

private lemma colimitApp_hom_ext {a : B} {x : F.obj a} {M : G.obj a}
    {p q : (colimitApp K a).obj x ⟶ M} (h : ∀ j, colimitι K x j ≫ p = colimitι K x j ≫ q) :
    p = q :=
  -- defeq: `colimitι K x j` is `colimit.ι (K ⋙ evaluation G x) j`.
  colimit.hom_ext h

@[reassoc]
private lemma colimitι_naturality {a : B} {x y : F.obj a} (φ : x ⟶ y) (j : J) :
    ((K.obj j).app a).toFunctor.map φ ≫ colimitι K y j =
      colimitι K x j ≫ (colimitApp K a).map φ :=
  ((componentCocone K _).ι.app j).naturality φ

@[reassoc]
private lemma map_app_comp_colimitι {a : B} (x : F.obj a) {i j : J} (f : i ⟶ j) :
    ((K.map f).as.app a).toNatTrans.app x ≫ colimitι K x j = colimitι K x i :=
  -- defeq: `colimitι K x j` is `colimit.ι (K ⋙ evaluation G x) j`.
  colimit.w (K ⋙ evaluation G x) f

variable [∀ {a b : B} (f : a ⟶ b) (x : F.obj a),
  PreservesColimit (K ⋙ evaluation G x) (G.map f).toFunctor]

/-- The naturality isomorphism at `f` and `x` of the pointwise colimit. -/
private def colimitObjIso {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (colimitApp K b).obj ((F.map f).toFunctor.obj x) ≅
      (G.map f).toFunctor.obj ((colimitApp K a).obj x) :=
  (colimit.isColimit (K ⋙ evaluation G ((F.map f).toFunctor.obj x))).coconePointsIsoOfNatIso
    (isColimitOfPreserves (G.map f).toFunctor (colimit.isColimit (K ⋙ evaluation G x)))
    (Functor.isoWhiskerLeft K (evaluationMapIso G f x))

@[reassoc]
private lemma colimitι_colimitObjIso_hom {a b : B} (f : a ⟶ b) (x : F.obj a) (j : J) :
    colimitι K ((F.map f).toFunctor.obj x) j ≫ (colimitObjIso K f x).hom =
      ((K.obj j).naturalityObjIso f x).hom ≫ (G.map f).toFunctor.map (colimitι K x j) :=
  -- defeq: `colimitι K x j` is `colimit.ι (K ⋙ evaluation G x) j`.
  (IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ j).trans
    (congrArg (· ≫ _) (evaluationMapIso_hom_app G f x (K.obj j)))

/-- The diagram chase behind the compatibility of `colimitObjIso` with `2`-morphisms. -/
private lemma colimit_coherence {D : Type*} [Category* D] {A₁ A₂ B₁ B₂ L₁ L₂ M₁ M₂ : D}
    {k : A₁ ⟶ A₂} {ι₁ : A₁ ⟶ L₁} {ι₂ : A₂ ⟶ L₂} {l : L₁ ⟶ L₂} {n₁ : A₁ ⟶ B₁} {n₂ : A₂ ⟶ B₂}
    {κ₁ : B₁ ⟶ M₁} {κ₂ : B₂ ⟶ M₂} {e₁ : L₁ ⟶ M₁} {e₂ : L₂ ⟶ M₂} {g : B₁ ⟶ B₂} {m : M₁ ⟶ M₂}
    (h₁ : k ≫ ι₂ = ι₁ ≫ l) (h₂ : ι₂ ≫ e₂ = n₂ ≫ κ₂) (h₃ : ι₁ ≫ e₁ = n₁ ≫ κ₁)
    (h₄ : k ≫ n₂ = n₁ ≫ g) (h₅ : κ₁ ≫ m = g ≫ κ₂) : ι₁ ≫ l ≫ e₂ = ι₁ ≫ e₁ ≫ m := by
  rw [← reassoc_of% h₁, h₂, reassoc_of% h₃, h₅, reassoc_of% h₄]

/-- The isomorphisms `colimitObjIso` are compatible with `2`-morphisms. -/
private lemma map_map₂_comp_colimitObjIso_hom {a b : B} {f g : a ⟶ b} (α : f ⟶ g) (x : F.obj a) :
    (colimitApp K b).map ((F.map₂ α).toNatTrans.app x) ≫ (colimitObjIso K g x).hom =
      (colimitObjIso K f x).hom ≫ (G.map₂ α).toNatTrans.app ((colimitApp K a).obj x) :=
  colimitApp_hom_ext K fun j ↦
    colimit_coherence (colimitι_naturality K ((F.map₂ α).toNatTrans.app x) j)
      (colimitι_colimitObjIso_hom K g x j) (colimitι_colimitObjIso_hom K f x j)
      (map_map₂_comp_naturalityObjIso_hom (K.obj j) α x)
      ((G.map₂ α).toNatTrans.naturality (colimitι K x j))

/-- The unit coherence of the isomorphisms `colimitObjIso`. -/
private lemma colimitObjIso_id_hom_comp_mapId (a : B) (x : F.obj a) :
    (colimitObjIso K (𝟙 a) x).hom ≫ (G.mapId a).hom.toNatTrans.app ((colimitApp K a).obj x) =
      (colimitApp K a).map ((F.mapId a).hom.toNatTrans.app x) := by
  refine colimitApp_hom_ext K fun j ↦ ?_
  rw [colimitι_colimitObjIso_hom_assoc, NatTrans.naturality,
    naturalityObjIso_id_hom_comp_mapId_assoc]
  exact colimitι_naturality K ((F.mapId a).hom.toNatTrans.app x) j

/-- The composition coherence of the isomorphisms `colimitObjIso`. -/
private lemma colimitObjIso_comp_hom_comp_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a) :
    (colimitObjIso K (f ≫ g) x).hom ≫
        (G.mapComp f g).hom.toNatTrans.app ((colimitApp K a).obj x) =
      (colimitApp K c).map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (colimitObjIso K g ((F.map f).toFunctor.obj x)).hom ≫
          (G.map g).toFunctor.map (colimitObjIso K f x).hom := by
  refine colimitApp_hom_ext K fun j ↦ ?_
  rw [colimitι_colimitObjIso_hom_assoc, NatTrans.naturality,
    naturalityObjIso_comp_hom_comp_mapComp_assoc, ← colimitι_naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  -- defeq: the functor of a composite in `Cat` is the composite of the functors.
  change ((K.obj j).naturalityObjIso g ((F.map f).toFunctor.obj x)).hom ≫
      (G.map g).toFunctor.map ((K.obj j).naturalityObjIso f x).hom ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (colimitι K x j)) =
    colimitι K ((F.map g).toFunctor.obj ((F.map f).toFunctor.obj x)) j ≫
      (colimitObjIso K g ((F.map f).toFunctor.obj x)).hom ≫
        (G.map g).toFunctor.map (colimitObjIso K f x).hom
  rw [colimitι_colimitObjIso_hom_assoc, ← Functor.map_comp, ← Functor.map_comp,
    colimitι_colimitObjIso_hom]

/-- The pointwise colimit of a diagram of strong transformations. -/
private def colimitStrongTrans : F ⟶ G where
  app a := (colimitApp K a).toCatHom
  naturality f := Cat.Hom.isoMk <| NatIso.ofComponents (colimitObjIso K f) fun {x y} φ ↦
    colimitApp_hom_ext K fun j ↦ by
      dsimp
      rw [← colimitι_naturality_assoc, colimitι_colimitObjIso_hom,
        colimitι_colimitObjIso_hom_assoc, ← Functor.map_comp, ← colimitι_naturality,
        Functor.map_comp, naturalityObjIso_hom_naturality_assoc]
  -- defeq, in the three coherence conditions: the components of `Cat.Hom.isoMk` and of
  -- `Functor.toCatHom` are the given ones, and whiskering in `Cat` is whiskering of natural
  -- transformations.
  naturality_naturality α := by
    ext x
    exact map_map₂_comp_colimitObjIso_hom K α x
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _
      (colimitObjIso_id_hom_comp_mapId K a)
  naturality_comp f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _
      (colimitObjIso_comp_hom_comp_mapComp K f g)

private lemma naturalityObjIso_colimitStrongTrans_hom {a b : B} (f : a ⟶ b) (x : F.obj a) :
    ((colimitStrongTrans K).naturalityObjIso f x).hom = (colimitObjIso K f x).hom := by
  rw [naturalityObjIso_hom]
  simp [colimitStrongTrans]

/-- The leg at `j` of the pointwise colimit cocone. -/
private def colimitLeg (j : J) : K.obj j ⟶ colimitStrongTrans K :=
  homOfNatTrans
    (fun _ ↦ { app x := colimitι K x j
               naturality _ _ φ := colimitι_naturality K φ j })
    fun _ _ f x ↦ (congrArg (colimitι K _ j ≫ ·)
      (naturalityObjIso_colimitStrongTrans_hom K f x)).trans (colimitι_colimitObjIso_hom K f x j)

private lemma colimitLeg_app {a : B} (x : F.obj a) (j : J) :
    ((colimitLeg K j).as.app a).toNatTrans.app x = colimitι K x j :=
  congrArg (fun t ↦ NatTrans.app t x) (homOfNatTrans_as_app _ _ a)

/-- The pointwise colimit cocone of a diagram of strong transformations into `Cat`: its evaluation
at an object `x` is the colimit cocone of the values at `x`. -/
private def colimitCocone : Cocone K where
  pt := colimitStrongTrans K
  ι :=
    { app j := colimitLeg K j
      naturality i j f := by
        refine Eq.trans ?_ (Category.comp_id _).symm
        ext a x
        have h := map_app_comp_colimitι K x f
        rw [← colimitLeg_app, ← colimitLeg_app] at h
        -- defeq: the value at `x` of a composite of modifications is the composite of the values.
        exact h }

/-- The evaluations of the pointwise colimit cocone are colimits. -/
private def isColimitEvaluationMapCoconeColimitCocone {a : B} (x : F.obj a) :
    IsColimit ((evaluation G x).mapCocone (colimitCocone K)) :=
  -- defeq: the value of `colimitStrongTrans K` at `x` is `colimit (K ⋙ evaluation G x)`, by
  -- construction of `componentCocone`, so the two cocone points are identified by `Iso.refl`.
  IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evaluation G x))
    (Cocone.ext (Iso.refl _) fun j ↦ (Category.comp_id _).trans (colimitLeg_app K x j).symm)

/-- The pointwise colimit cocone is a colimit. -/
private def isColimitColimitCocone : IsColimit (colimitCocone K) :=
  isColimitOfEvaluation fun _ x ↦ isColimitEvaluationMapCoconeColimitCocone K x

/-- A diagram of strong transformations `F ⟶ G` has a colimit if its values have colimits which
the functors `G(f)` preserve. -/
instance hasColimit : HasColimit K :=
  ⟨⟨_, isColimitColimitCocone K⟩⟩

/-- Evaluation at an object preserves the colimits of strong transformations. -/
instance preservesColimit_evaluation {a : B} (x : F.obj a) :
    PreservesColimit K (evaluation G x) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone K)
    (isColimitEvaluationMapCoconeColimitCocone K x)

/-- Precomposition with a strong transformation `θ : E ⟶ F` preserves the colimits of strong
transformations `F ⟶ G`, since the value of `θ ≫ η` at `x` is the value of `η` at `θ x`. -/
instance preservesColimit_precomp (θ : E ⟶ F) : PreservesColimit K (precomp G θ) :=
  preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone K) <|
    isColimitOfEvaluation fun _ x ↦
      -- defeq: `precomp G θ ⋙ evaluation G x` is evaluation at `θ x`, as in
      -- `precomp_comp_evaluation`.
      isColimitEvaluationMapCoconeColimitCocone K ((θ.app _).toFunctor.obj x)

end Colimit

section Shape

variable [∀ a, HasColimitsOfShape J (G.obj a)]
  [∀ {a b : B} (f : a ⟶ b), PreservesColimitsOfShape J (G.map f).toFunctor]

/-- Strong transformations `F ⟶ G` have the colimits of shape `J` which the categories `G(a)` have
and the functors `G(f)` preserve. -/
instance hasColimitsOfShape : HasColimitsOfShape J (F ⟶ G) where

/-- Evaluation at an object preserves colimits of shape `J` of strong transformations. -/
instance preservesColimitsOfShape_evaluation {a : B} (x : F.obj a) :
    PreservesColimitsOfShape J (evaluation G x) where

/-- Precomposition with a strong transformation preserves colimits of shape `J` of strong
transformations. -/
instance preservesColimitsOfShape_precomp (θ : E ⟶ F) :
    PreservesColimitsOfShape J (precomp G θ) where

/-- A modification between strong transformations `F ⟶ G` is an epimorphism if and only if its
values are, if the categories `G(a)` have pushouts and the functors `G(f)` preserve them. -/
theorem epi_iff_forall_epi_app [∀ a, HasPushouts (G.obj a)]
    [∀ {a b : B} (f : a ⟶ b), PreservesColimitsOfShape WalkingSpan (G.map f).toFunctor]
    {η θ : F ⟶ G} (m : η ⟶ θ) :
    Epi m ↔ ∀ (a : B) (x : F.obj a), Epi ((m.as.app a).toNatTrans.app x) := by
  refine ⟨fun _ a x ↦ ?_, epi_of_forall_epi_app m⟩
  have h := (evaluation G x).map_epi m
  rwa [evaluation_map] at h

end Shape

end CategoryTheory.Pseudofunctor.StrongTrans
