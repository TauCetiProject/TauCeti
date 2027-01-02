/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits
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
* `colimitCocone K` and `isColimitColimitCocone K`: the pointwise colimit.
* `hasColimit` and `preservesColimit_evaluation`: colimits exist and evaluation preserves them;
  `hasColimitsOfShape` and `preservesColimitsOfShape_evaluation` are the versions for a shape `J`.
* `preservesColimitsOfShape_precomp`: precomposition with a strong transformation `E ⟶ F` preserves
  these colimits.
-/

public section

universe w v w₁ v₁ u₁ w' v'

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory Limits

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E F G : B ⥤ᵖ Cat.{v, w}}
  {J : Type w'} [Category.{v'} J]

section Coherence

/-- The naturality isomorphisms of a strong transformation into `Cat`, on an object, are compatible
with the images of `2`-morphisms. -/
@[reassoc]
lemma map_map₂_comp_naturalityObjIso_hom (η : F ⟶ G) {a b : B} {f g : a ⟶ b} (α : f ⟶ g)
    (x : F.obj a) :
    (η.app b).toFunctor.map ((F.map₂ α).toNatTrans.app x) ≫ (η.naturalityObjIso g x).hom =
      (η.naturalityObjIso f x).hom ≫ (G.map₂ α).toNatTrans.app ((η.app a).toFunctor.obj x) := by
  have h := congrArg (fun t ↦ t.toNatTrans.app x) (η.naturality_naturality α)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  rw [naturalityObjIso_hom, naturalityObjIso_hom]
  -- `h` matches the goal after unfolding the composite functors in `Cat`.
  exact h

/-- The unit coherence of the naturality isomorphisms of a strong transformation into `Cat`, on an
object. -/
@[reassoc]
lemma naturalityObjIso_id_hom_comp_mapId (η : F ⟶ G) (a : B) (x : F.obj a) :
    (η.naturalityObjIso (𝟙 a) x).hom ≫
        (G.mapId a).hom.toNatTrans.app ((η.app a).toFunctor.obj x) =
      (η.app a).toFunctor.map ((F.mapId a).hom.toNatTrans.app x) := by
  have h := naturality_id'_hom_app_comp_mapId'_hom_app η (𝟙 a) rfl x
  rwa [mapId'_eq_mapId, mapId'_eq_mapId, ← naturalityObjIso_hom] at h

/-- The composition coherence of the naturality isomorphisms of a strong transformation into `Cat`,
on an object. -/
@[reassoc]
lemma naturalityObjIso_comp_hom_comp_mapComp (η : F ⟶ G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : F.obj a) :
    (η.naturalityObjIso (f ≫ g) x).hom ≫
        (G.mapComp f g).hom.toNatTrans.app ((η.app a).toFunctor.obj x) =
      (η.app c).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (η.naturalityObjIso g ((F.map f).toFunctor.obj x)).hom ≫
          (G.map g).toFunctor.map (η.naturalityObjIso f x).hom := by
  have aux {D : Type _} [Category D] {x₁ x₂ x₃ x₄ x₅ : D} {k : x₁ ⟶ x₅} {k₁ : x₁ ⟶ x₂}
      {k₂ : x₂ ⟶ x₃} {k₃ : x₃ ⟶ x₄} {i : x₄ ⟶ x₅} {j : x₅ ⟶ x₄} (hk : k = k₁ ≫ k₂ ≫ k₃ ≫ i)
      (hi : i ≫ j = 𝟙 _) : k ≫ j = k₁ ≫ k₂ ≫ k₃ := by simp [hk, hi]
  have h := η.naturalityObjIso_hom_comp' f g _ rfl x
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp] at h
  exact aux h ((Cat.Hom.toNatIso (G.mapComp f g)).inv_hom_id_app _)

end Coherence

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
    exact (congrArg (fun t ↦ ((c.ι.app j).as.app a).toNatTrans.app x ≫ NatTrans.app t x)
      (homOfNatTrans_as_app _ _ a)).trans (ι_descApp hc s x j)
  uniq s m hm := by
    ext a x
    refine Eq.trans ?_ (congrArg (fun t ↦ NatTrans.app t x) (homOfNatTrans_as_app _ _ a)).symm
    exact hom_ext_of_evaluation hc fun j ↦
      (congrArg (fun m ↦ (evaluation G x).map m) (hm j)).trans (ι_descApp hc s x j).symm

end IsColimit

noncomputable section Colimit

/-- The morphism of colimits induced by a composite is the composite of the induced morphisms. -/
private lemma colimMap_eq_comp {D : Type*} [Category* D] {A₁ A₂ A₃ : J ⥤ D} [HasColimit A₁]
    [HasColimit A₂] [HasColimit A₃] {α : A₁ ⟶ A₂} {β : A₂ ⟶ A₃} {γ : A₁ ⟶ A₃}
    (h : ∀ j, γ.app j = α.app j ≫ β.app j) : colimMap γ = colimMap α ≫ colimMap β :=
  colimit.hom_ext fun j ↦ by simp [h]

/-- The morphism of diagrams of values induced by a morphism `φ : x ⟶ y` of `F(a)`. -/
private def evaluationTrans (K : J ⥤ (F ⟶ G)) {a : B} {x y : F.obj a} (φ : x ⟶ y) :
    K ⋙ evaluation G x ⟶ K ⋙ evaluation G y where
  app j := ((K.obj j).app a).toFunctor.map φ
  naturality _ _ f := (((K.map f).as.app a).toNatTrans.naturality φ).symm

variable (K : J ⥤ (F ⟶ G)) [∀ (a : B) (x : F.obj a), HasColimit (K ⋙ evaluation G x)]

/-- The component at `a` of the pointwise colimit of a diagram of strong transformations. -/
private def colimitApp (a : B) : F.obj a ⥤ G.obj a where
  obj x := colimit (K ⋙ evaluation G x)
  map φ := colimMap (evaluationTrans K φ)
  map_id x := colimit.hom_ext fun j ↦
    (ι_colimMap _ _).trans <| (congrArg (· ≫ _) (((K.obj j).app a).toFunctor.map_id x)).trans <|
      (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp φ ψ := colimMap_eq_comp fun j ↦ ((K.obj j).app a).toFunctor.map_comp φ ψ

/-- The value at `x` of the leg at `j` of the pointwise colimit cocone. -/
private def colimitι {a : B} (x : F.obj a) (j : J) :
    ((K.obj j).app a).toFunctor.obj x ⟶ (colimitApp K a).obj x :=
  colimit.ι (K ⋙ evaluation G x) j

private lemma colimitApp_hom_ext {a : B} {x : F.obj a} {M : G.obj a}
    {p q : (colimitApp K a).obj x ⟶ M} (h : ∀ j, colimitι K x j ≫ p = colimitι K x j ≫ q) :
    p = q :=
  colimit.hom_ext h

@[reassoc]
private lemma colimitι_naturality {a : B} {x y : F.obj a} (φ : x ⟶ y) (j : J) :
    ((K.obj j).app a).toFunctor.map φ ≫ colimitι K y j =
      colimitι K x j ≫ (colimitApp K a).map φ :=
  (ι_colimMap (evaluationTrans K φ) j).symm

@[reassoc]
private lemma map_app_comp_colimitι {a : B} (x : F.obj a) {i j : J} (f : i ⟶ j) :
    ((K.map f).as.app a).toNatTrans.app x ≫ colimitι K x j = colimitι K x i :=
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
  (IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ j).trans
    (congrArg (· ≫ _) (evaluationMapIso_hom_app G f x (K.obj j)))

/-- The diagram chase behind the compatibility of `colimitObjIso` with `2`-morphisms. -/
private lemma colimit_coherence {D : Type*} [Category* D] {A₁ A₂ B₁ B₂ L₁ L₂ M₁ M₂ : D}
    {k : A₁ ⟶ A₂} {ι₁ : A₁ ⟶ L₁} {ι₂ : A₂ ⟶ L₂} {l : L₁ ⟶ L₂} {n₁ : A₁ ⟶ B₁} {n₂ : A₂ ⟶ B₂}
    {κ₁ : B₁ ⟶ M₁} {κ₂ : B₂ ⟶ M₂} {e₁ : L₁ ⟶ M₁} {e₂ : L₂ ⟶ M₂} {g : B₁ ⟶ B₂} {m : M₁ ⟶ M₂}
    (h₁ : k ≫ ι₂ = ι₁ ≫ l) (h₂ : ι₂ ≫ e₂ = n₂ ≫ κ₂) (h₃ : ι₁ ≫ e₁ = n₁ ≫ κ₁)
    (h₄ : k ≫ n₂ = n₁ ≫ g) (h₅ : κ₁ ≫ m = g ≫ κ₂) : ι₁ ≫ l ≫ e₂ = ι₁ ≫ e₁ ≫ m := by
  rw [← reassoc_of% h₁, h₂, reassoc_of% h₃, h₅, reassoc_of% h₄]

/-- The pointwise colimit of a diagram of strong transformations. -/
private def colimitStrongTrans : F ⟶ G where
  app a := (colimitApp K a).toCatHom
  naturality f := Cat.Hom.isoMk <| NatIso.ofComponents (colimitObjIso K f) fun {x y} φ ↦
    colimitApp_hom_ext K fun j ↦ by
      dsimp
      rw [← colimitι_naturality_assoc, colimitι_colimitObjIso_hom,
        colimitι_colimitObjIso_hom_assoc, ← Functor.map_comp, ← colimitι_naturality,
        Functor.map_comp, naturalityObjIso_hom_naturality_assoc]
  naturality_naturality {a b f g} α := by
    ext x
    refine colimitApp_hom_ext K fun j ↦ ?_
    exact colimit_coherence (colimitι_naturality K ((F.map₂ α).toNatTrans.app x) j)
      (colimitι_colimitObjIso_hom K g x j) (colimitι_colimitObjIso_hom K f x j)
      (map_map₂_comp_naturalityObjIso_hom (K.obj j) α x)
      ((G.map₂ α).toNatTrans.naturality (colimitι K x j))
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun x ↦
      colimitApp_hom_ext K fun j ↦ by
        have h₁ := colimitι_colimitObjIso_hom_assoc K (𝟙 a) x j
          ((G.mapId a).hom.toNatTrans.app ((colimitApp K a).obj x))
        have h₂ := (G.mapId a).hom.toNatTrans.naturality (colimitι K x j)
        have h₃ := naturalityObjIso_id_hom_comp_mapId_assoc (K.obj j) a x (colimitι K x j)
        have h₄ := colimitι_naturality K ((F.mapId a).hom.toNatTrans.app x) j
        exact h₁.trans ((congrArg (_ ≫ ·) h₂).trans (h₃.trans h₄))
  naturality_comp {a b c} f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦
      colimitApp_hom_ext K fun j ↦ by
        have h₁ := colimitι_colimitObjIso_hom_assoc K (f ≫ g) x j
          ((G.mapComp f g).hom.toNatTrans.app ((colimitApp K a).obj x))
        have h₂ := (G.mapComp f g).hom.toNatTrans.naturality (colimitι K x j)
        have h₃ := naturalityObjIso_comp_hom_comp_mapComp_assoc (K.obj j) f g x
          ((G.map g).toFunctor.map ((G.map f).toFunctor.map (colimitι K x j)))
        have h₄ := colimitι_naturality_assoc K ((F.mapComp f g).hom.toNatTrans.app x) j
          ((colimitObjIso K g ((F.map f).toFunctor.obj x)).hom ≫
            (G.map g).toFunctor.map (colimitObjIso K f x).hom)
        refine h₁.trans ((congrArg (_ ≫ ·) h₂).trans (h₃.trans (Eq.trans ?_ h₄)))
        refine congrArg (_ ≫ ·) ?_
        rw [← Functor.map_comp, ← colimitι_colimitObjIso_hom, Functor.map_comp]
        exact (colimitι_colimitObjIso_hom_assoc K g _ j _).symm

private lemma naturalityObjIso_colimitStrongTrans_hom {a b : B} (f : a ⟶ b) (x : F.obj a) :
    ((colimitStrongTrans K).naturalityObjIso f x).hom = (colimitObjIso K f x).hom :=
  naturalityObjIso_hom (colimitStrongTrans K) f x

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
def colimitCocone : Cocone K where
  pt := colimitStrongTrans K
  ι :=
    { app j := colimitLeg K j
      naturality i j f := by
        ext a x
        exact (congrArg (((K.map f).as.app a).toNatTrans.app x ≫ ·) (colimitLeg_app K x j)).trans <|
          (map_app_comp_colimitι K x f).trans <|
            (colimitLeg_app K x i).symm.trans (Category.comp_id _).symm }

/-- The evaluations of the pointwise colimit cocone are colimits. -/
def isColimitEvaluationMapCoconeColimitCocone {a : B} (x : F.obj a) :
    IsColimit ((evaluation G x).mapCocone (colimitCocone K)) :=
  IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evaluation G x))
    (Cocone.ext (Iso.refl _) fun j ↦ (Category.comp_id _).trans (colimitLeg_app K x j).symm)

/-- The pointwise colimit cocone is a colimit. -/
def isColimitColimitCocone : IsColimit (colimitCocone K) :=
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

end Shape

end CategoryTheory.Pseudofunctor.StrongTrans
