/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.CategoryTheory.Monoidal.Mod.InternalHom

/-!
# Cotensors of simplicial actions

For a simplicial monoid `G`, the simplicial mapping object from `K` into a
`G`-object carries the pointwise action. Currying identifies equivariant
maps from the tensor by `K` with equivariant maps to this cotensor.
We package this adjunction and the adjunction between tensor and the simplicial
set of equivariant maps as parametrized adjunctions. These give the lifting
tests for pushout-products of maps of simplicial actions.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj MonoidalClosed
open ConcreteCategory Opposite

universe u

namespace SSet.SimplicialAction

variable {G : SSet.{u}} [MonObj G] (K : SSet.{u}) (Y : Mod SSet G)

/-- The action on a cotensor, by pointwise action on values. -/
def cotensorAction : G ⊗ ((ihom K).obj Y.X) ⟶ ((ihom K).obj Y.X) :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
    (ihom.ev K).app Y.X) ≫ Y.mod.smul)

/-- Evaluation at a simplex commutes with the pointwise action. -/
@[simp]
theorem ev_cotensorAction {n : SimplexCategoryᵒᵖ} (k : K.obj n) (g : G.obj n)
    (f : ((ihom K).obj Y.X).obj n) :
    ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n (g, f)) =
      Y.mod.smul.app n (g, ((ihom.ev K).app Y.X).app n (k, f)) := by
  have h := congr_hom (NatTrans.congr_app
    (whiskerLeft_curry_ihom_ev_app K Y.X
      (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
        (ihom.ev K).app Y.X) ≫ Y.mod.smul :
        K ⊗ (G ⊗ ((ihom K).obj Y.X)) ⟶ Y.X)) n)
  exact h (k, (g, f))

/-- The pointwise action satisfies the module laws. -/
@[instance_reducible]
def cotensorModObj : ModObj G ((ihom K).obj Y.X) where
  smul := cotensorAction K Y
  one_smul := by
    apply uncurry_injective
    rw [uncurry_eq, uncurry_eq]
    ext n z
    obtain ⟨k, _, f⟩ := z
    -- The uncurried unit law evaluates the action of the unit simplex on a value.
    change ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
      (η[G].app n PUnit.unit, f)) = ((ihom.ev K).app Y.X).app n (k, f)
    rw [ev_cotensorAction]
    have h := congr_hom (NatTrans.congr_app (ModObj.one_smul_self G Y.X) n)
    exact h (PUnit.unit, _)
  mul_smul := by
    apply uncurry_injective
    rw [uncurry_eq, uncurry_eq]
    ext n z
    obtain ⟨k, ⟨g, h⟩, f⟩ := z
    -- Express the two parenthesizations of the action on the three input simplices.
    change ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
      (μ[G].app n (g, h), f)) =
      ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
        (g, (cotensorAction K Y).app n (h, f)))
    rw [ev_cotensorAction, ev_cotensorAction, ev_cotensorAction]
    have e := congr_hom (NatTrans.congr_app (ModObj.mul_smul_self G Y.X) n)
    exact e ((g, h), _)

variable {Y}

/-- Equivariance of a map into a cotensor is tested by evaluation at all simplices. -/
theorem cotensor_equivariance_iff {X : SSet.{u}} (action : ModObj G X)
    (f : X ⟶ (ihom K).obj Y.X) :
    action.smul ≫ f = G ◁ f ≫ cotensorAction K Y ↔
      ∀ n (g : G.obj n) (x : X.obj n) (k : K.obj n),
        (uncurry f).app n (k, action.smul.app n (g, x)) =
          Y.mod.smul.app n (g, (uncurry f).app n (k, x)) := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_eq (G ◁ f ≫ _)]
  constructor
  · intro h n g x k
    have e := congr_hom (NatTrans.congr_app h n)
    exact (e (k, (g, x))).trans (ev_cotensorAction K Y k g (f.app n x))
  · intro h
    ext n z
    obtain ⟨k, g, x⟩ := z
    exact (h n g x k).trans (ev_cotensorAction K Y k g (f.app n x)).symm

/-- Cotensoring by a simplicial set acts on equivariant maps by postcomposition. -/
abbrev cotensor : Mod SSet G ⥤ Mod SSet G where
  obj Y := { X := (ihom K).obj Y.X, mod := cotensorModObj K Y }
  map {Y Z} p := Mod.Hom.mk' ((ihom K).map p.hom) (by
    apply (cotensor_equivariance_iff K (Y := Z) (cotensorModObj K Y) _).mpr
    rw [uncurry_ihom_map]
    intro n g f k
    have h := congr_hom (NatTrans.congr_app p.isModHom.smul_hom n)
    exact (congrArg (p.hom.app n) (ev_cotensorAction K Y k g f)).trans (h (g, _)))
  map_id Y := Mod.hom_ext _ _ ((ihom K).map_id Y.X)
  map_comp f g := Mod.hom_ext _ _ ((ihom K).map_comp f.hom g.hom)

/-- Precomposition in the parameter is equivariant. -/
abbrev cotensorPre {K L : SSet.{u}} (i : K ⟶ L) : cotensor (G := G) L ⟶ cotensor K where
  app Y := Mod.Hom.mk' ((pre i).app Y.X) (by
    apply (cotensor_equivariance_iff K (Y := Y) (cotensorModObj L Y) _).mpr
    intro n g f k
    have e := congr_hom (NatTrans.congr_app (id_tensor_pre_app_comp_ev i Y.X) n)
    exact ((e (k, (cotensorAction L Y).app n (g, f))).trans
      (ev_cotensorAction L Y (i.app n k) g f)).trans
        (congrArg (fun y ↦ Y.mod.smul.app n (g, y)) (e (k, f)).symm))
  naturality _ _ p := Mod.hom_ext _ _ ((pre i).naturality p.hom)

/-- The cotensor bifunctor for simplicial actions. -/
abbrev cotensorFunctor : SSet.{u}ᵒᵖ ⥤ Mod SSet G ⥤ Mod SSet G where
  obj K := cotensor K.unop
  map i := cotensorPre i.unop
  map_id K := by
    ext Y : 2
    apply Mod.hom_ext
    exact NatTrans.congr_app (internalHom.map_id K) Y.X
  map_comp i j := by
    ext Y : 2
    apply Mod.hom_ext
    exact NatTrans.congr_app (internalHom.map_comp i j) Y.X

/-- The tensor bifunctor, with the action retained on the left factor. -/
abbrev tensorFunctor : SSet.{u} ⥤ Mod SSet G ⥤ Mod SSet G where
  obj K := Mod.tensorRight K
  map i :=
    { app Y := (Mod.tensorLeft Y).map i
      naturality _ _ p := Mod.hom_ext _ _ (whisker_exchange p.hom i) }
  map_id _ := NatTrans.ext (funext fun Y ↦ (Mod.tensorLeft Y).map_id _)
  map_comp i j := NatTrans.ext (funext fun Y ↦ (Mod.tensorLeft Y).map_comp i j)

variable {X : Mod SSet G}

/-- Transpose an equivariant map from a tensor to an equivariant map into a cotensor. -/
def cotensorCurry (f : (Mod.tensorRight K).obj X ⟶ Y) : X ⟶ (cotensor K).obj Y :=
  Mod.Hom.mk' (curry ((β_ K X.X).hom ≫ f.hom)) (by
    apply (cotensor_equivariance_iff K (Y := Y) X.mod _).mpr
    rw [uncurry_curry]
    intro n g x k
    have h := f.isModHom.smul_hom
    rw [Mod.tensorLeft_smul] at h
    have e := congr_hom (NatTrans.congr_app h n)
    exact e (g, (x, k)))

/-- Uncurrying an equivariant map gives an equivariant map from the tensor. -/
def cotensorUncurry (f : X ⟶ (cotensor K).obj Y) : (Mod.tensorRight K).obj X ⟶ Y :=
  Mod.Hom.mk' ((β_ K X.X).inv ≫ uncurry f.hom) (by
    rw [Mod.tensorLeft_smul]
    ext n z
    obtain ⟨g, x, k⟩ := z
    exact (cotensor_equivariance_iff K (Y := Y) X.mod f.hom).mp
      f.isModHom.smul_hom n g x k)

/-- The underlying map of a transpose curries after swapping the factors. -/
@[simp]
lemma cotensorCurry_hom (f : (Mod.tensorRight K).obj X ⟶ Y) :
    (cotensorCurry K f).hom = curry ((β_ K X.X).hom ≫ f.hom) := (rfl)

/-- The underlying map of the inverse transpose uncurries and swaps the factors. -/
@[simp]
lemma cotensorUncurry_hom (f : X ⟶ (cotensor K).obj Y) :
    (cotensorUncurry K f).hom = (β_ K X.X).inv ≫ uncurry f.hom := (rfl)

/-- The tensor-cotensor bijection on equivariant maps. -/
def cotensorHomEquiv (X Y : Mod SSet G) :
    ((Mod.tensorRight K).obj X ⟶ Y) ≃ (X ⟶ (cotensor K).obj Y) where
  toFun := cotensorCurry K
  invFun := cotensorUncurry K
  left_inv f := by
    apply Mod.hom_ext
    rw [cotensorUncurry_hom, cotensorCurry_hom, uncurry_curry, Iso.inv_hom_id_assoc]
  right_inv f := by
    apply Mod.hom_ext
    rw [cotensorCurry_hom, cotensorUncurry_hom, Iso.hom_inv_id_assoc, curry_uncurry]

/-- The forward bijection curries the underlying map with the parameter on the left. -/
@[simp]
lemma cotensorHomEquiv_apply_hom (X Y : Mod SSet G) (f : (Mod.tensorRight K).obj X ⟶ Y) :
    (cotensorHomEquiv K X Y f).hom = curry ((β_ K X.X).hom ≫ f.hom) :=
  cotensorCurry_hom K f

/-- The inverse bijection restores the parameter on the right after uncurrying. -/
@[simp]
lemma cotensorHomEquiv_symm_apply_hom (X Y : Mod SSet G) (f : X ⟶ (cotensor K).obj Y) :
    ((cotensorHomEquiv K X Y).symm f).hom = (β_ K X.X).inv ≫ uncurry f.hom :=
  cotensorUncurry_hom K f

private lemma tensorRight_map_hom (f : X ⟶ Y) :
    ((Mod.tensorRight K).map f).hom = f.hom ▷ K := (rfl)

private lemma tensorLeft_map_hom {K L : SSet.{u}} (i : K ⟶ L) :
    ((Mod.tensorLeft X).map i).hom = X.X ◁ i := (rfl)

private lemma cotensor_map_hom (f : X ⟶ Y) :
    ((cotensor K).map f).hom = (ihom K).map f.hom := (rfl)

/-- Tensoring by `K` is left adjoint to the pointwise cotensor by `K`. -/
def cotensorAdjunction : Mod.tensorRight (A := G) K ⊣ cotensor K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cotensorHomEquiv K
      homEquiv_naturality_left_symm := by
        intro X Y Z f g
        apply Mod.hom_ext
        rw [cotensorHomEquiv_symm_apply_hom, Mod.comp_hom', Mod.comp_hom',
          cotensorHomEquiv_symm_apply_hom, tensorRight_map_hom, uncurry_natural_left,
          BraidedCategory.braiding_inv_naturality_left_assoc]
      homEquiv_naturality_right := by
        intro X Y Z f g
        apply Mod.hom_ext
        rw [cotensorHomEquiv_apply_hom, Mod.comp_hom', Mod.comp_hom',
          cotensorHomEquiv_apply_hom, cotensor_map_hom, ← Category.assoc, curry_natural_right] }

/-- The adjunction uses the tensor-cotensor bijection. -/
@[simp]
lemma cotensorAdjunction_homEquiv (X Y : Mod SSet G) :
    (cotensorAdjunction K).homEquiv X Y = cotensorHomEquiv K X Y := by
  rw [cotensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit transposes the symmetry of the two tensor factors. -/
@[simp]
lemma cotensorAdjunction_unit_app_hom (X : Mod SSet G) :
    ((cotensorAdjunction K).unit.app X).hom = curry (β_ K X.X).hom := by
  rw [← Adjunction.homEquiv_id, cotensorAdjunction_homEquiv, cotensorHomEquiv_apply_hom,
    Mod.id_hom', Category.comp_id]

/-- The counit swaps the factors and evaluates. -/
@[simp]
lemma cotensorAdjunction_counit_app_hom (Y : Mod SSet G) :
    ((cotensorAdjunction K).counit.app Y).hom =
      (β_ K ((ihom K).obj Y.X)).inv ≫ (ihom.ev K).app Y.X := by
  rw [← Adjunction.homEquiv_symm_id, cotensorAdjunction_homEquiv,
    cotensorHomEquiv_symm_apply_hom, Mod.id_hom', uncurry_eq]
  simp

private lemma cotensorFunctor_map_app_hom {K L : SSet.{u}} (i : K ⟶ L) (Y : Mod SSet G) :
    ((cotensorFunctor.map i.op).app Y).hom = (pre i).app Y.X := (rfl)

private lemma tensorFunctor_map_app {K L : SSet.{u}} (i : K ⟶ L) (X : Mod SSet G) :
    (tensorFunctor.map i).app X = (Mod.tensorLeft X).map i := (rfl)

/-- The tensor-cotensor adjunction is natural in the simplicial parameter. -/
def cotensorAdjunction₂ : tensorFunctor (G := G) ⊣₂ cotensorFunctor :=
  ParametrizedAdjunction.mk' (fun K ↦ cotensorAdjunction K) (by
    intro K L i X Y f
    rw [cotensorAdjunction_homEquiv, cotensorAdjunction_homEquiv]
    apply Mod.hom_ext
    rw [cotensorHomEquiv_apply_hom, Mod.comp_hom', Mod.comp_hom',
      cotensorHomEquiv_apply_hom, cotensorFunctor_map_app_hom, tensorFunctor_map_app,
      tensorLeft_map_hom, curry_pre_app, BraidedCategory.braiding_naturality_left_assoc])

/-- Simplicial sets of equivariant maps, contravariant in the source via the mate of
the tensor map. -/
abbrev mappingFunctor : (Mod SSet G)ᵒᵖ ⥤ Mod SSet G ⥤ SSet where
  obj M := Mod.ihom M.unop
  map f := conjugateEquiv (Mod.ihomAdjunction _) (Mod.ihomAdjunction _)
    (tensorFunctor.flip.map f.unop)
  map_id M := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    exact conjugateEquiv_id _
  map_comp f g := by
    rw [unop_comp, Functor.map_comp]
    exact (conjugateEquiv_comp _ _ _ _ _).symm

/-- Restricting an equivariant map along `f` acts by precomposition on its underlying map. -/
@[reassoc (attr := simp)]
lemma mappingFunctor_map_comp_ihomι {M M' : Mod SSet G} (f : M ⟶ M') (N : Mod SSet G) :
    (mappingFunctor.map f.op).app N ≫ Mod.ihomι M N =
      Mod.ihomι M' N ≫ (pre f.hom).app N.X := by
  have h := congrArg Mod.Hom.hom (conjugateEquiv_counit
    (Mod.ihomAdjunction M') (Mod.ihomAdjunction M) (tensorFunctor.flip.map f) N)
  rw [Mod.comp_hom', Mod.comp_hom', tensorLeft_map_hom,
    Mod.ihomAdjunction_counit_app_hom, Mod.ihomAdjunction_counit_app_hom] at h
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app]
  exact h

/-- The tensor-mapping-space adjunction is natural in the source action. -/
def mappingAdjunction₂ : (tensorFunctor (G := G)).flip ⊣₂ mappingFunctor where
  adj M := Mod.ihomAdjunction M
  unit_whiskerRight_map {M N} f := by
    apply NatTrans.ext
    funext K
    exact (unit_conjugateEquiv (Mod.ihomAdjunction N) (Mod.ihomAdjunction M)
      (tensorFunctor.flip.map f) K).symm

end SSet.SimplicialAction
