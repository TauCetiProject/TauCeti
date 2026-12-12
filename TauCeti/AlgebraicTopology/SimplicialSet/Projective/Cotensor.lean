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
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj MonoidalClosed
open ConcreteCategory Opposite

universe u

namespace SSet.Projective

variable {G : SSet.{u}} [MonObj G] (K : SSet.{u}) (Y : Mod SSet G)

/-- The action on a cotensor, by pointwise action on values. -/
def cotensorAction : G ⊗ ((ihom K).obj Y.X) ⟶ ((ihom K).obj Y.X) :=
  curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
    (ihom.ev K).app Y.X) ≫ Y.mod.smul)

/-- Evaluation at a simplex commutes with the pointwise action. -/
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
    change ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
      (μ[G].app n (g, h), f)) =
      ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
        (g, (cotensorAction K Y).app n (h, f)))
    rw [ev_cotensorAction, ev_cotensorAction, ev_cotensorAction]
    have e := congr_hom (NatTrans.congr_app (ModObj.mul_smul_self G Y.X) n)
    exact e ((g, h), _)

variable {Y}

/-- Cotensoring by a simplicial set acts on equivariant maps by postcomposition. -/
abbrev cotensor : Mod SSet G ⥤ Mod SSet G where
  obj Y := { X := (ihom K).obj Y.X, mod := cotensorModObj K Y }
  map {Y Z} p := Mod.Hom.mk' ((ihom K).map p.hom) (by
    change cotensorAction K Y ≫ (ihom K).map p.hom =
      G ◁ (ihom K).map p.hom ≫ cotensorAction K Z
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_eq, uncurry_eq]
    ext n z
    obtain ⟨k, g, f⟩ := z
    change p.hom.app n (((ihom.ev K).app Y.X).app n
      (k, (cotensorAction K Y).app n (g, f))) =
      ((ihom.ev K).app Z.X).app n (k, (cotensorAction K Z).app n
        (g, ((ihom K).map p.hom).app n f))
    rw [ev_cotensorAction, ev_cotensorAction]
    have h := congr_hom (NatTrans.congr_app p.isModHom.smul_hom n)
    have e := congr_hom (NatTrans.congr_app (ihom.ev_naturality K p.hom) n)
    exact (h (g, _)).trans (congrArg (fun y ↦ Z.mod.smul.app n (g, y)) (e (k, f)).symm))
  map_id Y := Mod.hom_ext _ _ ((ihom K).map_id Y.X)
  map_comp f g := Mod.hom_ext _ _ ((ihom K).map_comp f.hom g.hom)

/-- Precomposition in the parameter is equivariant. -/
abbrev cotensorPre {K L : SSet.{u}} (i : K ⟶ L) : cotensor (G := G) L ⟶ cotensor K where
  app Y := Mod.Hom.mk' ((pre i).app Y.X) (by
    change cotensorAction L Y ≫ (pre i).app Y.X = G ◁ (pre i).app Y.X ≫ cotensorAction K Y
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_eq, uncurry_eq]
    ext n z
    obtain ⟨k, g, f⟩ := z
    change ((ihom.ev L).app Y.X).app n (i.app n k, (cotensorAction L Y).app n (g, f)) =
      ((ihom.ev K).app Y.X).app n (k, (cotensorAction K Y).app n
        (g, ((pre i).app Y.X).app n f))
    rw [ev_cotensorAction, ev_cotensorAction]
    have e := congr_hom (NatTrans.congr_app (id_tensor_pre_app_comp_ev i Y.X) n)
    exact congrArg (fun y ↦ Y.mod.smul.app n (g, y)) (e (k, f)).symm)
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

/-- Equivariance of a map into a cotensor is tested by evaluation at all simplices. -/
theorem cotensor_equivariance_iff (f : X.X ⟶ (ihom K).obj Y.X) :
    X.mod.smul ≫ f = G ◁ f ≫ cotensorAction K Y ↔
      ∀ n (g : G.obj n) (x : X.X.obj n) (k : K.obj n),
        (uncurry f).app n (k, X.mod.smul.app n (g, x)) =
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

/-- Transpose an equivariant map from a tensor to an equivariant map into a cotensor. -/
abbrev cotensorCurry (f : (Mod.tensorRight K).obj X ⟶ Y) : X ⟶ (cotensor K).obj Y :=
  Mod.Hom.mk' (curry ((β_ K X.X).hom ≫ f.hom)) (by
    apply (cotensor_equivariance_iff K (X := X) (Y := Y) _).mpr
    rw [uncurry_curry]
    intro n g x k
    have h := f.isModHom.smul_hom
    rw [Mod.tensorLeft_smul] at h
    have e := congr_hom (NatTrans.congr_app h n)
    exact e (g, (x, k)))

/-- Uncurrying an equivariant map gives an equivariant map from the tensor. -/
abbrev cotensorUncurry (f : X ⟶ (cotensor K).obj Y) : (Mod.tensorRight K).obj X ⟶ Y :=
  Mod.Hom.mk' ((β_ K X.X).inv ≫ uncurry f.hom) (by
    rw [Mod.tensorLeft_smul]
    ext n z
    obtain ⟨g, x, k⟩ := z
    exact (cotensor_equivariance_iff K (X := X) (Y := Y) f.hom).mp
      f.isModHom.smul_hom n g x k)

/-- The tensor-cotensor bijection on equivariant maps. -/
def cotensorHomEquiv (X Y : Mod SSet G) :
    ((Mod.tensorRight K).obj X ⟶ Y) ≃ (X ⟶ (cotensor K).obj Y) where
  toFun := cotensorCurry K
  invFun := cotensorUncurry K
  left_inv f := by
    apply Mod.hom_ext
    change (β_ K X.X).inv ≫ uncurry (curry ((β_ K X.X).hom ≫ f.hom)) = _
    rw [uncurry_curry, Iso.inv_hom_id_assoc]
  right_inv f := by
    apply Mod.hom_ext
    change curry ((β_ K X.X).hom ≫ (β_ K X.X).inv ≫ uncurry f.hom) = _
    rw [Iso.hom_inv_id_assoc, curry_uncurry]

/-- Tensoring by `K` is left adjoint to the pointwise cotensor by `K`. -/
def cotensorAdjunction : Mod.tensorRight (A := G) K ⊣ cotensor K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := cotensorHomEquiv K
      homEquiv_naturality_left_symm := by
        intro X Y Z f g
        apply Mod.hom_ext
        change (β_ K X.X).inv ≫ uncurry (f ≫ g).hom =
          f.hom ▷ K ≫ (β_ K Y.X).inv ≫ uncurry g.hom
        rw [Mod.comp_hom', uncurry_natural_left, BraidedCategory.braiding_inv_naturality_left_assoc]
      homEquiv_naturality_right := by
        intro X Y Z f g
        apply Mod.hom_ext
        change curry ((β_ K X.X).hom ≫ (f ≫ g).hom) =
          curry ((β_ K X.X).hom ≫ f.hom) ≫ (ihom K).map g.hom
        rw [Mod.comp_hom', ← Category.assoc, curry_natural_right] }

/-- The tensor-cotensor adjunction is natural in the simplicial parameter. -/
def cotensorAdjunction₂ : tensorFunctor (G := G) ⊣₂ cotensorFunctor :=
  ParametrizedAdjunction.mk' (fun K ↦ cotensorAdjunction K) (by
    intro K L i X Y f
    rw [cotensorAdjunction, cotensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    apply Mod.hom_ext
    change curry ((β_ K X.X).hom ≫ ((Mod.tensorLeft X).map i ≫ f).hom) =
      curry ((β_ L X.X).hom ≫ f.hom) ≫ (pre i).app Y.X
    rw [Mod.comp_hom', curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]
    rfl)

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

/-- The tensor-mapping-space adjunction is natural in the source action. -/
def mappingAdjunction₂ : (tensorFunctor (G := G)).flip ⊣₂ mappingFunctor where
  adj M := Mod.ihomAdjunction M
  unit_whiskerRight_map {M N} f := by
    apply NatTrans.ext
    funext K
    exact (unit_conjugateEquiv (Mod.ihomAdjunction N) (Mod.ihomAdjunction M)
      (tensorFunctor.flip.map f) K).symm

end SSet.Projective
