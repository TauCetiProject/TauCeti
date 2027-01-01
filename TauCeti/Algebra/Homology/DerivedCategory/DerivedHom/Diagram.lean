/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.LinearHomComplex.Diagram
public import Mathlib.CategoryTheory.Linear.Yoneda
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived Hom out of a diagram of complexes

Let `C` be an `R`-linear abelian category with K-injective resolutions, and let `F : T ⥤ C(C)` be a
diagram of cochain complexes. For an object `M` of the derived category `D(C)`, the objects
`RHom(F t, M)` of `D(R)` form a presheaf on `T` with values in `D(R)`. This file lifts it to an
object of the derived category of presheaves of `R`-modules on `T`, functorially in `M`: the complex
of presheaves `t ↦ Hom^•(F t, I)` (`TauCeti.linearHomComplexDiagram`), for `I` the K-injective
replacement of `M`. The lift is needed to apply derived functors of the diagram, such as an exact
colimit over `T`.

Its value at `t` is `RHom(F t, M)`, naturally in `t`, and its cohomology in degree `n` is the
presheaf `t ↦ Hom(F t, M⟦n⟧)` of morphisms in `D(C)`.

## Main definitions

* `TauCeti.derivedHomDiagram R F`: the functor `M ↦ (t ↦ RHom(F t, M))` between derived categories.
* `TauCeti.derivedHomDiagramCompEvaluationIso R F t`: its value at `t` is `RHom(F t, -)`.
* `TauCeti.homologyDerivedHomDiagramIso R F M n`: its cohomology is `t ↦ Hom(F t, M⟦n⟧)`.

## Main results

* `TauCeti.derivedHomDiagramCompEvaluationIso_hom_app_naturality`: the identification of the values
  is natural in `t`.
* `TauCeti.homologyDerivedHomDiagramIso_hom_app` and
  `TauCeti.homologyDerivedHomDiagramIso_hom_naturality`: the description of the cohomology is given
  at `t` by `TauCeti.derivedHomHomologyLinearEquiv`, and it is natural in `M`.
-/

public section

open CategoryTheory DerivedCategory Opposite Limits

namespace TauCeti

universe t w' w₁ w v u v₁ u₁

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] {T : Type u₁} [Category.{v₁} T]

section Abelian

variable [Abelian C] [Linear R C] [HasKInjectiveResolutions C] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)] [HasDerivedCategory.{w₁} (Tᵒᵖ ⥤ ModuleCat.{v} R)]
  (F : T ⥤ CochainComplex C ℤ)

/-- **Derived Hom out of a diagram.** For a diagram `F` of complexes indexed by `T`, the functor
`M ↦ (t ↦ RHom(F t, M))` from the derived category of `C` to that of presheaves of `R`-modules
on `T`. It is computed by linear Hom complexes into the K-injective replacement of `M`. -/
-- Exposed, like `derivedHom`: the values are in the image of `Qh` only through this definition.
@[expose]
noncomputable def derivedHomDiagram : DerivedCategory C ⥤ DerivedCategory (Tᵒᵖ ⥤ ModuleCat.{v} R) :=
  kInjectiveReplacement C ⋙ linearHomComplexDiagramHomotopyFunctor R F ⋙ Qh

/-- The value at `t` of `TauCeti.derivedHomDiagram R F` is the functor `RHom(F t, -)`. -/
noncomputable def derivedHomDiagramCompEvaluationIso (t : T) :
    derivedHomDiagram R F ⋙ ((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj (op t)).mapDerivedCategory ≅
      (derivedHom R C).obj (op (Q.obj (F.obj t))) :=
  Functor.isoWhiskerLeft (kInjectiveReplacement C)
    (Functor.isoWhiskerLeft (linearHomComplexDiagramHomotopyFunctor R F)
        ((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj (op t)).mapDerivedCategoryFactorsh ≪≫
      Functor.isoWhiskerRight
        (linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t) Qh) ≪≫
    (derivedHomQObjIso R (F.obj t)).symm

/-- At `M`, the identification of the value of `TauCeti.derivedHomDiagram R F` at `t` is the
comparison of the derived functor of evaluation at `t` with evaluation of complexes, followed by
the comparison of `Hom^•(F t, I)` with `RHom(F t, M)` for `I` the K-injective replacement
of `M`. -/
lemma derivedHomDiagramCompEvaluationIso_hom_app (t : T) (M : DerivedCategory C) :
    (derivedHomDiagramCompEvaluationIso R F t).hom.app M =
      ((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj (op t)).mapDerivedCategoryFactorsh.hom.app
          ((linearHomComplexDiagramHomotopyFunctor R F).obj ((kInjectiveReplacement C).obj M)) ≫
        Qh.map ((linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t).hom.app
          ((kInjectiveReplacement C).obj M)) ≫
        (derivedHomQObjIso R (F.obj t)).inv.app M :=
  -- The value of `derivedHomDiagram R F` at `M` is by definition in the image of `Qh`.
  Category.assoc _ _ _

/-- The identification of the values of `TauCeti.derivedHomDiagram R F` is natural: for
`g : t ⟶ t'`, the restriction map from the value at `t'` to the value at `t` is precomposition with
`F.map g`. -/
@[reassoc]
theorem derivedHomDiagramCompEvaluationIso_hom_app_naturality {t t' : T} (g : t ⟶ t')
    (M : DerivedCategory C) :
    (NatTrans.mapDerivedCategory ((evaluation Tᵒᵖ (ModuleCat.{v} R)).map g.op)).app
        ((derivedHomDiagram R F).obj M) ≫ (derivedHomDiagramCompEvaluationIso R F t).hom.app M =
      (derivedHomDiagramCompEvaluationIso R F t').hom.app M ≫
        ((derivedHom R C).map (Q.map (F.map g)).op).app M := by
  rw [derivedHomDiagramCompEvaluationIso_hom_app, derivedHomDiagramCompEvaluationIso_hom_app]
  have h := derivedHomQObjIso_hom_app_naturality_left R (F.map g) M
  have h' : Qh.map (((linearHomComplexHomotopyFunctor R C).map
          ((HomotopyCategory.quotient C _).map (F.map g)).op).app
            ((kInjectiveReplacement C).obj M)) ≫
        (derivedHomQObjIso R (F.obj t)).inv.app M =
      (derivedHomQObjIso R (F.obj t')).inv.app M ≫
        ((derivedHom R C).map (Q.map (F.map g)).op).app M := by
    rw [← cancel_epi ((derivedHomQObjIso R (F.obj t')).hom.app M), ← reassoc_of% h]
    simp
  have h₁ := congrArg (Qh.map ·) <|
    linearHomComplexDiagramHomotopyFunctorCompEvaluationIso_hom_app_naturality R F g
      ((kInjectiveReplacement C).obj M)
  have h₂ := NatTrans.mapDerivedCategory_app_Qh_obj_comp_mapDerivedCategoryFactorsh_hom_app
    ((evaluation Tᵒᵖ (ModuleCat.{v} R)).map g.op)
    ((linearHomComplexDiagramHomotopyFunctor R F).obj ((kInjectiveReplacement C).obj M))
  simp only [Functor.map_comp] at h₁
  -- By definition `(derivedHomDiagram R F).obj M` is in the image of `Qh`, as `h₂` requires.
  refine (reassoc_of% h₂) _ |>.trans ?_
  rw [reassoc_of% h₁, h']
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Abelian

section Homology

variable [Abelian C] [Linear R C] [HasKInjectiveResolutions C] [HasDerivedCategory.{v} C]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)] [HasDerivedCategory.{w₁} (Tᵒᵖ ⥤ ModuleCat.{v} R)]
  (F : T ⥤ CochainComplex C ℤ)

/-- The value at `t` of the isomorphism `TauCeti.homologyDerivedHomDiagramIso`. -/
private noncomputable def homologyDerivedHomDiagramAppIso (M : DerivedCategory C) (n : ℤ)
    (t : Tᵒᵖ) :
    ((homologyFunctor (Tᵒᵖ ⥤ ModuleCat.{v} R) n).obj ((derivedHomDiagram R F).obj M)).obj t ≅
      ((F ⋙ Q).op ⋙ (linearYoneda R (DerivedCategory C)).obj (M⟦n⟧)).obj t :=
  (((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj t).mapDerivedCategoryCompHomologyFunctorIso n).symm.app
      ((derivedHomDiagram R F).obj M) ≪≫
    (homologyFunctor _ n).mapIso ((derivedHomDiagramCompEvaluationIso R F t.unop).app M) ≪≫
    (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t.unop)) M n).toModuleIso

private theorem homologyDerivedHomDiagramAppIso_hom_naturality (M : DerivedCategory C) (n : ℤ)
    {t t' : Tᵒᵖ} (g : t ⟶ t') :
    ((homologyFunctor (Tᵒᵖ ⥤ ModuleCat.{v} R) n).obj ((derivedHomDiagram R F).obj M)).map g ≫
        (homologyDerivedHomDiagramAppIso R F M n t').hom =
      (homologyDerivedHomDiagramAppIso R F M n t).hom ≫
        ((F ⋙ Q).op ⋙ (linearYoneda R (DerivedCategory C)).obj (M⟦n⟧)).map g := by
  have h₁ : ((homologyFunctor (Tᵒᵖ ⥤ ModuleCat.{v} R) n).obj
        ((derivedHomDiagram R F).obj M)).map g ≫ (((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj
          t').mapDerivedCategoryCompHomologyFunctorIso n).inv.app _ =
      (((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj
          t).mapDerivedCategoryCompHomologyFunctorIso n).inv.app _ ≫
        (homologyFunctor _ n).map ((NatTrans.mapDerivedCategory
          ((evaluation Tᵒᵖ (ModuleCat.{v} R)).map g)).app ((derivedHomDiagram R F).obj M)) := by
    rw [← Iso.app_inv, ← Iso.app_inv, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (NatTrans.homologyFunctor_map_mapDerivedCategory_app
      ((evaluation Tᵒᵖ (ModuleCat.{v} R)).map g) ((derivedHomDiagram R F).obj M) n).symm
  have h₂ := congrArg ((homologyFunctor (ModuleCat.{v} R) n).map ·) <|
    derivedHomDiagramCompEvaluationIso_hom_app_naturality R F g.unop M
  have h₃ : (homologyFunctor _ n).map (((derivedHom R C).map (Q.map (F.map g.unop)).op).app M) ≫
        (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t'.unop)) M n).toModuleIso.hom =
      (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t.unop)) M n).toModuleIso.hom ≫
        ((linearYoneda R (DerivedCategory C)).obj (M⟦n⟧)).map (Q.map (F.map g.unop)).op :=
    ModuleCat.hom_ext <| LinearMap.ext <|
      derivedHomHomologyLinearEquiv_naturality_left R (Q.map (F.map g.unop)) M n
  simp only [Functor.map_comp] at h₂
  refine (reassoc_of% h₁) _ |>.trans ?_
  refine (congrArg (_ ≫ ·) ((reassoc_of% h₂) _ |>.trans (congrArg (_ ≫ ·) h₃))).trans ?_
  simp only [homologyDerivedHomDiagramAppIso, Iso.trans_hom, Category.assoc]
  -- The two sides differ by unfolding `Iso.app` and `Functor.mapIso`.
  rfl

/-- The cohomology in degree `n` of `t ↦ RHom(F t, M)` is the presheaf `t ↦ Hom(F t, M⟦n⟧)` of
morphisms in the derived category. -/
noncomputable def homologyDerivedHomDiagramIso (M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor (Tᵒᵖ ⥤ ModuleCat.{v} R) n).obj ((derivedHomDiagram R F).obj M) ≅
      (F ⋙ Q).op ⋙ (linearYoneda R (DerivedCategory C)).obj (M⟦n⟧) :=
  NatIso.ofComponents (homologyDerivedHomDiagramAppIso R F M n)
    (homologyDerivedHomDiagramAppIso_hom_naturality R F M n)

/-- At `t`, the description of the cohomology of `t ↦ RHom(F t, M)` identifies the value of the
cohomology with `Hⁿ(RHom(F t, M))`, and this with `Hom(F t, M⟦n⟧)` through
`TauCeti.derivedHomHomologyLinearEquiv`. -/
theorem homologyDerivedHomDiagramIso_hom_app (M : DerivedCategory C) (n : ℤ) (t : Tᵒᵖ) :
    (homologyDerivedHomDiagramIso R F M n).hom.app t =
      (((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj
          t).mapDerivedCategoryCompHomologyFunctorIso n).inv.app ((derivedHomDiagram R F).obj M) ≫
        (homologyFunctor _ n).map ((derivedHomDiagramCompEvaluationIso R F t.unop).hom.app M) ≫
          (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t.unop)) M n).toModuleIso.hom :=
  (rfl)

/-- The description of the cohomology of `t ↦ RHom(F t, M)` is natural in `M`: a morphism
`g : M ⟶ M'` acts by composition with `g⟦n⟧`. -/
@[reassoc]
theorem homologyDerivedHomDiagramIso_hom_naturality {M M' : DerivedCategory C} (g : M ⟶ M')
    (n : ℤ) :
    (homologyFunctor _ n).map ((derivedHomDiagram R F).map g) ≫
        (homologyDerivedHomDiagramIso R F M' n).hom =
      (homologyDerivedHomDiagramIso R F M n).hom ≫
        Functor.whiskerLeft (F ⋙ Q).op ((linearYoneda R (DerivedCategory C)).map (g⟦n⟧')) := by
  ext t : 2
  have h₁ := (((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj
    t).mapDerivedCategoryCompHomologyFunctorIso n).inv.naturality ((derivedHomDiagram R F).map g)
  have h₂ := congrArg ((homologyFunctor (ModuleCat.{v} R) n).map ·) <|
    (derivedHomDiagramCompEvaluationIso R F t.unop).hom.naturality g
  have h₃ : (homologyFunctor _ n).map (((derivedHom R C).obj (op (Q.obj (F.obj t.unop)))).map g) ≫
        (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t.unop)) M' n).toModuleIso.hom =
      (derivedHomHomologyLinearEquiv R (Q.obj (F.obj t.unop)) M n).toModuleIso.hom ≫
        ((linearYoneda R (DerivedCategory C)).map (g⟦n⟧')).app (op (Q.obj (F.obj t.unop))) :=
    ModuleCat.hom_ext <| LinearMap.ext <|
      derivedHomHomologyLinearEquiv_naturality_right R (Q.obj (F.obj t.unop)) g n
  simp only [Functor.map_comp, Functor.comp_map, evaluation_obj_map] at h₁ h₂
  simp only [NatTrans.comp_app, homologyDerivedHomDiagramIso_hom_app, Functor.whiskerLeft_app,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  -- The two sides differ only in writing `(F ⋙ Q).op.obj t` as `op (Q.obj (F.obj t.unop))`.
  rfl

end Homology

end TauCeti
