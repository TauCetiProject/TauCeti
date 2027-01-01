/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived Hom out of a diagram of complexes

Let `C` be an `R`-linear abelian category with K-injective resolutions, and let `F : T ⥤ C(C)` be a
diagram of cochain complexes. For an object `M` of the derived category `D(C)`, the objects
`RHom(F t, M)` of `D(R)` form a presheaf on `T` with values in `D(R)`. This file lifts it to an
object of the derived category of presheaves of `R`-modules on `T`, functorially in `M`: the complex
of presheaves `t ↦ Hom^•(F t, I)`, for `I` the K-injective replacement of `M`. The lift is needed to
apply derived functors of the diagram, such as an exact colimit over `T`.

Its value at `t` is `RHom(F t, M)`, naturally in `t`, and its cohomology in degree `n` is the
presheaf `t ↦ Hom(F t, M⟦n⟧)` of morphisms in `D(C)`.

## Main definitions

* `TauCeti.linearHomComplexDiagram R F`: the complex of presheaves `t ↦ Hom^•(F t, M)`, as a functor
  of the complex `M`, and `TauCeti.linearHomComplexDiagramHomotopyFunctor R F` on homotopy
  categories.
* `TauCeti.derivedHomDiagram R F`: the functor `M ↦ (t ↦ RHom(F t, M))` between derived categories.
* `TauCeti.derivedHomDiagramCompEvaluationIso R F t`: its value at `t` is `RHom(F t, -)`.
* `TauCeti.homologyDerivedHomDiagramIso R F M n`: its cohomology is `t ↦ Hom(F t, M⟦n⟧)`.

## Main results

* `TauCeti.derivedHomDiagramCompEvaluationIso_hom_app_naturality`: the identification of the values
  is natural in `t`.
-/

public section

open CategoryTheory CochainComplex.HomComplex DerivedCategory Opposite Limits

namespace TauCeti

universe t w' w₁ w v u v₁ u₁

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] {T : Type u₁} [Category.{v₁} T]

section Preadditive

variable [Preadditive C] [Linear R C] (F : T ⥤ CochainComplex C ℤ)

/-- For a diagram `F` of cochain complexes and a complex `M`, the complex of diagrams of
`R`-modules `t ↦ Hom^•(F t, M)`, as a functor of `M`. -/
@[expose, simps]
def linearHomComplexDiagram :
    CochainComplex C ℤ ⥤ CochainComplex (Tᵒᵖ ⥤ ModuleCat.{v} R) ℤ where
  obj M := (F.op ⋙ (linearHomComplexFunctor R).flip.obj M).asHomologicalComplex
  map ψ := Functor.asHomologicalComplexMap
    (Functor.whiskerLeft F.op ((linearHomComplexFunctor R).flip.map ψ))

/-- A homotopy between maps of complexes `M ⟶ M'` induces a homotopy between the maps of complexes
of diagrams `t ↦ Hom^•(F t, M)`. -/
def linearHomComplexDiagramHomotopy {M M' : CochainComplex C ℤ} {ψ ψ' : M ⟶ M'}
    (h : Homotopy ψ ψ') :
    Homotopy ((linearHomComplexDiagram R F).map ψ) ((linearHomComplexDiagram R F).map ψ') where
  hom i j :=
    { app t := (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).hom i j
      naturality t t' f :=
        linearHomComplexPrecomp_f_comp_linearHomComplexPostcompHomotopy_hom R (F.map f.unop) h i j }
  zero i j hij := by
    ext t : 2
    exact (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).zero i j hij
  comm i := by
    ext t : 2
    exact (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).comm i

/-- The functor `M ↦ (t ↦ Hom^•(F t, M))` on homotopy categories. -/
@[expose]
def linearHomComplexDiagramHomotopyFunctor :
    HomotopyCategory C (.up ℤ) ⥤ HomotopyCategory (Tᵒᵖ ⥤ ModuleCat.{v} R) (.up ℤ) :=
  CategoryTheory.Quotient.lift _ (linearHomComplexDiagram R F ⋙ HomotopyCategory.quotient _ _)
    fun _ _ _ _ ⟨h⟩ ↦ HomotopyCategory.eq_of_homotopy _ _ (linearHomComplexDiagramHomotopy R F h)

/-- At `t`, the complex of diagrams is `Hom^•(F t, M)`. -/
def linearHomComplexDiagramHomotopyFunctorCompEvaluationIso (t : T) :
    linearHomComplexDiagramHomotopyFunctor R F ⋙
        ((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj (op t)).mapHomotopyCategory (.up ℤ) ≅
      (linearHomComplexHomotopyFunctor R C).obj
        (op ((HomotopyCategory.quotient C _).obj (F.obj t))) :=
  Quotient.natIsoLift _ (Iso.refl _)

/-- The evaluations of the complex of diagrams `t ↦ Hom^•(F t, M)` are compared with the complexes
`Hom^•(F t, M)` naturally in `t`. -/
@[reassoc]
theorem linearHomComplexDiagramHomotopyFunctorCompEvaluationIso_hom_app_naturality {t t' : T}
    (g : t ⟶ t') (M : HomotopyCategory C (.up ℤ)) :
    (NatTrans.mapHomotopyCategory ((evaluation Tᵒᵖ (ModuleCat.{v} R)).map g.op) (.up ℤ)).app
        ((linearHomComplexDiagramHomotopyFunctor R F).obj M) ≫
      (linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t).hom.app M =
    (linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t').hom.app M ≫
      ((linearHomComplexHomotopyFunctor R C).map
        ((HomotopyCategory.quotient C _).map (F.map g)).op).app M := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  -- Both comparisons are identities by definition, and both remaining maps are the class of
  -- precomposition with `F.map g`.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Preadditive

section Abelian

variable [Abelian C] [Linear R C] [HasKInjectiveResolutions C] [HasDerivedCategory.{t} C]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)] [HasDerivedCategory.{w₁} (Tᵒᵖ ⥤ ModuleCat.{v} R)]
  (F : T ⥤ CochainComplex C ℤ)

/-- **Derived Hom out of a diagram.** For a diagram `F` of complexes indexed by `T`, the functor
`M ↦ (t ↦ RHom(F t, M))` from the derived category of `C` to that of presheaves of `R`-modules
on `T`. It is computed by linear Hom complexes into the K-injective replacement of `M`. -/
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

private lemma derivedHomDiagramCompEvaluationIso_hom_app (t : T) (M : DerivedCategory C) :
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

end Homology

end TauCeti
