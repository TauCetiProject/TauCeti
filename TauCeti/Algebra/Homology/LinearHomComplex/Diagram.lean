/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.Algebra.Homology.LinearHomComplex.Homotopy
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-!
# The linear Hom complex out of a diagram of complexes

Let `C` be an `R`-linear preadditive category and `F : T ⥤ C(C)` a diagram of cochain complexes. For
a complex `M`, the linear Hom complexes `Hom^•(F t, M)` form a complex of presheaves of `R`-modules
on `T`. It is functorial in `M`, and homotopic maps `M ⟶ M'` induce homotopic maps, so the
construction descends to homotopy categories.

## Main definitions

* `TauCeti.linearHomComplexDiagram R F`: the functor sending `M` to the complex of presheaves
  `t ↦ Hom^•(F t, M)`.
* `TauCeti.linearHomComplexDiagramHomotopy`: the homotopy induced by a homotopy in `M`.
* `TauCeti.linearHomComplexDiagramHomotopyFunctor R F`: the functor on homotopy categories.
* `TauCeti.linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t`: its value at `t` is
  `Hom^•(F t, M)`, naturally in `M` and, by
  `TauCeti.linearHomComplexDiagramHomotopyFunctorCompEvaluationIso_hom_app_naturality`, in `t`.
-/

public section

open CategoryTheory CochainComplex Opposite

namespace TauCeti

universe w v u v₁ u₁

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] {T : Type u₁} [Category.{v₁} T]
  [Preadditive C] [Linear R C] (F : T ⥤ CochainComplex C ℤ)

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
  -- Below, the terms, differentials and maps of `linearHomComplexDiagram R F` are evaluated at `t`
  -- by definition (`Functor.asHomologicalComplex_d_app`, `Functor.asHomologicalComplexMap_f_app`).
  -- `rw` and `simp` cannot use these lemmas, because the types of the components mention the terms.
  zero i j hij := by
    ext t : 2
    exact (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).zero i j hij
  comm i := by
    ext t : 2
    have hc := (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hc ⊢
    exact hc

/-- At `t`, the homotopy `TauCeti.linearHomComplexDiagramHomotopy` is the homotopy between maps of
linear Hom complexes out of `F t`. -/
@[simp]
lemma linearHomComplexDiagramHomotopy_hom_app {M M' : CochainComplex C ℤ} {ψ ψ' : M ⟶ M'}
    (h : Homotopy ψ ψ') (i j : ℤ) (t : Tᵒᵖ) :
    ((linearHomComplexDiagramHomotopy R F h).hom i j).app t =
      (linearHomComplexPostcompHomotopy R (F.obj t.unop) h).hom i j :=
  (rfl)

/-- The functor `M ↦ (t ↦ Hom^•(F t, M))` on homotopy categories. -/
-- Exposed: the lemmas below on its values and on the evaluation isomorphism equate morphisms whose
-- sources and targets agree only through this definition, so they do not typecheck without it.
@[expose]
def linearHomComplexDiagramHomotopyFunctor :
    HomotopyCategory C (.up ℤ) ⥤ HomotopyCategory (Tᵒᵖ ⥤ ModuleCat.{v} R) (.up ℤ) :=
  CategoryTheory.Quotient.lift _ (linearHomComplexDiagram R F ⋙ HomotopyCategory.quotient _ _)
    fun _ _ _ _ ⟨h⟩ ↦ HomotopyCategory.eq_of_homotopy _ _ (linearHomComplexDiagramHomotopy R F h)

/-- The value of `linearHomComplexDiagramHomotopyFunctor R F` on the class of a complex. -/
@[simp]
lemma linearHomComplexDiagramHomotopyFunctor_obj (M : CochainComplex C ℤ) :
    (linearHomComplexDiagramHomotopyFunctor R F).obj ((HomotopyCategory.quotient C _).obj M) =
      (HomotopyCategory.quotient _ _).obj ((linearHomComplexDiagram R F).obj M) :=
  (rfl)

/-- The value of `linearHomComplexDiagramHomotopyFunctor R F` on the class of a map of complexes. -/
@[simp]
lemma linearHomComplexDiagramHomotopyFunctor_map {M M' : CochainComplex C ℤ} (ψ : M ⟶ M') :
    (linearHomComplexDiagramHomotopyFunctor R F).map ((HomotopyCategory.quotient C _).map ψ) =
      (HomotopyCategory.quotient _ _).map ((linearHomComplexDiagram R F).map ψ) :=
  (rfl)

/-- At `t`, the complex of diagrams is `Hom^•(F t, M)`. -/
def linearHomComplexDiagramHomotopyFunctorCompEvaluationIso (t : T) :
    linearHomComplexDiagramHomotopyFunctor R F ⋙
        ((evaluation Tᵒᵖ (ModuleCat.{v} R)).obj (op t)).mapHomotopyCategory (.up ℤ) ≅
      (linearHomComplexHomotopyFunctor R C).obj
        (op ((HomotopyCategory.quotient C _).obj (F.obj t))) :=
  Quotient.natIsoLift _ (Iso.refl _)

/-- On the class of a complex `M`, the evaluation at `t` of the complex of diagrams is equal to the
class of `Hom^•(F t, M)`, and the comparison is the identity. -/
@[simp]
lemma linearHomComplexDiagramHomotopyFunctorCompEvaluationIso_hom_app_quotient_obj (t : T)
    (M : CochainComplex C ℤ) :
    (linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t).hom.app
        ((HomotopyCategory.quotient C _).obj M) =
      𝟙 ((HomotopyCategory.quotient _ _).obj (linearHomComplex R (F.obj t) M)) :=
  (rfl)

/-- The inverse comparison is the identity on the class of a complex as well. -/
@[simp]
lemma linearHomComplexDiagramHomotopyFunctorCompEvaluationIso_inv_app_quotient_obj (t : T)
    (M : CochainComplex C ℤ) :
    (linearHomComplexDiagramHomotopyFunctorCompEvaluationIso R F t).inv.app
        ((HomotopyCategory.quotient C _).obj M) =
      𝟙 ((HomotopyCategory.quotient _ _).obj (linearHomComplex R (F.obj t) M)) :=
  (rfl)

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

end TauCeti
