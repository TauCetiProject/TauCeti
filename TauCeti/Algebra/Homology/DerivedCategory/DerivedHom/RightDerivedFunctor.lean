/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
import TauCeti.CategoryTheory.ObjectProperty.Shift

/-!
# Right derived functors on derived Hom complexes

Let `F : C ⥤ D` be an `R`-linear functor between abelian `R`-linear categories in which every
cochain complex has a K-injective replacement, and let `RF` be its right derived functor
`CategoryTheory.Functor.rightDerivedFunctor`, computed on K-injective replacements. This file
constructs the map of derived Hom complexes

`TauCeti.derivedHomRightDerivedFunctorMap R F L N : RHom(L, N) ⟶ RHom(RF L, RF N)` in `D(R)`.

On the K-injective replacements `I(L)` and `I(N)` it applies `F` to the `R`-linear Hom complex
`Hom^•(I(L), I(N))`. On `n`-th cohomology it is `g ↦ RF g ≫ (RF N⟦n⟧ ≅ (RF N)⟦n⟧)` for
`g : L ⟶ N⟦n⟧`
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap`), so its composite
with a map `ε : RF N ⟶ M` is an isomorphism as soon as composing `RF g` with `ε⟦n⟧` is a bijection
in every degree (`TauCeti.isIso_derivedHomRightDerivedFunctorMap_comp`). It is natural in `L` and
`N` (`TauCeti.derivedHomRightDerivedFunctorMap_naturality_left`,
`TauCeti.derivedHomRightDerivedFunctorMap_naturality_right`).

This applies to an adjunction `RF ⊣ G` between full subcategories `P` of `D(C)` and `P'` of
`D(D)`, with `P` stable under the shifts: `TauCeti.derivedHomAdjunctionIso` is the resulting
isomorphism `RHom(L, G K) ≅ RHom(RF L, K)`, which on cohomology is the adjunction bijection
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom`), naturally in `L` and `K`
(`TauCeti.derivedHomAdjunctionIso_hom_naturality_left`,
`TauCeti.derivedHomAdjunctionIso_hom_naturality_right`). For the right adjoint of
total direct image of quasi-coherent complexes on schemes this is global duality
(`AlgebraicGeometry.Scheme.Hom.globalDuality`).

## References

* [Stacks Project, Lemma 48.3.6](https://stacks.math.columbia.edu/tag/0A9Q), of which global
  duality is the form on global sections.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Opposite

namespace TauCeti

universe t t' w' w v u u'

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {D : Type u'} [Category.{v} D] [Abelian D] [Linear R D]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  [HasDerivedCategory.{w'} (ModuleCat.{v} R)]

variable (F : C ⥤ D) [F.Additive] [F.Linear R]

/-- `F` applied to the Hom complex `Hom^•(I(L), I(N))` of the K-injective replacements of `L` and
`N`, in the derived category. -/
private def auxMap₁ (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      Qh.obj (((linearHomComplexHomotopyFunctor R D).obj (op ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)))).obj
          ((HomotopyCategory.quotient D _).obj
            ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))) :=
  Qh.map ((HomotopyCategory.quotient _ _).map (linearHomComplexMap R F
    ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as))

/-- The map `RHom(L, N) ⟶ RHom(F(I(L)), F(I(N)))` induced by `F` on the Hom complex of the
K-injective replacements `I(L)` and `I(N)`: it applies `F` to `Hom^•(I(L), I(N))`, and identifies
`Hom^•(F(I(L)), F(I(N)))` with `RHom(F(I(L)), F(I(N)))` through the K-injective replacement of
`F(I(N))` and the unit of the K-injective replacement of `F(I(L))`. -/
private def auxMap (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      ((derivedHom R D).obj (op (Qh.obj ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as))))).obj
          (Qh.obj ((HomotopyCategory.quotient D _).obj
            ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))) :=
  auxMap₁ R F L N ≫
    linearHomComplexPostcompUnit R ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as))
      ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
    inv (derivedHomPrecompUnit R ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as))
      (Qh.obj ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))))

private lemma derivedHomHomologyLinearEquiv_auxMap (L N : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj N)) :
    derivedHomHomologyLinearEquiv R _ _ n (((homologyFunctor _ n).map (auxMap R F L N)).hom z) =
      Qh.map ((F.mapHomotopyCategory _).map (linearHomComplexHomologyLinearEquiv R
          ((kInjectiveReplacement C).obj L).as ((kInjectiveReplacement C).obj N).as n
            (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z)) ≫
        (HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as)) ≫
        Qh.map (((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient D _).obj
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) := by
  let w := ((homologyFunctor _ n).map (auxMap₁ R F L N)).hom z
  -- `auxMap₁` is the image of `linearHomComplexMap` under `Qh`, and
  -- `homologyQhIso_hom_naturality_apply` applies `ConcreteCategory.hom`, which is
  -- `ModuleCat.Hom.hom` by definition.
  have hw : ((homologyQhIso (ModuleCat.{v} R) n).hom.app (CochainComplex.linearHomComplex R
      ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)
      ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))).hom w =
      (HomologicalComplex.homologyMap (linearHomComplexMap R F ((kInjectiveReplacement C).obj L).as
        ((kInjectiveReplacement C).obj N).as) n).hom
        (((homologyQhIso (ModuleCat.{v} R) n).hom.app _).hom z) :=
    homologyQhIso_hom_naturality_apply _ n z
  refine (derivedHomHomologyLinearEquiv_Qh_obj_apply R
    ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)
    ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as) n _ w ?_).trans ?_
  · rw [← ModuleCat.comp_apply, ← Functor.map_comp, auxMap, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Functor.map_comp, ModuleCat.comp_apply]
  · rw [hw, linearHomComplexHomologyLinearEquiv_homologyMap_linearHomComplexMap]

/-- The identification `RF L ≅ F(I(L))` of
`CategoryTheory.Functor.rightDerivedFunctorIsoKInjectiveReplacement`, with `F(I(L))` written as the
class of the complex obtained by applying `F` to `I(L)`, which is how it appears in `auxMap`. -/
private def objIso (L : DerivedCategory C) :
    F.rightDerivedFunctor.obj L ≅ Qh.obj ((HomotopyCategory.quotient D _).obj
      ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)) :=
  F.rightDerivedFunctorIsoKInjectiveReplacement.app L

omit [HasKInjectiveResolutions D] in
private lemma objIso_inv (L : DerivedCategory C) :
    (objIso F L).inv = F.rightDerivedFunctorUnith.app ((kInjectiveReplacement C).obj L) ≫
      F.rightDerivedFunctor.map ((kInjectiveReplacementAdjunction C).counit.app L) :=
  F.rightDerivedFunctorIsoKInjectiveReplacement_inv_app L

/-- The map `RHom(L, N) ⟶ RHom(RF L, RF N)` induced by the right derived functor `RF` of an
`R`-linear functor `F`. On the K-injective replacements `I(L)` and `I(N)` it applies `F` to the
`R`-linear Hom complex, `Hom^•(I(L), I(N)) ⟶ Hom^•(F(I(L)), F(I(N)))`, and identifies the target
with `RHom(RF L, RF N)` through `RF L ≅ F(I(L))` and `RF N ≅ F(I(N))`
(`CategoryTheory.Functor.rightDerivedFunctorIsoKInjectiveReplacement`). -/
def derivedHomRightDerivedFunctorMap (L N : DerivedCategory C) :
    ((derivedHom R C).obj (op L)).obj N ⟶
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).obj
        (F.rightDerivedFunctor.obj N) :=
  auxMap R F L N ≫ ((derivedHom R D).map (objIso F L).hom.op).app _ ≫
    ((derivedHom R D).obj _).map (objIso F N).inv

/-- `auxMap` is natural in the second variable: for a chain map `g'` representing the map of
K-injective replacements induced by `g`, it commutes with `F g'` on the target. -/
private lemma auxMap_naturality_right (L : DerivedCategory C) {N N' : DerivedCategory C}
    (g : N ⟶ N')
    (g' : ((kInjectiveReplacement C).obj N).as ⟶ ((kInjectiveReplacement C).obj N').as)
    (hg' : (HomotopyCategory.quotient C _).map g' = (kInjectiveReplacement C).map g) :
    ((derivedHom R C).obj (op L)).map g ≫ auxMap R F L N' =
      auxMap R F L N ≫ ((derivedHom R D).obj (op (Qh.obj ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as))))).map
          (Qh.map ((HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex _).map g'))) := by
  let X := (HomotopyCategory.quotient D _).obj
    ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)
  let h := (HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex _).map g')
  have h₁ : ((derivedHom R C).obj (op L)).map g ≫ auxMap₁ R F L N' =
      auxMap₁ R F L N ≫ Qh.map (((linearHomComplexHomotopyFunctor R D).obj (op X)).map h) := by
    have hc := congrArg (fun φ ↦ Qh.map ((HomotopyCategory.quotient _ _).map φ))
      (linearHomComplexPostcomp_linearHomComplexMap R F ((kInjectiveReplacement C).obj L).as g')
    simp only [Functor.map_comp] at hc
    rw [derivedHom_obj_map, ← hg']
    -- `hc` writes the K-injective replacement `I(L)` as the class of its underlying complex, and
    -- the linear Hom functor on a class of chain maps as the class of the postcomposition.
    exact hc
  have h₃ : inv (derivedHomPrecompUnit R X (Qh.obj ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)))) ≫
      ((derivedHom R D).obj (op (Qh.obj X))).map (Qh.map h) =
        Qh.map (((linearHomComplexHomotopyFunctor R D).obj (op X)).map
          ((kInjectiveReplacement D).map (Qh.map h))) ≫
        inv (derivedHomPrecompUnit R X (Qh.obj ((HomotopyCategory.quotient D _).obj
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N').as)))) := by
    rw [IsIso.inv_comp_eq, derivedHomPrecompUnit_naturality_right_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [auxMap, auxMap]
  simp only [Category.assoc]
  rw [h₃, linearHomComplexPostcompUnit_naturality_right_assoc, reassoc_of% h₁]

/-- `auxMap` is natural in the first variable: for a chain map `f'` representing the map of
K-injective replacements induced by `f`, it commutes with `F f'` on the source. -/
private lemma auxMap_naturality_left {L L' : DerivedCategory C} (f : L' ⟶ L)
    (f' : ((kInjectiveReplacement C).obj L').as ⟶ ((kInjectiveReplacement C).obj L).as)
    (hf' : (HomotopyCategory.quotient C _).map f' = (kInjectiveReplacement C).map f)
    (N : DerivedCategory C) :
    ((derivedHom R C).map f.op).app N ≫ auxMap R F L' N =
      auxMap R F L N ≫ ((derivedHom R D).map (Qh.map ((HomotopyCategory.quotient D _).map
        ((F.mapHomologicalComplex _).map f'))).op).app (Qh.obj ((HomotopyCategory.quotient D _).obj
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))) := by
  let Y := (HomotopyCategory.quotient D _).obj
    ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)
  let h := (HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex _).map f')
  have h₁ : ((derivedHom R C).map f.op).app N ≫ auxMap₁ R F L' N =
      auxMap₁ R F L N ≫ Qh.map (((linearHomComplexHomotopyFunctor R D).map h.op).app Y) := by
    have hc := congrArg (fun φ ↦ Qh.map ((HomotopyCategory.quotient _ _).map φ))
      (linearHomComplexPrecomp_linearHomComplexMap R F f' ((kInjectiveReplacement C).obj N).as)
    simp only [Functor.map_comp] at hc
    rw [derivedHom_map_app, ← hf']
    -- As in `auxMap_naturality_right`, `hc` writes `I(N)` as the class of its underlying complex,
    -- and the linear Hom functor on a class of chain maps as the class of the precomposition.
    exact hc
  have h₃ : inv (derivedHomPrecompUnit R ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L).as)) (Qh.obj Y)) ≫
      ((derivedHom R D).map (Qh.map h).op).app (Qh.obj Y) =
        Qh.map (((linearHomComplexHomotopyFunctor R D).map h.op).app _) ≫
        inv (derivedHomPrecompUnit R ((HomotopyCategory.quotient D _).obj
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj L').as)) (Qh.obj Y)) := by
    rw [IsIso.inv_comp_eq, ← derivedHomPrecompUnit_naturality_left_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [auxMap, auxMap]
  simp only [Category.assoc]
  rw [h₃, linearHomComplexPostcompUnit_naturality_left_assoc, reassoc_of% h₁]

/-- `derivedHomRightDerivedFunctorMap` is natural in the second variable. -/
@[reassoc]
theorem derivedHomRightDerivedFunctorMap_naturality_right (L : DerivedCategory C)
    {N N' : DerivedCategory C} (g : N ⟶ N') :
    ((derivedHom R C).obj (op L)).map g ≫ derivedHomRightDerivedFunctorMap R F L N' =
      derivedHomRightDerivedFunctorMap R F L N ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).map
          (F.rightDerivedFunctor.map g) := by
  obtain ⟨g', hg'⟩ :=
    (HomotopyCategory.quotient C _).map_surjective ((kInjectiveReplacement C).map g)
  have hN : Qh.map ((HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex _).map g')) ≫
      (objIso F N').inv = (objIso F N).inv ≫ F.rightDerivedFunctor.map g := by
    rw [← Functor.mapHomotopyCategory_map, hg']
    exact F.rightDerivedFunctorIsoKInjectiveReplacement.inv.naturality g
  rw [derivedHomRightDerivedFunctorMap, derivedHomRightDerivedFunctorMap,
    reassoc_of% (auxMap_naturality_right R F L g g' hg')]
  simp only [Category.assoc]
  rw [NatTrans.naturality_assoc, ← Functor.map_comp, hN, Functor.map_comp]

/-- `derivedHomRightDerivedFunctorMap` is natural in the first variable. -/
@[reassoc]
theorem derivedHomRightDerivedFunctorMap_naturality_left {L L' : DerivedCategory C} (f : L' ⟶ L)
    (N : DerivedCategory C) :
    ((derivedHom R C).map f.op).app N ≫ derivedHomRightDerivedFunctorMap R F L' N =
      derivedHomRightDerivedFunctorMap R F L N ≫
        ((derivedHom R D).map (F.rightDerivedFunctor.map f).op).app
          (F.rightDerivedFunctor.obj N) := by
  obtain ⟨f', hf'⟩ :=
    (HomotopyCategory.quotient C _).map_surjective ((kInjectiveReplacement C).map f)
  have hL : (objIso F L').hom ≫ Qh.map ((HomotopyCategory.quotient D _).map
      ((F.mapHomologicalComplex _).map f')) = F.rightDerivedFunctor.map f ≫ (objIso F L).hom := by
    rw [← Functor.mapHomotopyCategory_map, hf']
    exact (F.rightDerivedFunctorIsoKInjectiveReplacement.hom.naturality f).symm
  rw [derivedHomRightDerivedFunctorMap, derivedHomRightDerivedFunctorMap,
    reassoc_of% (auxMap_naturality_left R F f f' hf' N)]
  simp only [Category.assoc]
  rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← op_comp, hL,
    op_comp, Functor.map_comp, NatTrans.comp_app_assoc]

omit [HasKInjectiveResolutions D] in
/-- The commutation of `F(I(N))` with the shift, followed by the shift of `F(I(N)) ≅ RF N`, is the
comparison `F ⟶ RF` on the shifted replacement followed by the commutation of `RF` with the
shift. -/
private lemma shift_comm_objIso_inv (N : DerivedCategory C) (n : ℤ) :
    Qh.map ((HomotopyCategory.quotient D _).map
        ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as)) ≫
      Qh.map (((HomotopyCategory.quotient D _).commShiftIso n).hom.app
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
      (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient D _).obj
        ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (objIso F N).inv⟦n⟧' =
    F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C _).obj
        (((kInjectiveReplacement C).obj N).as⟦n⟧)) ≫
      F.rightDerivedFunctor.map (shiftKInjectiveReplacementIso N n).hom ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  have hc : F.rightDerivedFunctorUnith.app (((kInjectiveReplacement C).obj N)⟦n⟧) ≫
      F.rightDerivedFunctor.map ((Qh.commShiftIso n).hom.app ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app (Qh.obj ((kInjectiveReplacement C).obj N)) =
      Qh.map (((F.mapHomotopyCategory _).commShiftIso n).hom.app
          ((kInjectiveReplacement C).obj N)) ≫
        (Qh.commShiftIso n).hom.app ((F.mapHomotopyCategory _).obj
          ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctorUnith.app ((kInjectiveReplacement C).obj N))⟦n⟧' := by
    have h := NatTrans.shift_app_comm F.rightDerivedFunctorUnith n ((kInjectiveReplacement C).obj N)
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
    exact h.symm
  have hu : F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient C _).obj
        (((kInjectiveReplacement C).obj N).as⟦n⟧)) ≫
      F.rightDerivedFunctor.map (Qh.map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app
        ((kInjectiveReplacement C).obj N).as)) =
      Qh.map ((F.mapHomotopyCategory _).map
          (((HomotopyCategory.quotient C _).commShiftIso n).hom.app
            ((kInjectiveReplacement C).obj N).as)) ≫
        F.rightDerivedFunctorUnith.app (((kInjectiveReplacement C).obj N)⟦n⟧) :=
    (F.rightDerivedFunctorUnith.naturality _).symm
  have hnat : F.rightDerivedFunctor.map (((kInjectiveReplacementAdjunction C).counit.app N :
        Qh.obj ((kInjectiveReplacement C).obj N) ⟶ N)⟦n⟧') ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N =
      (F.rightDerivedFunctor.commShiftIso n).hom.app (Qh.obj ((kInjectiveReplacement C).obj N)) ≫
        (F.rightDerivedFunctor.map ((kInjectiveReplacementAdjunction C).counit.app N))⟦n⟧' :=
    F.rightDerivedFunctor.commShiftIso_hom_naturality _ n
  have hq := F.mapHomotopyCategory_map_quotient_commShiftIso_hom_app n
    ((kInjectiveReplacement C).obj N).as
  rw [Functor.mapHomologicalComplex_commShiftIso_eq] at hq
  rw [← Qh.map_comp_assoc, ← hq, shiftKInjectiveReplacementIso_hom, objIso_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnat, reassoc_of% hu, reassoc_of% hc]
  -- The two sides differ in writing the K-injective replacement `I(N)` as the class of its
  -- underlying complex, which agree by structure eta, and `F(I(N))` as `F` applied to the complex,
  -- which is how `Functor.mapHomotopyCategory` is defined on objects.
  rfl

omit [HasKInjectiveResolutions D] in
/-- Conjugating the image under `F` of a morphism `a : I(L) ⟶ I(N)[n]` of the homotopy category by
`RF L ≅ F(I(L))` and `RF N ≅ F(I(N))` gives `RF` of the morphism `L ⟶ N⟦n⟧` that `a` represents. -/
private lemma objIso_hom_comp (L N : DerivedCategory C) (n : ℤ)
    (a : (HomotopyCategory.quotient C _).obj ((kInjectiveReplacement C).obj L).as ⟶
      (HomotopyCategory.quotient C _).obj (((kInjectiveReplacement C).obj N).as⟦n⟧)) :
    ((objIso F L).hom ≫
        Qh.map ((F.mapHomotopyCategory _).map a ≫ (HomotopyCategory.quotient D _).map
          ((F.mapCochainComplexShiftIso n).hom.app ((kInjectiveReplacement C).obj N).as)) ≫
        Qh.map (((HomotopyCategory.quotient D _).commShiftIso n).hom.app
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as)) ≫
        (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient D _).obj
          ((F.mapHomologicalComplex _).obj ((kInjectiveReplacement C).obj N).as))) ≫
        (objIso F N).inv⟦n⟧' =
      F.rightDerivedFunctor.map ((((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫
        Qh.map a) ≫ (shiftKInjectiveReplacementIso N n).hom) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  have h₁ : F.rightDerivedFunctor.map
      (((asIso (kInjectiveReplacementAdjunction C).counit).app L).inv ≫ Qh.map a) =
        (objIso F L).hom ≫ Qh.map ((F.mapHomotopyCategory _).map a) ≫
          F.rightDerivedFunctorUnith.app _ := by
    rw [← Iso.inv_comp_eq, objIso_inv, Category.assoc, ← Functor.map_comp, ← Category.assoc,
      Iso.app_inv, asIso_inv, NatIso.isIso_inv_app, IsIso.hom_inv_id, Category.id_comp]
    -- The naturality of the comparison `F ⟶ RF` along `a`, whose source is `I(L)` written as the
    -- class of its underlying complex; the two agree by structure eta.
    exact (F.rightDerivedFunctorUnith.naturality a).symm
  rw [F.rightDerivedFunctor.map_comp (_ ≫ _), h₁]
  simp only [Functor.map_comp, Category.assoc]
  rw [← shift_comm_objIso_inv]

/-- The `n`-th cohomology of `derivedHomRightDerivedFunctorMap`: under the identifications of
`Hⁿ RHom(L, N)` with `L ⟶ N⟦n⟧` and of `Hⁿ RHom(RF L, RF N)` with `RF L ⟶ (RF N)⟦n⟧`
(`TauCeti.derivedHomHomologyLinearEquiv`), it sends `g` to `RF g` followed by the commutation of
`RF` with the shift. -/
theorem derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap
    (L N : DerivedCategory C) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj (((derivedHom R C).obj (op L)).obj N)) :
    derivedHomHomologyLinearEquiv R _ _ n
        (((homologyFunctor _ n).map (derivedHomRightDerivedFunctorMap R F L N)).hom z) =
      F.rightDerivedFunctor.map (derivedHomHomologyLinearEquiv R L N n z) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N := by
  rw [derivedHomRightDerivedFunctorMap, Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, derivedHomHomologyLinearEquiv_naturality_right,
    derivedHomHomologyLinearEquiv_naturality_left, derivedHomHomologyLinearEquiv_auxMap,
    derivedHomHomologyLinearEquiv_apply]
  exact objIso_hom_comp F L N n _

/-- Let `ε : RF N ⟶ M` be such that, for every `n`, composing `RF g` for `g : L ⟶ N⟦n⟧` with
`ε⟦n⟧` is a bijection `(L ⟶ N⟦n⟧) ≃ (RF L ⟶ M⟦n⟧)`. Then the map `RHom(L, N) ⟶ RHom(RF L, M)`
obtained from `derivedHomRightDerivedFunctorMap` by composing with `ε` is an isomorphism. -/
theorem isIso_derivedHomRightDerivedFunctorMap_comp {L N : DerivedCategory C}
    {M : DerivedCategory D} (ε : F.rightDerivedFunctor.obj N ⟶ M)
    (hε : ∀ n : ℤ, Function.Bijective fun g : L ⟶ N⟦n⟧ ↦
      F.rightDerivedFunctor.map g ≫ (F.rightDerivedFunctor.commShiftIso n).hom.app N ≫ ε⟦n⟧') :
    IsIso (derivedHomRightDerivedFunctorMap R F L N ≫
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).map ε) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑(derivedHomHomologyLinearEquiv R _ _ n) ∘
      ((homologyFunctor _ n).map (derivedHomRightDerivedFunctorMap R F L N ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L))).map ε)) =
      (fun g : L ⟶ N⟦n⟧ ↦ F.rightDerivedFunctor.map g ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app N ≫ ε⟦n⟧') ∘
        ⇑(derivedHomHomologyLinearEquiv R L N n) := by
    ext z
    simp only [Function.comp_apply, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      derivedHomHomologyLinearEquiv_naturality_right,
      derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap, Category.assoc]
  have hb := (hε n).comp (derivedHomHomologyLinearEquiv R L N n).bijective
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff' (derivedHomHomologyLinearEquiv R _ _ n).bijective _).1 hb

section Adjunction

variable {P : ObjectProperty (DerivedCategory C)} {P' : ObjectProperty (DerivedCategory D)}
  [P.IsStableUnderShift ℤ]
  {hF : ∀ X : P.FullSubcategory, P' (F.rightDerivedFunctor.obj X.obj)}
  {G : P'.FullSubcategory ⥤ P.FullSubcategory}
  (adj : P'.lift (P.ι ⋙ F.rightDerivedFunctor) hF ⊣ G)

/-- **The derived Hom complexes of an adjunction `RF ⊣ G`.** For an adjunction between full
subcategories of the derived categories, the source one stable under the shifts, whose left adjoint
is the right derived functor `RF` of an `R`-linear functor `F`, `RHom(L, G K) ≅ RHom(RF L, K)` in
`D(R)`.
The isomorphism is `derivedHomRightDerivedFunctorMap` followed by the counit `RF (G K) ⟶ K`; on
cohomology it is the adjunction bijection `(L ⟶ (G K)⟦n⟧) ≃ (RF L ⟶ K⟦n⟧)`
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom`). -/
def derivedHomAdjunctionIso (L : P.FullSubcategory) (K : P'.FullSubcategory) :
    ((derivedHom R C).obj (op L.obj)).obj (G.obj K).obj ≅
      ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).obj K.obj :=
  have := isIso_derivedHomRightDerivedFunctorMap_comp R F
    (L := L.obj) (N := (G.obj K).obj) (M := K.obj) (P'.ι.map (adj.counit.app K))
    (adj.bijective_map_comp_shift_map_counit L K)
  asIso (derivedHomRightDerivedFunctorMap R F L.obj (G.obj K).obj ≫
    ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).map
      (P'.ι.map (adj.counit.app K)))

/-- The isomorphism `RHom(L, G K) ≅ RHom(RF L, K)` is `derivedHomRightDerivedFunctorMap` followed
by the counit of the adjunction. -/
lemma derivedHomAdjunctionIso_hom (L : P.FullSubcategory) (K : P'.FullSubcategory) :
    (derivedHomAdjunctionIso R F adj L K).hom =
      derivedHomRightDerivedFunctorMap R F L.obj (G.obj K).obj ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).map
          (P'.ι.map (adj.counit.app K)) :=
  (rfl)

/-- On `n`-th cohomology, `RHom(L, G K) ≅ RHom(RF L, K)` sends `g : L ⟶ (G K)⟦n⟧` to `RF g`
followed by the commutation of `RF` with the shift and the shifted counit `RF (G K)⟦n⟧ ⟶ K⟦n⟧`. -/
theorem derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom (L : P.FullSubcategory)
    (K : P'.FullSubcategory) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{v} R) n).obj
      (((derivedHom R C).obj (op L.obj)).obj (G.obj K).obj)) :
    derivedHomHomologyLinearEquiv R _ _ n
        (((homologyFunctor _ n).map (derivedHomAdjunctionIso R F adj L K).hom).hom z) =
      F.rightDerivedFunctor.map (derivedHomHomologyLinearEquiv R _ _ n z) ≫
        (F.rightDerivedFunctor.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧' := by
  rw [derivedHomAdjunctionIso_hom, Functor.map_comp, ModuleCat.comp_apply,
    derivedHomHomologyLinearEquiv_naturality_right,
    derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap, Category.assoc]

/-- The isomorphism `RHom(L, G K) ≅ RHom(RF L, K)` is natural in `L`. -/
@[reassoc]
theorem derivedHomAdjunctionIso_hom_naturality_left {L L' : P.FullSubcategory} (f : L' ⟶ L)
    (K : P'.FullSubcategory) :
    ((derivedHom R C).map (P.ι.map f).op).app (G.obj K).obj ≫
        (derivedHomAdjunctionIso R F adj L' K).hom =
      (derivedHomAdjunctionIso R F adj L K).hom ≫
        ((derivedHom R D).map (F.rightDerivedFunctor.map (P.ι.map f)).op).app K.obj := by
  rw [derivedHomAdjunctionIso_hom, derivedHomAdjunctionIso_hom,
    derivedHomRightDerivedFunctorMap_naturality_left_assoc R F (L := L.obj) (L' := L'.obj)
      (P.ι.map f), Category.assoc]
  -- The naturality of `derivedHom` in its first variable, at the counit; its target `K` is
  -- written `P'.ι.obj K` in the counit and `K.obj` in the statement.
  exact congrArg (_ ≫ ·) (NatTrans.naturality _ _).symm

/-- The isomorphism `RHom(L, G K) ≅ RHom(RF L, K)` is natural in `K`. -/
@[reassoc]
theorem derivedHomAdjunctionIso_hom_naturality_right (L : P.FullSubcategory)
    {K K' : P'.FullSubcategory} (k : K ⟶ K') :
    ((derivedHom R C).obj (op L.obj)).map (P.ι.map (G.map k)) ≫
        (derivedHomAdjunctionIso R F adj L K').hom =
      (derivedHomAdjunctionIso R F adj L K).hom ≫
        ((derivedHom R D).obj (op (F.rightDerivedFunctor.obj L.obj))).map (P'.ι.map k) := by
  have hk := congrArg P'.ι.map (adj.counit.naturality k)
  simp only [Functor.map_comp, Functor.comp_map, Functor.id_map,
    ObjectProperty.ι_obj_lift_map] at hk
  rw [derivedHomAdjunctionIso_hom, derivedHomAdjunctionIso_hom,
    derivedHomRightDerivedFunctorMap_naturality_right_assoc R F L.obj (N := (G.obj K).obj)
      (N' := (G.obj K').obj) (P.ι.map (G.map k)), Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, hk]

end Adjunction

end TauCeti
