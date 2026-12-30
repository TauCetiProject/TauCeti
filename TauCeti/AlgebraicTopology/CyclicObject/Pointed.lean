/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ReducedFree
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Whiskering
import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# Cyclic pointed sets

This file describes the cyclic operator and the extra degeneracy of a cyclic pointed set on
simplices, the signed cyclic operator `T = (-1)ⁿ t` of its reduced free cyclic module on generators,
Connes' operator on its reduced homology, and its reduced cyclic homology.

## Main definitions

* `TauCeti.CyclicObject.reducedCyclicOperator`: the signed cyclic operator on reduced chains.
* `TauCeti.CyclicObject.reducedHomologyB`: Connes' operator on the reduced homology of a cyclic
  pointed set.
* `TauCeti.CyclicObject.reducedCyclicHomology k q`: the reduced cyclic homology of cyclic pointed
  sets. It commutes with coproducts and filtered colimits.
* `TauCeti.CyclicObject.reducedCyclicHomologyObjIso k q X`: it is the cyclic homology of the mixed
  complex of the reduced free cyclic module on `X`.

## Main results

* `TauCeti.CyclicObject.reducedHomologyB_homologyπ`: Connes' operator on reduced homology sends the
  class of a cycle `c` to the class of `(1 - T) s N c`.
* `TauCeti.CyclicObject.reducedHomologyB_naturality`,
  `TauCeti.CyclicObject.reducedHomologyB_reducedHomologyB`: Connes' operator on reduced homology is
  natural and squares to zero.
* `TauCeti.CyclicObject.reducedCyclicHomology_map_eq_zero`: a map to the basepoint is zero on
  reduced cyclic homology.
* `TauCeti.CyclicObject.isZero_reducedCyclicHomology_of_isZero_reducedHomology`: reduced cyclic
  homology vanishes in degree `q` if reduced homology vanishes in the degrees up to `q`.
-/

public section

open CategoryTheory Opposite Simplicial ModuleCat

namespace TauCeti

universe u

namespace CyclicObject

/-- The powers of the cyclic operator of a cyclic pointed set are the iterates of its underlying
map. -/
lemma iterate_t_toFun (X : CyclicObject Pointed.{u}) (n j : ℕ) :
    (X.t n).asHom.toFun^[j] = (X.t n ^ j).asHom.toFun :=
  (hom_coe_pow (fun f : End (X.toSimplicial _⦋n⦌) ↦ f.asHom.toFun)
    (by rw [End.one_asHom, Pointed.Hom.id_toFun'])
    (fun f g ↦ by rw [End.mul_asHom, Pointed.Hom.comp_toFun']) (X.t n) j).symm

/-- The `(n + 1)`-st iterate of the cyclic operator in degree `n` is the identity. -/
lemma iterate_t_toFun_eq_id (X : CyclicObject Pointed.{u}) (n : ℕ) :
    (X.t n).asHom.toFun^[n + 1] = id := by
  rw [X.iterate_t_toFun, X.t_pow, End.one_asHom, Pointed.Hom.id_toFun']

/-- The extra degeneracy of a cyclic pointed set is the last degeneracy followed by the cyclic
operator, on simplices. -/
lemma extraDegeneracy_toFun (X : CyclicObject Pointed.{u}) {n : ℕ} (y : X.toSimplicial _⦋n⦌) :
    (X.extraDegeneracy n).toFun y =
      (X.t (n + 1)).asHom.toFun ((X.toSimplicial.σ (Fin.last n)).toFun y) := by
  rw [extraDegeneracy_def, Pointed.Hom.comp_toFun', Function.comp_apply]

section Operator

variable (k : Type u) [Ring k] (X : CyclicObject Pointed.{u}) {n : ℕ}

/-- The signed cyclic operator of the reduced free cyclic module, as an endomorphism of the reduced
free module on the simplices of degree `n`. -/
noncomputable abbrev reducedCyclicOperator (n : ℕ) :
    Module.End k ((reducedFree k).obj (X.toSimplicial _⦋n⦌)) :=
  ((X.map (reducedFree k)).toPrecyclic.cyclicOperator n).asHom.hom

variable {X}

/-- The signed cyclic operator on generators. -/
@[simp]
lemma reducedCyclicOperator_mk (y : X.toSimplicial _⦋n⦌) :
    X.reducedCyclicOperator k n (reducedFreeMk y) =
      (-1 : k) ^ n • reducedFreeMk ((X.t n).asHom.toFun y) := by
  -- The cyclic operator of `X.map (reducedFree k)` is the image of that of `X` by definition.
  have hT : ((X.map (reducedFree k)).toPrecyclic.cyclicOperator n).asHom =
    (-1 : ℤ) ^ n • (reducedFree k).map (X.t n).asHom := PrecyclicObject.cyclicOperator_asHom _ _
  have ht : ((-1 : ℤ) ^ n • (reducedFree k).map (X.t n).asHom).hom (reducedFreeMk y) =
      (-1 : k) ^ n • reducedFreeMk ((X.t n).asHom.toFun y) := by
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, reducedFree_map_mk, ← Int.cast_smul_eq_zsmul k]
    simp
  exact (congrArg (fun f ↦ f.hom (reducedFreeMk y)) hT).trans ht

/-- The powers of the signed cyclic operator on generators. -/
lemma reducedCyclicOperator_pow_mk (j : ℕ) (y : X.toSimplicial _⦋n⦌) :
    (X.reducedCyclicOperator k n ^ j) (reducedFreeMk y) =
      (-1 : k) ^ (n * j) • reducedFreeMk ((X.t n).asHom.toFun^[j] y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, reducedCyclicOperator_mk, smul_smul,
      Function.iterate_succ_apply', mul_add_one, pow_add]

variable (X) in
/-- Connes' operator on the reduced homology of a cyclic pointed set. -/
-- The reduced homology is that of the reduced free cyclic module by definition.
noncomputable abbrev reducedHomologyB (n : ℕ) :
    (SimplicialObject.reducedHomology k n).obj X.toSimplicial ⟶
      (SimplicialObject.reducedHomology k (n + 1)).obj X.toSimplicial :=
  (X.map (reducedFree k)).homologyB n

/-- Connes' operator on reduced homology sends the class of a cycle `c` to the class of
`(1 - T) s N c`, where `N = 1 + T + ⋯ + Tⁿ` is the norm and `s` is the extra degeneracy. -/
lemma reducedHomologyB_homologyπ
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (X.map (reducedFree k)).toSimplicial).cycles n)
    (c' : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (X.map (reducedFree k)).toSimplicial).cycles (n + 1))
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (X.map (reducedFree k)).toSimplicial).iCycles (n + 1) c' =
        (1 - X.reducedCyclicOperator k (n + 1)) ((reducedFree k).map (X.extraDegeneracy n)
          (∑ j ∈ Finset.range (n + 1), (X.reducedCyclicOperator k n ^ j)
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (X.map (reducedFree k)).toSimplicial).iCycles n c)))) :
    X.reducedHomologyB k n (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (X.map (reducedFree k)).toSimplicial).homologyπ n c) =
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (X.map (reducedFree k)).toSimplicial).homologyπ (n + 1) c' := by
  have hN := (LinearMap.congr_fun ((X.map (reducedFree k)).toPrecyclic.cyclicNorm_asHom_hom n)
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (X.map (reducedFree k)).toSimplicial).iCycles n c)).trans (LinearMap.sum_apply _ _ _)
  have hT := LinearMap.congr_fun
    ((X.map (reducedFree k)).toPrecyclic.one_sub_cyclicOperator_asHom_hom (n + 1))
  refine homologyB_homologyπ _ c c' (hc.trans ?_)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, map_extraDegeneracy]
  -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition.
  exact ((hT _).trans (congrArg _ (congrArg _ hN))).symm

/-- Connes' operator on reduced homology is natural in the cyclic pointed set. -/
@[reassoc]
lemma reducedHomologyB_naturality {Y : CyclicObject Pointed.{u}} (f : X ⟶ Y) (n : ℕ) :
    (SimplicialObject.reducedHomology k n).map f.toSimplicial ≫ Y.reducedHomologyB k n =
      X.reducedHomologyB k n ≫ (SimplicialObject.reducedHomology k (n + 1)).map f.toSimplicial :=
  -- Reduced homology sends `f` to the map induced by its image under `whiskering`, by definition.
  homologyB_naturality (((whiskering _ _).obj (reducedFree k)).map f) n

variable (X) in
/-- Connes' operator on reduced homology squares to zero. -/
@[reassoc (attr := simp)]
lemma reducedHomologyB_reducedHomologyB (n : ℕ) :
    X.reducedHomologyB k n ≫ X.reducedHomologyB k (n + 1) = 0 :=
  -- The reduced homology is that of the reduced free cyclic module by definition.
  (X.map (reducedFree k)).homologyB_homologyB n

end Operator

section CyclicHomology

open Limits

variable (k : Type u) [Ring k] (q : ℤ)

/-- The reduced cyclic homology in degree `q`, with coefficients in `k`, of a cyclic pointed set:
the cyclic homology of the mixed complex of its reduced free cyclic module. -/
noncomputable def reducedCyclicHomology : CyclicObject Pointed.{u} ⥤ ModuleCat.{u} k :=
  (whiskering _ _).obj (reducedFree k) ⋙ mixedComplexFunctor _ ⋙ MixedComplex.cyclicFunctor _ ⋙
    HomologicalComplex.homologyFunctor _ _ q

/-- The value of reduced cyclic homology at `X` is the cyclic homology of the mixed complex of the
reduced free cyclic module on `X`. -/
noncomputable def reducedCyclicHomologyObjIso (X : CyclicObject Pointed.{u}) :
    (reducedCyclicHomology k q).obj X ≅
      (X.map (reducedFree k)).mixedComplex.cyclic.homology q :=
  Iso.refl _

/-- Reduced cyclic homology sends `f` to the map induced by the map of reduced free cyclic
modules. -/
@[reassoc]
lemma reducedCyclicHomologyObjIso_hom_naturality {X Y : CyclicObject Pointed.{u}} (f : X ⟶ Y) :
    (reducedCyclicHomology k q).map f ≫ (reducedCyclicHomologyObjIso k q Y).hom =
      (reducedCyclicHomologyObjIso k q X).hom ≫ HomologicalComplex.homologyMap
        (MixedComplex.cyclicMap (mixedComplexMap (X := X.map (reducedFree k))
          (Y := Y.map (reducedFree k)) (((whiskering _ _).obj (reducedFree k)).map f))) q :=
  -- `reducedCyclicHomologyObjIso` is the identity, and the map is the induced one by definition.
  (Category.comp_id _).trans (Category.id_comp _).symm

variable {q} in
/-- A morphism of cyclic pointed sets whose values are basepoints induces zero on reduced cyclic
homology. -/
lemma reducedCyclicHomology_map_eq_zero {X Y : CyclicObject Pointed.{u}} {f : X ⟶ Y}
    (h : ∀ (n : ℕ) z, (f.toSimplicial.app (op ⦋n⦌)).toFun z = Pointed.point _) :
    (reducedCyclicHomology k q).map f = 0 := by
  have hf : PrecyclicObject.hochschildComplexMap
      (toPrecyclicMap (((whiskering _ _).obj (reducedFree k)).map f)) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    rw [PrecyclicObject.hochschildComplexMap_f, toPrecyclicMap_app]
    -- The components of the image of `f` are those of `f` under `reducedFree k` by definition.
    exact reducedFree_hom_ext fun z ↦ (reducedFree_map_mk _ z).trans
      ((congrArg _ (h n z)).trans reducedFreeMk_point)
  have hg (g : X.map (reducedFree k) ⟶ Y.map (reducedFree k))
      (hg : PrecyclicObject.hochschildComplexMap (toPrecyclicMap g) = 0) :
      mixedComplexMap g = 0 := by
    refine MixedComplex.hom_ext ?_
    rw [mixedComplexMap_hom, hg]
    exact HomologicalComplex.extendMap_zero _ _ _
  rw [← cancel_mono (reducedCyclicHomologyObjIso k q Y).hom,
    reducedCyclicHomologyObjIso_hom_naturality, hg _ hf, MixedComplex.cyclicMap_zero,
    HomologicalComplex.homologyMap_zero, Limits.comp_zero, Limits.zero_comp]

variable {k} in
/-- The reduced cyclic homology of a cyclic pointed set vanishes in degree `q` if its reduced
homology vanishes in the degrees up to `q`. -/
lemma isZero_reducedCyclicHomology_of_isZero_reducedHomology {X : CyclicObject Pointed.{u}}
    (h : ∀ j : ℕ, (j : ℤ) ≤ q →
      IsZero ((SimplicialObject.reducedHomology k j).obj X.toSimplicial)) :
    IsZero ((reducedCyclicHomology k q).obj X) :=
  -- The reduced homology is that of the reduced free cyclic module by definition.
  (MixedComplex.isZero_cyclic_homology_of_le
    (fun _ ↦ (X.map (reducedFree k)).isZero_mixedComplex_X_of_neg)
    (fun _ hi ↦ isZero_mixedComplex_homology (X := X.map (reducedFree k)) fun j hj ↦
      h j (hj.trans_le hi)) le_rfl).of_iso (reducedCyclicHomologyObjIso k q X)

/-- Reduced cyclic homology preserves the colimits of every shape whose colimits of modules are
exact, for functors on Connes' cyclic category. -/
instance {J : Type*} [Category* J] [HasColimitsOfShape J Pointed.{u}]
    [HasColimitsOfShape J (ModuleCat.{u} k)] [HasExactColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J
      (ConnesCyclicObject.toCyclicObject _ ⋙ reducedCyclicHomology k q) :=
  have := ((reducedFreeAdj k).whiskerRight CyclicCategoryᵒᵖ).isLeftAdjoint
  -- `toCyclicObject` commutes with postcomposition by definition
  -- (`ConnesCyclicObject.toCyclicObject_comp_whiskering`).
  inferInstanceAs (PreservesColimitsOfShape J
    ((Functor.whiskeringRight _ _ _).obj (reducedFree k) ⋙ ConnesCyclicObject.toCyclicObject _ ⋙
      (mixedComplexFunctor _ ⋙ MixedComplex.cyclicFunctor _) ⋙
        HomologicalComplex.homologyFunctor _ _ q))

end CyclicHomology

end CyclicObject

end TauCeti
