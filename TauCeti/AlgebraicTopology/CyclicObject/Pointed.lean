/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ReducedFree
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology

/-!
# Cyclic pointed sets

This file describes the cyclic operator and the extra degeneracy of a cyclic pointed set on
simplices, and the operators of its reduced free cyclic module on elements: the signed cyclic
operator `T = (-1)ⁿ t`, the norm `1 + T + ⋯ + Tⁿ`, and Connes' operator on reduced homology.

## Main definitions

* `TauCeti.CyclicObject.reducedCyclicOperator`: the signed cyclic operator on reduced chains.
* `TauCeti.CyclicObject.reducedHomologyB`: Connes' operator on the reduced homology of a cyclic
  pointed set.

## Main results

* `TauCeti.CyclicObject.reducedHomologyB_naturality`,
  `TauCeti.CyclicObject.reducedHomologyB_reducedHomologyB`: Connes' operator on reduced homology is
  natural and squares to zero.
-/

public section

open CategoryTheory Simplicial ModuleCat

namespace TauCeti

universe u

namespace CyclicObject

/-- The powers of the cyclic operator of a cyclic pointed set are the iterates of its underlying
map. -/
lemma iterate_t_toFun (X : CyclicObject Pointed.{u}) (n j : ℕ) :
    (X.t n).asHom.toFun^[j] = (X.t n ^ j).asHom.toFun := by
  induction j with
  | zero => rw [Function.iterate_zero, pow_zero, End.one_asHom, Pointed.Hom.id_toFun']
  | succ j ih =>
    rw [Function.iterate_succ, ih, pow_succ, End.mul_asHom, Pointed.Hom.comp_toFun']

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
/-- The norm of the reduced free cyclic module is the sum of the powers of the signed cyclic
operator. -/
lemma cyclicNorm_map_reducedFree_apply (x : (reducedFree k).obj (X.toSimplicial _⦋n⦌)) :
    ((X.map (reducedFree k)).toPrecyclic.cyclicNorm n).asHom.hom x =
      ∑ j ∈ Finset.range (n + 1), (X.reducedCyclicOperator k n ^ j) x := by
  have h := congrArg (ModuleCat.endRingEquiv _)
    ((X.map (reducedFree k)).toPrecyclic.cyclicNorm_def n)
  rw [map_sum] at h
  simp only [map_pow] at h
  -- The equivalence `ModuleCat.endRingEquiv` sends an endomorphism to its linear map by definition.
  exact (LinearMap.congr_fun h x).trans (LinearMap.sum_apply _ _ _)

variable (X) in
/-- The operator `1 - T` of the reduced free cyclic module, as a linear map. -/
lemma one_sub_cyclicOperator_map_reducedFree_apply
    (x : (reducedFree k).obj (X.toSimplicial _⦋n⦌)) :
    (1 - (X.map (reducedFree k)).toPrecyclic.cyclicOperator n).asHom.hom x =
      (1 - X.reducedCyclicOperator k n) x :=
  -- The terms of `X.map (reducedFree k)` are the reduced free modules by definition, and the
  -- identity and the difference in `End` are those of linear maps.
  (rfl)

variable (X) in
/-- Connes' operator on the reduced homology of a cyclic pointed set. -/
-- The reduced homology is that of the reduced free cyclic module by definition.
noncomputable abbrev reducedHomologyB (n : ℕ) :
    (SimplicialObject.reducedHomology k n).obj X.toSimplicial ⟶
      (SimplicialObject.reducedHomology k (n + 1)).obj X.toSimplicial :=
  (X.map (reducedFree k)).homologyB n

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

end CyclicObject

end TauCeti
