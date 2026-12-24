/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Literal integral iterated shuffle

The comparison uses the actual singular shuffle with integral coefficients. It does not
require or assert a tensor product on modules over a noncommutative coefficient ring.

## Main definitions and results

* `TauCeti.integralShuffleStep`: the cross product of singular chains
  (`TopCat.singularChainsCross`) with the positive interval, followed by coordinate
  concatenation.
* `TauCeti.iteratedIntegralShuffle`: the literal left-associated iteration starting at a point.
* `TauCeti.iteratedIntegralShuffle_eq_orderedChain`: its equality, in every degree, with
  the positive permutation sum on the universal coordinate cube.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Simplicial
open Equiv Convexity Equiv.Perm
namespace TauCeti
open SingularCube

/-- The horizontal staircase vertices are the vertices after the native degeneracy. -/
private lemma staircaseVertex_prismPermutation_castSucc {n : ℕ} (r : Fin (n + 1)) (π : Perm (Fin n))
    (k : Fin (n + 2)) (j : Fin n) :
    staircaseVertex ((snocFin r π.symm).symm) k j.castSucc = staircaseVertex π (r.predAbove k) j
      := by
  simp only [staircaseVertex_apply, Equiv.symm_symm, snocFin_castSucc]
  simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc,
    apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred, dite_eq_ite,
    apply_ite Fin.val, Fin.val_succ]
  split_ifs <;> first | rfl | omega

/-- The vertical staircase switches after step `r`. -/
private lemma staircaseVertex_prismPermutation_last {n : ℕ} (r : Fin (n + 1)) (π : Perm (Fin n))
    (k : Fin (n + 2)) :
    staircaseVertex ((snocFin r π.symm).symm) k (Fin.last n) = if (r : ℕ) < (k : ℕ) then 1 else 0
      := by
  simp [staircaseVertex_apply]

/-- Horizontal coordinates of the actual staircase are the native degenerate simplex. -/
private lemma staircaseSimplex_prism_castSucc {n : ℕ} (r : Fin (n + 1)) (π : Perm (Fin n))
    (w : StdSimplex ℝ (Fin (n + 2))) (j : Fin n) :
    staircaseSimplex ((snocFin r π.symm).symm) w j.castSucc = staircaseSimplex π (w.map
      r.predAbove) j := by
  let a : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) ℝ :=
    ⟨fun w ↦ affineStaircaseSimplex ((snocFin r π.symm).symm) w j.castSucc,
      (affineStaircaseSimplex ((snocFin r π.symm).symm)).isAffineMap.eval _⟩
  let b : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) ℝ :=
    ⟨fun w ↦ affineStaircaseSimplex π (w.map r.predAbove) j, by
      simpa only [ConvexSpace.AffineMap.comp_apply, StdSimplex.coe_affineMap,
        Function.comp_def] using
        ((affineStaircaseSimplex π).comp
          (StdSimplex.affineMap r.predAbove)).isAffineMap.eval j⟩
  have ha (w) : a w = affineStaircaseSimplex ((snocFin r π.symm).symm) w j.castSucc := by
    rfl
  have hb (w) : b w = affineStaircaseSimplex π (w.map r.predAbove) j := by
    rfl
  have h : a = b := by
    apply StdSimplex.affineMap_ext
    intro k
    rw [ha, hb, StdSimplex.map_single, affineStaircaseSimplex_single,
      affineStaircaseSimplex_single]
    exact staircaseVertex_prismPermutation_castSucc r π k j
  apply Subtype.ext
  simp only [staircaseSimplex_coe_apply]
  simpa only [ha, hb] using DFunLike.congr_fun h w
/-- The vertical coordinate is the native affine simplex classified by the prism step. -/
private lemma staircaseSimplex_prism_last {n : ℕ} (r : Fin (n + 1)) (π : Perm (Fin n))
    (w : StdSimplex ℝ (Fin (n + 2))) :
    staircaseSimplex ((snocFin r π.symm).symm) w (Fin.last n) =
      StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv
        (SSet.stdSimplex.objMk₁.{0} r.succ.castSucc))) := by
  let f : Fin (n + 2) → Fin 2 := SSet.stdSimplex.objEquiv
    (SSet.stdSimplex.objMk₁.{0} r.succ.castSucc)
  let a : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) ℝ :=
    ⟨fun w ↦ affineStaircaseSimplex ((snocFin r π.symm).symm) w (Fin.last n),
      (affineStaircaseSimplex ((snocFin r π.symm).symm)).isAffineMap.eval _⟩
  let b : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 2))) ℝ :=
    ⟨fun w ↦ (w.map f).weights 1,
      Finsupp.isAffineMap_eval.comp ((StdSimplex.isAffineMap_weights ℝ (Fin 2)).comp
        (StdSimplex.affineMap f).isAffineMap)⟩
  have h : a = b := by
    apply StdSimplex.affineMap_ext
    intro k
    simp only [a, b, ConvexSpace.AffineMap.coe_mk,
      affineStaircaseSimplex_single, staircaseVertex_prismPermutation_last, StdSimplex.map_single,
      StdSimplex.weights_single, Finsupp.single_apply]
    -- The two local affine coordinates have reduced to weights of their vertex values;
    -- the remaining reduction identifies the real `0` and `1` literals in those weights.
    change (if (r : ℕ) < (k : ℕ) then (1 : ℝ) else 0) = if 1 = f k then 1 else 0
    have hf : f k = if (r : ℕ) < (k : ℕ) then 1 else 0 := by
      dsimp only [f]
      refine (SSet.stdSimplex.objMk₁_apply.{0} _ _).trans ?_
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [hf]
    by_cases hk : (r : ℕ) < (k : ℕ) <;> simp [hk]
  apply Subtype.ext
  rw [StdSimplex.homeomorphI_apply_coe]
  rw [staircaseSimplex_coe_apply]
  exact DFunLike.congr_fun h w

/-- Summing the prism insertion signs is exactly the signed sum over all larger orderings. -/
private lemma sum_prismPermutation {A : Type*} [AddCommGroup A] (n : ℕ)
    (F : Perm (Fin (n + 1)) → A) :
    (∑ π : Perm (Fin n), (π.sign : ℤ) •
      ∑ r : Fin (n + 1), ((-1 : ℤ) ^ (n + (r : ℕ))) • F ((snocFin r π.symm).symm)) =
        ∑ ρ : Perm (Fin (n + 1)), (ρ.sign : ℤ) • F ρ := by
  have hc (r : Fin (n + 1)) (π : Perm (Fin n)) :
      (π.sign : ℤ) * (-1 : ℤ) ^ (n + (r : ℕ)) = Perm.sign (snocFin r π.symm).symm := by
    simp [sign_snocFin, add_comm, mul_comm]
  simp only [Finset.smul_sum, smul_smul, hc]
  rw [Finset.sum_comm]
  conv_rhs => rw [← Equiv.sum_comp (insertLastEquiv n)]
  simp [Fintype.sum_prod_type, insertLastEquiv_apply, Perm.inv_def]

/-- Append the interval factor as the last coordinate of the original coordinate cube. -/
def snocMap (n : ℕ) :
    (TopCat.of (Fin n → unitInterval)) ⊗ TopCat.of unitInterval ⟶
      TopCat.of (Fin (n + 1) → unitInterval) :=
  TopCat.ofHom ⟨fun z ↦ Fin.snoc z.1 z.2, by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using continuous_snd
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply j).comp continuous_fst⟩

/-- Evaluation of coordinate concatenation. -/
@[simp]
lemma snocMap_apply (n : ℕ) (z : (Fin n → unitInterval) × unitInterval) :
    snocMap n z = Fin.snoc z.1 z.2 := by
  unfold snocMap
  rfl

/-- Each native prism simplex becomes the stated staircase simplex in the cube. -/
private lemma classified_prism {n : ℕ} (r : Fin (n + 1)) (π : Perm (Fin n)) :
    (TopCat.toSSet.map (snocMap n)).app _ ((Functor.LaxMonoidal.μ TopCat.toSSet _ _).app _
      (((TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval))).σ r
          (((TopCat.of (Fin n → unitInterval)).toSSetObjEquiv _).symm (staircaseSimplex π)),
        (TopCat.toSSet.obj (TopCat.of unitInterval)).map (SSet.stdSimplex.objEquiv
          (SSet.stdSimplex.objMk₁.{0} r.succ.castSucc)).op
          (TauCeti.TopCat.simplex₁ (X := TopCat.of unitInterval) (ContinuousMap.id unitInterval))) :
        (TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval)) ⊗
          TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋n + 1⦌)) =
        ((TopCat.of (Fin (n + 1) → unitInterval)).toSSetObjEquiv _).symm
          (staircaseSimplex ((snocFin r π.symm).symm)) := by
  -- The degeneracy `σ r` and the vertex map of the interval simplex are the actions of the maps
  -- classifying the two simplices.
  rw [SimplicialObject.σ_def, ← SSet.yonedaEquiv_symm_app_objEquiv_symm,
    ← SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]
  apply ((TopCat.of (Fin (n + 1) → unitInterval)).toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro w
  -- Pointwise evaluation of the native product functor keeps its product instance intact.
  change snocMap n (((TopCat.of (Fin n → unitInterval)) ⊗ TopCat.of unitInterval).toSSetObjEquiv _
    ((Functor.LaxMonoidal.μ TopCat.toSSet _ _).app _
      ((SSet.yonedaEquiv.symm
        (((TopCat.of (Fin n → unitInterval)).toSSetObjEquiv _).symm (staircaseSimplex π))).app _
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ r)),
       (SSet.yonedaEquiv.symm (TauCeti.TopCat.simplex₁ (X := TopCat.of unitInterval)
          (ContinuousMap.id unitInterval))).app _
          (SSet.stdSimplex.objMk₁ r.succ.castSucc))) w) = _
  simp only [Monoidal.tensorObj_obj]
  rw [TopCat.toSSetObjEquiv_μ_apply]
  rw [TopCat.toSSetObjEquiv_yonedaEquiv_symm_app, TopCat.toSSetObjEquiv_yonedaEquiv_symm_app,
    Equiv.apply_symm_apply,
    TauCeti.TopCat.toSSetObjEquiv_simplex₁]
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, Equiv.apply_symm_apply]
  -- The native degeneracy has staircaseVertex map `r.predAbove`, and `snocMap` concatenates
  -- coordinates.
  change Fin.snoc (staircaseSimplex π (w.map r.predAbove))
    (StdSimplex.homeomorphI (w.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objMk₁ r.succ.castSucc)))) = staircaseSimplex ((snocFin r π.symm).symm) w
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact (staircaseSimplex_prism_last r π w).symm
  · simp only [Fin.snoc_castSucc]
    exact (staircaseSimplex_prism_castSucc r π w j).symm


/-- One actual integral shuffle with the positive interval: the cross product of singular chains
with the identity `1`-simplex of the interval, followed by coordinate concatenation. -/
def integralShuffleStep (n : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval))).chainComplex
      (ModuleCat.of ℤ ℤ)).X n) →+
    (((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → unitInterval))).chainComplex
      (ModuleCat.of ℤ ℤ)).X (n + 1)) where
  toFun a := ((SSet.chainComplexMap (TopCat.toSSet.map (snocMap n))
    (ModuleCat.of ℤ ℤ)).f (n + 1)).hom
      (TopCat.singularChainsCross ℤ (TopCat.of (Fin n → unitInterval)) (TopCat.of unitInterval)
        n 1 (n + 1) rfl a (simplexChain (TauCeti.TopCat.simplex₁ (X := TopCat.of unitInterval)
          (ContinuousMap.id unitInterval)) 1))
  map_zero' := (congrArg _ ((LinearMap.congr_fun (map_zero (TopCat.singularChainsCross ℤ _ _
    n 1 (n + 1) rfl)) _).trans (LinearMap.zero_apply _))).trans (map_zero _)
  map_add' a b := (congrArg _ ((LinearMap.congr_fun (map_add (TopCat.singularChainsCross ℤ _ _
    n 1 (n + 1) rfl) a b) _).trans (LinearMap.add_apply _ _ _))).trans (map_add _ _ _)

/-- A shuffle step is the cross product with the identity `1`-simplex of the interval, followed
by coordinate concatenation. -/
lemma integralShuffleStep_apply (n : ℕ)
    (a : ((TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval))).chainComplex
      (ModuleCat.of ℤ ℤ)).X n) :
    integralShuffleStep n a = ((SSet.chainComplexMap (TopCat.toSSet.map (snocMap n))
      (ModuleCat.of ℤ ℤ)).f (n + 1)).hom
        (TopCat.singularChainsCross ℤ (TopCat.of (Fin n → unitInterval)) (TopCat.of unitInterval)
          n 1 (n + 1) rfl a (simplexChain (TauCeti.TopCat.simplex₁ (X := TopCat.of unitInterval)
            (ContinuousMap.id unitInterval)) 1)) :=
  (rfl)

/-- One integral shuffle inserts the interval at each possible ordered step. -/
private lemma integralShuffleStep_simplex (n : ℕ) (π : Perm (Fin n)) :
    integralShuffleStep n
      (((TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval))).ιChainComplex
        (R := ModuleCat.of ℤ ℤ)
        (((TopCat.of (Fin n → unitInterval)).toSSetObjEquiv _).symm (staircaseSimplex π))).hom 1) =
      ∑ r : Fin (n + 1), ((-1 : ℤ) ^ (n + (r : ℕ))) •
        ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → unitInterval))).ιChainComplex
          (R := ModuleCat.of ℤ ℤ)
          (((TopCat.of (Fin (n + 1) → unitInterval)).toSSetObjEquiv _).symm
            (staircaseSimplex ((snocFin r π.symm).symm)))).hom 1 := by
  rw [integralShuffleStep_apply, TopCat.singularChainsCross_simplexChain_one]
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun r _ ↦
    (map_zsmul _ _ _).trans (congrArg _ ?_))
  -- The chain of a prism simplex is carried by coordinate concatenation to the chain of its image,
  -- which is the staircase simplex.
  exact (congrArg (fun g ↦ g.hom (1 : ℤ)) (SSet.ι_chainComplexMap_f
    (f := TopCat.toSSet.map (snocMap n)) (R := ModuleCat.of ℤ ℤ) (n := n + 1) (x := _))).trans
      (congrArg (fun s ↦ ((TopCat.toSSet.obj _).ιChainComplex (R := ModuleCat.of ℤ ℤ) s).hom 1)
        (classified_prism r π))

/-- A shuffle step takes the actual integral ordered `n`-cube to the ordered `(n+1)`-cube. -/
lemma integralShuffleStep_orderedChain (n : ℕ) :
    integralShuffleStep n
      ((orderedChain (X := TopCat.of (Fin n → unitInterval)) (ContinuousMap.id (Fin n →
        unitInterval)) (ModuleCat.of ℤ ℤ)).hom 1) =
      (orderedChain (X := TopCat.of (Fin (n + 1) → unitInterval)) (ContinuousMap.id (Fin (n + 1) →
        unitInterval)) (ModuleCat.of ℤ ℤ)).hom 1 := by
  simp only [orderedChain_eq_sum, ContinuousMap.id_comp, Units.smul_def,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    ← LinearMap.evalAddMonoidHom_apply, map_sum, map_zsmul]
  calc
    _ = ∑ π : Perm (Fin n), (π.sign : ℤ) •
        ∑ r : Fin (n + 1), ((-1 : ℤ) ^ (n + (r : ℕ))) •
          ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → unitInterval))).ιChainComplex
            (R := ModuleCat.of ℤ ℤ)
            (((TopCat.of (Fin (n + 1) → unitInterval)).toSSetObjEquiv _).symm
              (staircaseSimplex ((snocFin r π.symm).symm)))).hom 1 := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      exact congrArg (fun a ↦ (π.sign : ℤ) • a) (integralShuffleStep_simplex n π)
    _ = _ := sum_prismPermutation
      (A := ↑(((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → unitInterval))).chainComplex
        (ModuleCat.of ℤ ℤ)).X (n + 1))) n
      (fun ρ ↦ ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → unitInterval))).ιChainComplex
        (R := ModuleCat.of ℤ ℤ)
        (((TopCat.of (Fin (n + 1) → unitInterval)).toSSetObjEquiv _).symm
          (staircaseSimplex ρ))).hom 1)

/-- The literal left-associated integral shuffle of `n` positive intervals,
starting with a point. -/
def iteratedIntegralShuffle : (n : ℕ) →
    ↑(((TopCat.toSSet.obj (TopCat.of (Fin n → unitInterval))).chainComplex
      (ModuleCat.of ℤ ℤ)).X n) :=
  Nat.rec (((TopCat.toSSet.obj (TopCat.of (Fin 0 → unitInterval))).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₀Equiv.symm 0)).hom 1)
    (fun n c ↦ integralShuffleStep n c)

/-- The degree-zero integral iteration is the original point with coefficient one. -/
@[simp]
lemma iteratedIntegralShuffle_zero :
    iteratedIntegralShuffle 0 =
      ((TopCat.toSSet.obj (TopCat.of (Fin 0 → unitInterval))).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₀Equiv.symm 0)).hom 1 := by
  rfl

/-- Appending an interval gives the next literal integral shuffle step. -/
@[simp]
lemma iteratedIntegralShuffle_succ (n : ℕ) :
    iteratedIntegralShuffle (n + 1) = integralShuffleStep n (iteratedIntegralShuffle n) := by
  rfl

/-- In every degree the literal integral iterated shuffle is exactly the positive ordered sum. -/
lemma iteratedIntegralShuffle_eq_orderedChain (n : ℕ) :
    iteratedIntegralShuffle n =
      (orderedChain (X := TopCat.of (Fin n → unitInterval)) (ContinuousMap.id (Fin n →
        unitInterval)) (ModuleCat.of ℤ ℤ)).hom 1 := by
  induction n with
  | zero =>
    rw [iteratedIntegralShuffle_zero, orderedChain_zero]
    have hz : (0 : Fin 0 → unitInterval) = (fun i ↦ i.elim0) := funext fun i ↦ i.elim0
    exact congrArg (fun x : Fin 0 → unitInterval ↦
      ((TopCat.toSSet.obj (TopCat.of (Fin 0 → unitInterval))).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) (TopCat.toSSetObj₀Equiv.symm x)).hom 1) hz
  | succ n ih =>
    rw [iteratedIntegralShuffle_succ, ih, integralShuffleStep_orderedChain]

end TauCeti
