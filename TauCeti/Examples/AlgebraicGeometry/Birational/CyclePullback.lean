/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.CyclePullback
public import TauCeti.AlgebraicGeometry.Chow.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Intersection
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Numerical

/-!
# Examples: the cycle pullback on the projective line

* Let `g` be a self-morphism of `ℙ¹` with `g^* 𝒪(1) = 𝒪(1)^n`, for instance `z ↦ z^n`. Then
  `g^*(𝒪(1))` is a zero-cycle class of degree `n`. For the identity it has degree `1`. The reversed
  operator `π₂_* (c₁(π₁^* 𝒪(1)) ∩ [Γ_g])` would give a class of degree `1` for every `n`.
* The pullback of the real class `√2 · 𝒪(1)` along the identity is a real zero-cycle class of degree
  `√2`. No integral cycle class has this degree, so the integral Chow group cannot carry the
  pullback of real classes.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry LineBundleClass Chow
  AlgebraicGeometry.Scheme DirectSum TensorProduct

universe u

namespace TauCeti

variable (k : Type u) [Field k]

/-- If `g^* 𝒪(1) = 𝒪(1)^n`, the zero-cycle class `g^*(𝒪(1))` has degree `n`. -/
example (g : projectiveLine k ⟶ projectiveLine k) [g.IsOver (Spec (.of k))] {n : ℕ}
    (hg : LineBundleClass.pullback g (projectiveLine.twistingSheafClass k 1) =
      projectiveLine.twistingSheafClass k 1 ^ (n : ℤ)) :
    have := projectiveLine.isCurveOver k
    have hX := genericPoint_mem_pointsOfDimension_of_isCurveOver k (projectiveLine k)
    TotalChowGroup.degree k (projectiveLine k) (of (ChowGroup (projectiveLine k)) (1 - (1 : ℕ))
      (g.toRationalMap.cyclePullback k hX 1
        fun _ ↦ Additive.ofMul (projectiveLine.twistingSheafClass k 1))) = n := by
  intro _ hX
  have hd : topologicalKrullDim (projectiveLine k) ≤ Fintype.card (Fin 1) := by
    exact_mod_cast (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le
  rw [RationalMap.of_cyclePullback_toRationalMap,
    degree_c1Prod_fundamentalClass k Nat.cast_one.symm]
  simp only [Scheme.Hom.toMul_picardPullbackLinearMap_apply, toMul_ofMul, hg]
  rw [eulerIntersectionNumber_zpow k hd, projectiveLine.eulerIntersectionNumber_twistingSheafClass]
  simp

/-- The pullback of the real class `√2 · 𝒪(1)` along the identity of `ℙ¹` has degree `√2`. -/
example :
    have := projectiveLine.isCurveOver k
    have hX := genericPoint_mem_pointsOfDimension_of_isCurveOver k (projectiveLine k)
    TotalChowGroup.degreeBaseChange k (projectiveLine k) ℝ
      ((lof ℤ ℤ (ChowGroup (projectiveLine k)) (1 - (1 : ℕ))).baseChange ℝ
        ((RationalMap.id (projectiveLine k)).cyclePullbackBaseChange k ℝ hX 1
          fun _ ↦ √2 ⊗ₜ Additive.ofMul (projectiveLine.twistingSheafClass k 1))) = √2 := by
  intro _ hX
  have hd : topologicalKrullDim (projectiveLine k) ≤ Fintype.card (Fin 1) := by
    exact_mod_cast (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one.le
  have h := RationalMap.degreeBaseChange_c1ProdBaseChange_cyclePullbackBaseChange k
    (RationalMap.id (projectiveLine k)) (p := 0) (k := 1) rfl hX Fin.elim0
    fun _ ↦ .single (projectiveLine.twistingSheafClass k 1) √2
  rw [TotalChowGroup.c1ProdBaseChange_zero, one_apply_eq_self,
    RationalMap.mixedDegreeForm_of_isEmpty_left k _ hd, RationalMap.topologicalDegree_id,
    formalEulerIntersectionForm_single,
    projectiveLine.eulerIntersectionNumber_twistingSheafClass] at h
  simpa using h

/-- No class in the integral Chow group of `ℙ¹` has degree `√2`. -/
example (α : TotalChowGroup (projectiveLine k)) :
    (TotalChowGroup.degree k (projectiveLine k) α : ℝ) ≠ √2 :=
  (irrational_sqrt_two.ne_int _).symm

end TauCeti
