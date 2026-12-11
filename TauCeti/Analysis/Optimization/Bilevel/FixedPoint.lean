/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Hypergradients for parametrized contractions

A family of contractions has a unique fixed point at each parameter. Its Fréchet derivative is
obtained by solving the linearization of the fixed-point equation. Composing an outer objective
with the graph of the fixed points gives the fixed-point hypergradient, which can also be
computed by solving a linear equation for a functional on the weight space.

The derivative formulas are Lemma 2.2 and Theorem A.1 of
[Grazzi, Franceschi, Pontil and Salzo (2020)](https://proceedings.mlr.press/v119/grazzi20a.html).
The residual estimate `ContractingWith.dist_le_of_fixedPoint` lets us work with Fréchet
differentiability at the base point and an arbitrary normed parameter space.
-/

public section

open Asymptotics ContinuousLinearMap Filter
open scoped NNReal Topology

namespace TauCeti

section Metric

variable {P W : Type*} [MetricSpace W] [Nonempty W] [CompleteSpace W]
  {Φ : P × W → W} {q : ℝ≥0} {l : P} {w : W}

/-- The solution map of a family of contractions on a nonempty complete metric space. -/
noncomputable def fixedPointMap (Φ : P × W → W)
    (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v))) (l : P) : W :=
  ContractingWith.fixedPoint (fun v ↦ Φ (l, v)) (hc l)

/-- The solution at `l` is the Banach fixed point of the slice at `l`. -/
theorem fixedPointMap_apply (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v))) (l : P) :
    fixedPointMap Φ hc l = ContractingWith.fixedPoint (fun v ↦ Φ (l, v)) (hc l) :=
  (rfl)

/-- The solution map satisfies its fixed-point equation at each parameter. -/
theorem apply_fixedPointMap (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v))) (l : P) :
    Φ (l, fixedPointMap Φ hc l) = fixedPointMap Φ hc l := by
  rw [fixedPointMap_apply]
  exact (hc l).fixedPoint_isFixedPt.eq

/-- A point solves the slice's fixed-point equation exactly when it is the value of the
solution map. -/
theorem eq_fixedPointMap_iff (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v))) :
    w = fixedPointMap Φ hc l ↔ Φ (l, w) = w := by
  rw [fixedPointMap_apply]
  exact ⟨fun hw ↦ hw ▸ (hc l).fixedPoint_isFixedPt.eq, (hc l).fixedPoint_unique⟩

end Metric

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P W Z : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [CompleteSpace W] {Φ : P × W → W} {q : ℝ≥0} {l : P} {w : W}

/-- On a slice contracting with constant `q`, the identity minus the spatial derivative
is invertible with inverse of norm at most `(1 - q)⁻¹`. -/
theorem isInvertible_one_sub_spatialFDeriv_and_norm_inverse_le
    (h : ContractingWith q (fun v ↦ Φ (l, v))) :
    (1 - spatialFDeriv (𝕜 := 𝕜) Φ w l).IsInvertible ∧
    ‖(1 - spatialFDeriv (𝕜 := 𝕜) Φ w l).inverse‖ ≤ (1 - (q : ℝ))⁻¹ := by
  have hA : ‖spatialFDeriv (𝕜 := 𝕜) Φ w l‖ ≤ q := h.toLipschitzWith.norm_spatialFDeriv_le
  have hlt : ‖spatialFDeriv (𝕜 := 𝕜) Φ w l‖ < 1 := hA.trans_lt h.1
  refine ⟨isInvertible_iff_isUnit.2 (isUnit_one_sub_of_norm_lt_one hlt), ?_⟩
  rw [← ringInverse_eq_inverse]
  calc
    _ ≤ ‖(1 : W →L[𝕜] W)‖ - 1 + (1 - ‖spatialFDeriv (𝕜 := 𝕜) Φ w l‖)⁻¹ :=
      NormedRing.norm_inverse_one_sub_le hlt
    _ ≤ (1 - ‖spatialFDeriv (𝕜 := 𝕜) Φ w l‖)⁻¹ := by
      have hId : ‖(1 : W →L[𝕜] W)‖ ≤ 1 := by
        rw [one_def]
        exact norm_id_le
      linarith
    _ ≤ (1 - (q : ℝ))⁻¹ := inv_anti₀ h.one_sub_K_pos (sub_le_sub_left hA 1)

/-- The fixed-point derivative is the parameter derivative acted on by the inverse of
the identity minus the spatial derivative. Joint differentiability at the fixed point suffices. -/
theorem hasFDerivAt_fixedPointMap (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v)))
    (hΦ : DifferentiableAt 𝕜 Φ (l, fixedPointMap Φ hc l)) :
    HasFDerivAt (fixedPointMap Φ hc)
      ((1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc l) l).inverse ∘L
        parameterFDeriv Φ (fixedPointMap Φ hc l) l) l := by
  let w₀ := fixedPointMap Φ hc l
  let A := spatialFDeriv (𝕜 := 𝕜) Φ w₀ l
  let B := parameterFDeriv (𝕜 := 𝕜) Φ w₀ l
  let D := (1 - A).inverse ∘L B
  have hinv : (1 - A).IsInvertible :=
    (isInvertible_one_sub_spatialFDeriv_and_norm_inverse_le (hc l)).1
  have hD : B + A ∘L D = D := by
    have hsolve : (1 - A) ∘L D = B := by
      simp only [D, ← ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse, id_comp]
    rw [sub_comp, one_def, id_comp, sub_eq_iff_eq_add] at hsolve
    exact hsolve.symm
  -- The affine approximation to the solution has a residual with derivative zero.
  let v : P → W := fun y ↦ w₀ + D (y - l)
  have hv₀ : v l = w₀ := by simp [v]
  have hv : HasFDerivAt v D l := by
    simpa only [v, Function.comp_apply, comp_id] using
      ((D.hasFDerivAt.comp l (hasFDerivAt_sub_const l)).const_add w₀)
  have hΦv : HasFDerivAt (fun y ↦ Φ (y, v y)) D l := by
    have hf : HasFDerivAt (Function.uncurry (Function.curry Φ)) (fderiv 𝕜 Φ (l, w₀))
        (l, v l) := by simpa only [Function.uncurry_curry, hv₀] using hΦ.hasFDerivAt
    simp only [A, B] at hD
    simpa only [Function.curry, ← spatialFDeriv_def, ← parameterFDeriv_def, hD] using
      hf.superposition hv
  have hres : (fun y ↦ v y - Φ (y, v y)) =o[𝓝 l] (fun y ↦ y - l) := by
    simpa only [Pi.sub_apply, hv₀, w₀, apply_fixedPointMap, sub_self, zero_apply, sub_zero] using
      (hv.sub hΦv).isLittleO
  -- The residual bounds the error of the affine approximation to the true fixed points.
  have herr : (fun y ↦ fixedPointMap Φ hc y - v y) =O[𝓝 l] (fun y ↦ v y - Φ (y, v y)) := by
    refine IsBigO.of_bound (1 - (q : ℝ))⁻¹ (Eventually.of_forall fun y ↦ ?_)
    have hfix : Function.IsFixedPt (fun z ↦ Φ (y, z)) (fixedPointMap Φ hc y) :=
      apply_fixedPointMap hc y
    simpa only [dist_eq_norm, norm_sub_rev (v y) (fixedPointMap Φ hc y), div_eq_inv_mul] using
      (hc y).dist_le_of_fixedPoint (v y) hfix
  exact HasFDerivAt.of_isLittleO (by simpa only [v, sub_sub] using herr.trans_isLittleO hres)

/-- The outer objective along the fixed-point solution has derivative equal to its parameter
derivative plus its spatial derivative composed with the fixed-point derivative. -/
theorem hasFDerivAt_comp_fixedPointMap {E : P × W → Z}
    (hc : ∀ l, ContractingWith q (fun v ↦ Φ (l, v)))
    (hΦ : DifferentiableAt 𝕜 Φ (l, fixedPointMap Φ hc l))
    (hE : DifferentiableAt 𝕜 E (l, fixedPointMap Φ hc l)) :
    let w₀ := fixedPointMap Φ hc l
    HasFDerivAt (fun y ↦ E (y, fixedPointMap Φ hc y))
      (parameterFDeriv (𝕜 := 𝕜) E w₀ l + spatialFDeriv E w₀ l ∘L
        ((1 - spatialFDeriv (𝕜 := 𝕜) Φ w₀ l).inverse ∘L parameterFDeriv Φ w₀ l)) l := by
  have hf : HasFDerivAt (Function.uncurry (Function.curry E))
      (fderiv 𝕜 E (l, fixedPointMap Φ hc l)) (l, fixedPointMap Φ hc l) := by
    simpa only [Function.uncurry_curry] using hE.hasFDerivAt
  simpa only [Function.curry, ← spatialFDeriv_def, ← parameterFDeriv_def] using
    hf.superposition (hasFDerivAt_fixedPointMap hc hΦ)

/-- The adjoint equation for an outer derivative on the weight space has a unique solution.
Composing this solution with the parameter derivative of the contraction gives the indirect
term of the hypergradient. -/
theorem comp_one_sub_spatialFDeriv_eq_iff
    (h : ContractingWith q (fun v ↦ Φ (l, v))) (C V : W →L[𝕜] Z) :
    V ∘L (1 - spatialFDeriv Φ w l) = C ↔
      V = C ∘L (1 - spatialFDeriv Φ w l).inverse := by
  have hinv := (isInvertible_one_sub_spatialFDeriv_and_norm_inverse_le (𝕜 := 𝕜) (w := w) h).1
  constructor
  · intro hV
    rw [← hV, ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse, comp_id]
  · intro hV
    rw [hV, ContinuousLinearMap.comp_assoc, hinv.inverse_comp_self, comp_id]

end TauCeti
