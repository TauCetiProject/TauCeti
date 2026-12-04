/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Numerics.Interval.Expression
public import TauCeti.Numerics.Interval.Matrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Interval mean value theorems

Let `f : ℝⁿ → ℝⁿ` be differentiable near a box `X`, and let every Jacobian entry
`∂ⱼ fᵢ(y) = fderiv ℝ f y (Pi.single j 1) i` at `y ∈ X` lie in the interval `J i j`. Then
increments of `f` on `X` are products with matrices of `J`: for `x, x' ∈ X` there is
`M ∈ intervalMatrix J` with `f x = f x' + M *ᵥ (x - x')`. Row `i` of `M` is the gradient of
`fᵢ` at a point of the segment `[x', x]` given by the scalar mean value theorem, so different rows
may come from different points.

When `f` is continuously differentiable on an open set containing a convex set `K`, the
averaged Jacobian `hadamardFactor f x y = ∫₀¹ f'(x + t (y - x)) dt` gives such matrices for
`x, y ∈ K`, and for fixed `x` they depend continuously on `y`. The interval Newton test uses this
continuity to apply Brouwer's fixed point theorem.

## Main results

* `TauCeti.exists_mem_intervalMatrix_eq_add_mulVec`: the interval mean value theorem on a box.
* `TauCeti.exists_continuousOn_mem_intervalMatrix_eq_add_mulVec`: a continuous choice of the
  matrices, by the averaged Jacobian, for continuously differentiable `f` on a convex set.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (13.1), p. 373, and Theorem 13.1, p. 374.
-/

public section

open Matrix

namespace TauCeti

/-- **Interval mean value theorem.** Let `f` be differentiable on an open set `U` containing the
box `X`, with every Jacobian entry `∂ⱼ fᵢ` on `X` in `J i j`. For `x, x' ∈ X` there is
`M ∈ intervalMatrix J` with `f x = f x' + M *ᵥ (x - x')`. -/
theorem exists_mem_intervalMatrix_eq_add_mulVec {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (X : Fin n → NonemptyInterval ℝ) (hXU : box X ⊆ U)
    (hf : DifferentiableOn ℝ f U) (J : Fin n → Fin n → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j) {x x' : Fin n → ℝ}
    (hx : x ∈ box X) (hx' : x' ∈ box X) :
    ∃ M ∈ intervalMatrix J, f x = f x' + M *ᵥ (x - x') := by
  have hconv := convex_box X
  have hrow (i : Fin n) : ∃ ξ ∈ box X, f x i - f x' i = fderiv ℝ f ξ (x - x') i := by
    obtain ⟨ξ, hξ, h⟩ := domain_mvt (f := fun y ↦ f y i)
      (f' := fun y ↦ (ContinuousLinearMap.proj i).comp (fderiv ℝ f y))
      (fun y hy ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp y
        ((hf y (hXU hy)).differentiableAt (hU.mem_nhds (hXU hy))).hasFDerivAt).hasFDerivWithinAt)
      hconv hx' hx
    exact ⟨ξ, hconv.segment_subset hx' hx hξ, h⟩
  choose ξ hξ hξeq using hrow
  refine ⟨Matrix.of fun i j ↦ fderiv ℝ f (ξ i) (Pi.single j 1) i,
    mem_intervalMatrix.mpr fun i j ↦ hJ _ (hξ i) i j, ?_⟩
  funext i
  rw [Pi.add_apply, ← sub_eq_iff_eq_add', hξeq i]
  exact (congrFun (LinearMap.toMatrix'_mulVec
    (fderiv ℝ f (ξ i) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) (x - x')) i).symm

/-- **Continuous interval mean value theorem.** Let `f` be continuously differentiable on an open
set `U` containing a convex set `K`, with every Jacobian entry `∂ⱼ fᵢ` on `K` in `J i j`, and let
`x ∈ K`. There is `A`, continuous on `K`, with `A y ∈ intervalMatrix J` and
`f y = f x + A y *ᵥ (y - x)` for every `y ∈ K`: the matrix of the averaged Jacobian
`hadamardFactor f x y`. -/
theorem exists_continuousOn_mem_intervalMatrix_eq_add_mulVec {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) {U K : Set (Fin n → ℝ)} (hU : IsOpen U) (hK : Convex ℝ K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) (J : Fin n → Fin n → NonemptyInterval ℝ)
    (hJ : ∀ y ∈ K, ∀ i j, fderiv ℝ f y (Pi.single j 1) i ∈ J i j) {x : Fin n → ℝ} (hx : x ∈ K) :
    ∃ A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, ContinuousOn A K ∧
      ∀ y ∈ K, A y ∈ intervalMatrix J ∧ f y = f x + A y *ᵥ (y - x) := by
  have hD : ContinuousOn (fderiv ℝ f) K := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hseg {y : Fin n → ℝ} (hy : y ∈ K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      AffineMap.lineMap x y t ∈ K :=
    hK.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hcont {y : Fin n → ℝ} (hy : y ∈ K) :
      ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (AffineMap.lineMap x y t)) (Set.Icc 0 1) :=
    hD.comp AffineMap.lineMap_continuous.continuousOn fun _ ↦ hseg hy
  have hH : ContinuousOn (fun y ↦ hadamardFactor f x y) K := by
    simp only [hadamardFactor_eq_intervalIntegral_lineMap]
    refine continuousOn_parametric_intervalIntegral_of_continuousOn (hD.comp (by fun_prop)
      fun p hp ↦ hseg hp.1 ?_)
    simpa only [Set.uIcc_of_le zero_le_one] using hp.2
  set Λ : Fin n → Fin n → ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
  refine ⟨fun y ↦ LinearMap.toMatrix' (hadamardFactor f x y : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ),
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (Λ i j).continuous.comp_continuousOn hH,
    fun y hy ↦ ⟨mem_intervalMatrix.mpr fun i j ↦ ?_, ?_⟩⟩
  · have hint := ((Λ i j).continuous.comp_continuousOn (hcont hy)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one
    have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
      NonemptyInterval.mem_def.mp (hJ _ (hseg hy ht) i j)
    change Λ i j (hadamardFactor f x y) ∈ J i j
    rw [hadamardFactor_eq_intervalIntegral_lineMap, ← (Λ i j).intervalIntegral_comp_comm
      ((hcont hy).intervalIntegrable_of_Icc zero_le_one)]
    refine NonemptyInterval.mem_def.mpr ⟨?_, ?_⟩
    · simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
        fun t ht ↦ (hmem t ht).1
    · simpa using intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
        fun t ht ↦ (hmem t ht).2
  · rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe,
      hadamardFactor_apply_eq_intervalIntegral (hcont hy),
      ← (hK.starConvex hx).sub_eq_intervalIntegral_lineMap_apply hD (fun z hz ↦
        ((hf.differentiableOn one_ne_zero z (hKU hz)).differentiableAt
          (hU.mem_nhds (hKU hz))).hasFDerivAt.hasFDerivWithinAt) hy, add_sub_cancel]

end TauCeti
