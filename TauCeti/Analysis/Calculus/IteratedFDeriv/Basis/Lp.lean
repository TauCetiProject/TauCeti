/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Normed.Algebra.RealField

/-!
# `Lᵖ` norms of the iterated derivatives of a map and of its coordinates in a basis

This is the `Lᵖ` form of the pointwise bound `Module.Basis.norm_iteratedFDeriv_le_sum`, against
any measure. Let `f` be a `Cⁱ` map into a normed space with a finite basis `b`. If the coordinates
of `f` have derivatives of order `i` in `Lᵖ`, so does `f`
(`Module.Basis.memLp_iteratedFDeriv_of_memLp_coord`). For `1 ≤ p`, with no integrability assumption
on the coordinates, the `Lᵖ` norm of `D^i f` is at most `∑ₗ ‖b l‖ ‖D^i (b.coord l ∘ f)‖_p`
(`Module.Basis.lpNorm_iteratedFDeriv_le_sum`).
-/

public section

open MeasureTheory

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedSpace ℝ G] {ι : Type*} {p : ENNReal} {μ : Measure E}

/-- If the `i`-th derivatives of the coordinates in a finite basis `b` of a `Cⁱ` map into a
normed space are in `Lᵖ`, so is the `i`-th derivative of the map. -/
theorem memLp_iteratedFDeriv_of_memLp_coord [Finite ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ}
    (hf : ContDiff ℝ i f) (hmem : ∀ l, MemLp (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ) :
    MemLp (iteratedFDeriv ℝ i f) p μ := by
  have := Fintype.ofFinite ι
  have : CompleteSpace 𝕜 := NormedAlgebra.Real.completeSpace 𝕜
  have : FiniteDimensional 𝕜 G := .of_basis b
  set L : ι → G →L[ℝ] 𝕜 := fun l ↦
    (LinearMap.toContinuousLinearMap (b.coord l)).toAddMonoidHom.toRealLinearMap
      (LinearMap.toContinuousLinearMap (b.coord l)).continuous
  set A : ι → 𝕜 →L[ℝ] G := fun l ↦
    (ContinuousLinearMap.toSpanSingleton 𝕜 (b l)).toAddMonoidHom.toRealLinearMap
      (ContinuousLinearMap.toSpanSingleton 𝕜 (b l)).continuous
  set c : ι → E → 𝕜 := fun l y ↦ b.coord l (f y)
  have hc (l : ι) : ContDiff ℝ i (c l) := (L l).contDiff.comp hf
  have hf' : f = fun y ↦ ∑ l, (A l ∘ c l) y :=
    funext fun y ↦ by simp [A, c, b.sum_repr (f y)]
  -- The `i`-th derivative of `f` is the sum of those of the terms `A l ∘ c l`.
  have hD : iteratedFDeriv ℝ i f = fun x ↦ ∑ l, iteratedFDeriv ℝ i (A l ∘ c l) x := by
    funext x
    conv_lhs => rw [hf']
    exact iteratedFDeriv_fun_sum_apply fun l _ ↦ ((A l).contDiff.comp (hc l)).contDiffAt
  rw [hD]
  exact memLp_finsetSum (ε' := ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) G) Finset.univ
    (f := fun l ↦ iteratedFDeriv ℝ i (A l ∘ c l)) fun l _ ↦
      (A l).memLp_iteratedFDeriv_comp_left (hc l) le_rfl (hmem l)

/-- For `1 ≤ p`, the `Lᵖ` norm of the `i`-th derivative of a `Cⁱ` map into a normed space with a
finite basis `b` is at most the sum of the `Lᵖ` norms of the `i`-th derivatives of its coordinates,
weighted by the norms of the basis vectors. If the derivative of the map is not in `Lᵖ`, the left
side is `0` by convention. -/
theorem lpNorm_iteratedFDeriv_le_sum [Fintype ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ}
    (hf : ContDiff ℝ i f) (hp : 1 ≤ p) :
    lpNorm (iteratedFDeriv ℝ i f) p μ ≤
      ∑ l, ‖b l‖ * lpNorm (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ := by
  have : CompleteSpace 𝕜 := NormedAlgebra.Real.completeSpace 𝕜
  have : FiniteDimensional 𝕜 G := .of_basis b
  set D : ι → E → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) 𝕜 :=
    fun l ↦ iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)
  by_cases hmemf : MemLp (iteratedFDeriv ℝ i f) p μ
  swap
  · rw [lpNorm_of_not_memLp hmemf]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) lpNorm_nonneg
  -- The coordinates are continuous, so their derivatives are in `Lᵖ` as well.
  have hmem (l : ι) : MemLp (D l) p μ :=
    ((LinearMap.toContinuousLinearMap (b.coord l)).toAddMonoidHom.toRealLinearMap
      (LinearMap.toContinuousLinearMap (b.coord l)).continuous).memLp_iteratedFDeriv_comp_left
      hf le_rfl hmemf
  set h : ι → E → ℝ := fun l ↦ ‖b l‖ • fun x ↦ ‖D l x‖
  have hterm (l : ι) : MemLp (h l) p μ := (hmem l).norm.const_smul _
  refine (lpNorm_mono_real (memLp_finsetSum' Finset.univ fun l _ ↦ hterm l)
    fun x ↦ ?_).trans ((lpNorm_sum_le (s := Finset.univ) (fun l _ ↦ hterm l) hp).trans_eq ?_)
  · simpa [Finset.sum_apply, h, D] using b.norm_iteratedFDeriv_le_sum (hf.contDiffAt (x := x))
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [lpNorm_const_smul, lpNorm_norm (hmem l).aestronglyMeasurable]
    simp [D]

end Module.Basis
