/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Postcomposition
import TauCeti.Analysis.Normed.Module.FiniteDimension.Coord
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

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

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedSpace ℝ G] {ι : Type*} {p : ENNReal} {μ : Measure E}

/-- If the `i`-th derivatives of the coordinates in a finite basis `b` of a `Cⁱ` map into a
normed space are in `Lᵖ`, so is the `i`-th derivative of the map. -/
theorem memLp_iteratedFDeriv_of_memLp_coord [Finite ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ}
    (hf : ContDiff ℝ i f) (hmem : ∀ l, MemLp (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ) :
    MemLp (iteratedFDeriv ℝ i f) p μ := by
  have := Fintype.ofFinite ι
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  have : IsScalarTower ℝ 𝕜 G := Real.isScalarTower
  set L : ι → G →L[ℝ] 𝕜 := fun l ↦
    (⟨b.coord l, b.continuous_coord l⟩ : G →L[𝕜] 𝕜).restrictScalars ℝ
  set A : ι → 𝕜 →L[ℝ] G := fun l ↦
    (ContinuousLinearMap.toSpanSingleton 𝕜 (b l)).restrictScalars ℝ
  set c : ι → E → 𝕜 := fun l y ↦ b.coord l (f y)
  have hc (l : ι) : ContDiff ℝ i (c l) := (L l).contDiff.comp hf
  have hf' : f = fun y ↦ ∑ l, (A l ∘ c l) y :=
    funext fun y ↦ by simp [A, c, b.sum_repr (f y)]
  -- The `i`-th derivative of `f` is the sum of those of the terms `A l ∘ c l`.
  rw [hf', iteratedFDeriv_sum (f := fun l ↦ A l ∘ c l) fun l _ ↦ (A l).contDiff.comp (hc l)]
  exact memLp_finsetSum' (ε' := ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) G) Finset.univ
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
  have : IsScalarTower ℝ 𝕜 G := Real.isScalarTower
  set L : ι → G →L[ℝ] 𝕜 := fun l ↦
    (⟨b.coord l, b.continuous_coord l⟩ : G →L[𝕜] 𝕜).restrictScalars ℝ
  set D : ι → E → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) 𝕜 :=
    fun l ↦ iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)
  -- The coordinates are continuous, so their derivatives are in `Lᵖ` when that of `f` is.
  refine (lpNorm_le_sum_lpNorm_of_memLp_imp hp (g := fun l ↦ ‖b l‖ • D l) (fun hmemf l _ ↦
    ((L l).memLp_iteratedFDeriv_comp_left hf le_rfl hmemf).const_smul _)
    (.of_forall fun x ↦ ?_)).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
  · simpa [norm_smul, D] using b.norm_iteratedFDeriv_le_sum (hf.contDiffAt (x := x))
  · rw [lpNorm_const_smul]
    simp [D]

end Module.Basis
