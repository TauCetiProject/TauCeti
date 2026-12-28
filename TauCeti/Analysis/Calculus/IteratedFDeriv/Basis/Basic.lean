/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Normed.Algebra.RealField

/-!
# Iterated derivatives of a map and of its coordinates in a basis

Let `b` be a finite basis of a normed space `G` over a normed field `𝕜` which is a normed
`ℝ`-algebra, such as `ℝ` or `ℂ`, and `f : E → G` a map on a real normed space that is `C^i` at a
point `x`. Since `f = ∑ₗ (b.coord l ∘ f) • b l`, the `i`-th derivative of `f` at `x` is bounded by
those of its coordinates:
`‖D^i f(x)‖ ≤ ∑ₗ ‖b l‖ ‖D^i (b.coord l ∘ f)(x)‖` (`Module.Basis.norm_iteratedFDeriv_le_sum`).
The derivatives are taken over `ℝ`, so for a complex space `G` the coordinates are complex-valued
functions of a real variable, as for the frame coefficients of a section of a complex vector bundle
over a real manifold.
-/

public section

namespace Module.Basis

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedSpace ℝ G] {ι : Type*}

/-- Each coordinate functional of a finite basis is a continuous `ℝ`-linear map. -/
theorem exists_continuousLinearMap_eq_coord [Finite ι] (b : Basis ι 𝕜 G) (l : ι) :
    ∃ L : G →L[ℝ] 𝕜, ∀ z, L z = b.coord l z := by
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  have : CompleteSpace 𝕜 := NormedAlgebra.Real.completeSpace 𝕜
  have : FiniteDimensional 𝕜 G := .of_basis b
  have : IsScalarTower ℝ 𝕜 G := Real.isScalarTower
  exact ⟨(LinearMap.toContinuousLinearMap (b.coord l)).restrictScalars ℝ, fun _ ↦ rfl⟩

/-- The `i`-th derivative at `x` of a map into a normed space that is `C^i` at `x` is bounded by
the `i`-th derivatives at `x` of its coordinates in a finite basis `b`, weighted by the norms of the
basis vectors. -/
theorem norm_iteratedFDeriv_le_sum [Fintype ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ} {x : E}
    (hf : ContDiffAt ℝ i f x) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ ∑ l, ‖b l‖ * ‖iteratedFDeriv ℝ i (fun y ↦ b.coord l (f y)) x‖ := by
  let : NontriviallyNormedField 𝕜 := ⟨NormedSpace.exists_lt_norm ℝ 𝕜 1⟩
  -- The coordinates and the maps `z ↦ z • b l`, as continuous `ℝ`-linear maps.
  have : IsScalarTower ℝ 𝕜 G := Real.isScalarTower
  choose L hL using b.exists_continuousLinearMap_eq_coord
  set A : ι → 𝕜 →L[ℝ] G := fun l ↦
    (ContinuousLinearMap.toSpanSingleton 𝕜 (b l)).restrictScalars ℝ
  have hΛ (l : ι) : ContDiffAt ℝ i (fun y ↦ b.coord l (f y)) x := by
    simpa only [Function.comp_def, hL] using (L l).contDiff.contDiffAt.comp x hf
  have hf' : f = fun y ↦ ∑ l, A l (b.coord l (f y)) :=
    funext fun y ↦ by simp [A, b.sum_repr (f y)]
  nth_rewrite 1 [hf']
  refine (TauCeti.norm_iteratedFDeriv_sum_comp_left_le (𝕜 := ℝ) Finset.univ A fun l _ ↦
    hΛ l).trans (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simp [A, ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]

end Module.Basis
