/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Gradient
public import TauCeti.Analysis.Holder.OpenSet.Laplacian
public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Operator
public import TauCeti.Analysis.Holder.Product

/-!
# The minimal graph operator between Hölder spaces

Let `Ω` be a convex open set of a finite-dimensional real inner product space `E` and
`α ≤ 1`. The minimal graph operator in nondivergence form,

`M(u) = (1 + ‖∇u‖²) Δu - D²u(∇u, ∇u)`,

is a cubic polynomial in the first and second derivatives of `u`. On `C^{2,α}(Ω)` the fields
`Du`, `∇u`, `D²u` and `Δu` depend continuously and linearly on `u`, with values in `C^{0,α}(Ω)`
(for `Du` and `∇u` this uses the convexity of `Ω`), and pointwise products are continuous
bilinear maps of
`C^{0,α}(Ω)` (`ContinuousLinearMap.compCkHolderOn₂`). Hence `M` is a smooth map
`C^{2,α}(Ω) → C^{0,α}(Ω)`. Its cubic part vanishes to second order at `0`, so its derivative at `0`
is the Laplacian. This is the smoothness and the linearization used by the implicit-function
argument for the small-data Dirichlet problem.

## Main declarations

* `TauCeti.MinimalGraph.holderNondivergenceOperator`: the operator
  `C^{2,α}(Ω) → C^{0,α}(Ω)`.
* `TauCeti.MinimalGraph.holderNondivergenceOperator_apply`: it agrees pointwise with
  `TauCeti.MinimalGraph.nondivergenceOperator` of the extension by zero.
* `TauCeti.MinimalGraph.holderNondivergenceOperator_eq_zero_iff`: it vanishes exactly at the
  solutions of the minimal graph equation.
* `TauCeti.MinimalGraph.contDiff_holderNondivergenceOperator`: it is smooth.
* `TauCeti.MinimalGraph.hasFDerivAt_holderNondivergenceOperator_zero`: its derivative at `0` is
  the Laplacian `TauCeti.CkHolderSpaceOn.laplacianC0L`.
-/

public noncomputable section

open InnerProductSpace TopologicalSpace
open scoped NNReal Gradient Laplacian ContDiff

namespace TauCeti.MinimalGraph

open CkHolderSpaceOn

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Opens E}

variable (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)

local notation "firstDerivative" => inclusionSuccL (k := 0) hconv hα ∘L fderivL 1 α Ω ℝ
local notation "firstGradient" => inclusionSuccL (k := 0) hconv hα ∘L gradientL 1 α Ω
local notation "secondDerivative" => secondFDerivL 0 α Ω ℝ
local notation "laplacian" => laplacianC0L α Ω ℝ

/-- The minimal graph operator `M(u) = (1 + ‖∇u‖²) Δu - D²u(∇u, ∇u)` as a map from
`C^{2,α}(Ω)` to `C^{0,α}(Ω)`, for a convex open set `Ω` and `α ≤ 1`. -/
def holderNondivergenceOperator (u : CkHolderSpaceOn 2 α Ω ℝ) : CkHolderSpaceOn 0 α Ω ℝ :=
  laplacian u +
    (ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα
        (firstDerivative u) (firstGradient u)) (laplacian u) -
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα
      ((ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα (secondDerivative u)
        (firstGradient u)) (firstGradient u)

/-- The Hölder-space minimal graph operator agrees pointwise with the minimal graph operator of
the extension by zero. -/
@[simp]
theorem holderNondivergenceOperator_apply (u : CkHolderSpaceOn 2 α Ω ℝ) (x : Ω) :
    holderNondivergenceOperator hconv hα u x = nondivergenceOperator u.extend x := by
  rw [nondivergenceOperator_eq]
  simp only [holderNondivergenceOperator, CkHolderSpaceOn.coe_sub, CkHolderSpaceOn.coe_add,
    Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.compCkHolderOn₂_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inclusionSuccL_apply, fderivL_apply, gradientL_apply, laplacianC0L_apply, secondFDerivL_apply]
  have hg : fderiv ℝ u.extend x (∇ u.extend x) = ‖∇ u.extend x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, gradient, toDual_symm_apply]
  rw [hg]
  ring

/-- The Hölder-space minimal graph operator vanishes at `u` exactly when the extension by zero of
`u` solves the minimal graph equation on `Ω`. -/
theorem holderNondivergenceOperator_eq_zero_iff {u : CkHolderSpaceOn 2 α Ω ℝ} :
    holderNondivergenceOperator hconv hα u = 0 ↔
      ∀ x : Ω, nondivergenceOperator u.extend x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ CkHolderSpaceOn.ext fun x ↦ ?_⟩
  · rw [← holderNondivergenceOperator_apply hconv hα, h, CkHolderSpaceOn.coe_zero, Pi.zero_apply]
  · rw [holderNondivergenceOperator_apply, h, CkHolderSpaceOn.coe_zero, Pi.zero_apply]

/-- The Hölder-space minimal graph operator vanishes at `0`. -/
@[simp]
theorem holderNondivergenceOperator_zero :
    holderNondivergenceOperator (α := α) hconv hα (0 : CkHolderSpaceOn 2 α Ω ℝ) = 0 :=
  (holderNondivergenceOperator_eq_zero_iff hconv hα).2 fun x ↦ by
    rw [CkHolderSpaceOn.extend_zero]
    exact nondivergenceOperator_const 0 (x : E)

/-- The Hölder-space minimal graph operator is smooth. -/
theorem contDiff_holderNondivergenceOperator {n : WithTop ℕ∞} :
    ContDiff ℝ n (holderNondivergenceOperator (α := α) hconv hα) := by
  have hD := (firstDerivative).contDiff (n := n)
  have hG := (firstGradient).contDiff (n := n)
  have hL := (laplacian).contDiff (n := n)
  have hH := (secondDerivative).contDiff (n := n)
  have hsq := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).contDiff.comp
    hD).clm_apply hG
  have hcub := (((ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα).contDiff.comp
    hsq).clm_apply hL
  have hQ := (((ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).compCkHolderOn₂ hconv
    hα).contDiff.comp hH).clm_apply hG
  have hT := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).contDiff.comp
    hQ).clm_apply hG
  exact (hL.add hcub).sub hT

/-- The derivative at `0` of the Hölder-space minimal graph operator is the Laplacian. -/
theorem hasFDerivAt_holderNondivergenceOperator_zero :
    HasFDerivAt (holderNondivergenceOperator (α := α) hconv hα) laplacian 0 := by
  have hD := (firstDerivative).hasFDerivAt (x := 0)
  have hG := (firstGradient).hasFDerivAt (x := 0)
  have hL := (laplacian).hasFDerivAt (x := 0)
  have hH := (secondDerivative).hasFDerivAt (x := 0)
  have hsq := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv
    hα).hasFDerivAt.comp _ hD).clm_apply hG
  have hcub := (((ContinuousLinearMap.mul ℝ ℝ).compCkHolderOn₂ hconv hα).hasFDerivAt.comp _
    hsq).clm_apply hL
  have hQ := (((ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).compCkHolderOn₂ hconv
    hα).hasFDerivAt.comp _ hH).clm_apply hG
  have hT := (((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).compCkHolderOn₂ hconv hα).hasFDerivAt.comp _
    hQ).clm_apply hG
  convert (hL.add hcub).sub hT using 1 <;> ext1 v <;>
    simp [Function.comp_apply, holderNondivergenceOperator]

end TauCeti.MinimalGraph
