/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The tensor product of vector fields in Lebesgue spaces

On a finite-dimensional real inner product space `E`, the tensor product of two vector fields
`u` and `v` is the matrix field `(u ⊗ v)(x) h = ⟪v(x), h⟫ u(x)`. It is the nonlinearity of the
Navier–Stokes equations in divergence form, `(u · ∇) u = div (u ⊗ u)` for divergence-free `u`.
For `u, v ∈ Lʳ`, Hölder's inequality puts `u ⊗ v` in `Lᵖ`, where `1/p = 2/r`.

## Main declarations

* `TauCeti.tensorLpL`: the tensor product `(u, v) ↦ u ⊗ v` from `Lʳ × Lʳ` to `Lᵖ`.
* `TauCeti.coeFn_tensorLpL`: it is represented by the pointwise rank-one fields.
* `TauCeti.norm_tensorLpL_le`: Hölder's inequality `‖u ⊗ v‖_p ≤ ‖u‖_r ‖v‖_r`.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p]

variable (p) in
/-- The tensor product of two vector fields, `(u ⊗ v)(x) h = ⟪v(x), h⟫ u(x)`, as a continuous
bilinear map from `Lʳ × Lʳ` to `Lᵖ`, where `1/p = 2/r`. -/
def tensorLpL : Lp E r (volume : Measure E) →L[ℝ] Lp E r (volume : Measure E) →L[ℝ]
    Lp (E →L[ℝ] E) p (volume : Measure E) :=
  (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL volume r r p

/-- The tensor product is represented by the pointwise rank-one fields. -/
theorem coeFn_tensorLpL (u v : Lp E r (volume : Measure E)) :
    tensorLpL p u v =ᵐ[volume] fun x ↦ rankOne ℝ (u x) (v x) :=
  ContinuousLinearMap.coeFn_holder _ u v

omit [Fact (1 ≤ p)] in
/-- Hölder's inequality for a bilinear map of norm at most one. The spaces are variables because
instance search does not find the norm on the bilinear maps `E × E → (E →L[ℝ] E)`. -/
private theorem norm_holder_le {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : X →L[ℝ] X →L[ℝ] V)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (f g : Lp X r (volume : Measure E)) :
    ‖B.holder p f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine (B.norm_holder_apply_apply_le f g).trans ?_
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg f)
    (B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using hB x y)

/-- Hölder's inequality for the tensor product: `‖u ⊗ v‖_p ≤ ‖u‖_r ‖v‖_r` with `1/p = 2/r`. -/
theorem norm_tensorLpL_le (u v : Lp E r (volume : Measure E)) :
    ‖tensorLpL p u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_holder_le (V := E →L[ℝ] E) _ (fun x y ↦ (norm_rankOne x y).le) u v

end TauCeti
