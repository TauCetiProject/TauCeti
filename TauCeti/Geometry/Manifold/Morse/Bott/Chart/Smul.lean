/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Basic

/-!
# Morse–Bott charts of a positive multiple of a function

Let `φ` be a Morse–Bott chart of `f` at `x` (`TauCeti.MorseBottChart`), in which
`f y = f x + (1/2) Σᵢ wᵢ zᵢ²` for the coordinates `z = L (ψ y)`. For a constant `c > 0` the
function `c • f` is `c f x + (1/2) Σᵢ wᵢ (√c zᵢ)²`, so the same chart with the coordinates
`√c • L` and the same weights is a Morse–Bott chart of `c • f` at `x`
(`TauCeti.MorseBottChart.smul`). The linear field `z ↦ (-wᵢ zᵢ)ᵢ` is homogeneous of degree one in
the coordinates, so a vector field which is linear in `φ` is linear in the rescaled chart as well
(`TauCeti.MorseBottChart.coord_mfderiv_smul`). This is how an adapted pseudo-gradient of `f` is
one of `c • f` (`TauCeti.IsBottAdaptedPseudoGradient.smul`), as for the height `ε cos θ` of a
circle, whose standard metric is `ε` times that of `cos θ`.

## Main declarations

* `TauCeti.MorseBottChart.smul`: the Morse–Bott chart of `c • f`, for `c > 0`, with the same chart
  and weights and the coordinates scaled by `√c`.
* `TauCeti.MorseBottChart.coord_mfderiv_smul`: a field linear in `φ` is linear in `φ.smul hc`.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} {c : ℝ}

namespace MorseBottChart

variable (φ : MorseBottChart E f x) (hc : 0 < c)

/-- A Morse–Bott chart for `f` is a Morse–Bott chart for `c • f`, for a constant `c > 0`: the
chart and the weights are those of `φ`, and the coordinates are `√c` times those of `φ`. -/
-- The body is exposed and reducible: the types of the orientations and frames of the rescaled
-- chart depend on its weights, which must reduce to those of `φ`, also during rewriting, for the
-- rescaling lemmas of `TauCeti.Geometry.Manifold.Morse.Boundary.Smul` to be stated and used.
@[expose, reducible]
def smul : MorseBottChart E (c • f) x where
  toChart := φ.toChart
  mem_maximalAtlas := φ.mem_maximalAtlas
  mem_source := φ.mem_source
  apply_self := φ.apply_self
  coord := φ.coord.trans (LinearEquiv.smulOfNeZero ℝ _ √c (Real.sqrt_ne_zero'.2 hc))
  weight := φ.weight
  weight_eq_neg_one_or_eq_zero_or_eq_one := φ.weight_eq_neg_one_or_eq_zero_or_eq_one
  eq_quadratic y hy := by
    simp only [Pi.smul_apply, smul_eq_mul, φ.eq_quadratic y hy, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply, mul_pow, Real.sq_sqrt hc.le, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- The rescaled Morse–Bott chart has the same chart. -/
@[simp]
theorem smul_toChart : (φ.smul hc).toChart = φ.toChart :=
  rfl

/-- The rescaled Morse–Bott chart has the coordinates of `φ` multiplied by `√c`. -/
-- Not `@[simp]`: `simp` unfolds the reducible rescaled chart and reaches the right-hand side.
theorem smul_coord_apply (z : E) : (φ.smul hc).coord z = √c • φ.coord z :=
  rfl

/-- The rescaled Morse–Bott chart has the same weights. -/
@[simp]
theorem smul_weight : (φ.smul hc).weight = φ.weight :=
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M] {X : (y : M) → TangentSpace 𝓘(ℝ, E) y}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Linear fields stay linear after rescaling.** If `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in
the Morse–Bott chart `φ` of `f`, then it is the linear field of the rescaled chart of `c • f`: both
sides of the equation are multiplied by `√c`. -/
theorem coord_mfderiv_smul
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∀ y ∈ (φ.smul hc).toChart.source,
      (φ.smul hc).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.smul hc).toChart y (X y)) =
        fun i ↦ -((φ.smul hc).weight i * (φ.smul hc).coord ((φ.smul hc).toChart y) i) := by
  intro y hy
  rw [smul_toChart] at hy
  ext i
  -- The left side is `√c` times the coordinate of `X y` in `φ`, by definition of the rescaled
  -- chart; it is not rewritten, since the vector `X y` lives in a tangent space of the chart.
  refine (congrArg (√c * ·) (congrFun (hφ y hy) i)).trans ?_
  rw [smul_weight, smul_toChart, smul_coord_apply, Pi.smul_apply, smul_eq_mul]
  ring

end MorseBottChart

end TauCeti
