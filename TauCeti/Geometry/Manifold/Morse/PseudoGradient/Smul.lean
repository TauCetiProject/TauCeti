/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Smul
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Perturbation
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-!
# Pseudo-gradients of a positive multiple of a Morse function

Let `f` be a Morse function and `c > 0` a constant. A Morse chart `φ` for `f` at `x`, in which
`f = f x + (1/2) Σᵢ wᵢ zᵢ²` with weights `wᵢ = ±1`, is a Morse chart for `c • f` once its
coordinates are multiplied by `√c` (`TauCeti.MorseChart.smul`): the chart and the weights do not
change. A vector field which is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in `φ` is the linear field of the
rescaled chart, since both sides of that equation are multiplied by `√c`. So a pseudo-gradient `X`
adapted to `f` is adapted to `c • f` (`TauCeti.IsAdaptedPseudoGradient.smul`), and it has the same
flow (`TauCeti.IsAdaptedPseudoGradient.smul_flow`), hence the same stable and unstable manifolds,
and it is Morse–Smale for `c • f` exactly when it is for `f`
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_smul_iff`).

This is the Morse–Bott statement `TauCeti.IsBottAdaptedPseudoGradient.smul` for Morse charts, whose
weights are never `0`. The Morse complex of `(c • f, X)` is compared with that of `(f, X)` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Smul`.

## Main declarations

* `TauCeti.MorseChart.smul`: a Morse chart for `f` as a Morse chart for `c • f`.
* `TauCeti.IsAdaptedPseudoGradient.smul`: a pseudo-gradient adapted to `f` is adapted to `c • f`.
* `TauCeti.IsAdaptedPseudoGradient.smul_flow`: with the same flow.
* `TauCeti.IsAdaptedPseudoGradient.isMorseSmale_smul_iff`: and the same Morse–Smale condition.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} {c : ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseChart

variable (φ : MorseChart E f x) (hc : 0 < c)

/-- A Morse chart for `f` is a Morse chart for `c • f`, for a constant `c > 0`: the chart and the
weights are those of `φ`, and the coordinates are `√c` times those of `φ`
(`TauCeti.MorseBottChart.smul`). -/
-- The body is exposed and reducible: the types of the orientations and frames of the rescaled
-- chart depend on its weights, which must reduce to those of `φ`, also during rewriting, for the
-- rescaling lemmas to be stated and used.
@[expose, reducible]
def smul : MorseChart E (c • f) x where
  toMorseBottChart := φ.toMorseBottChart.smul hc
  weight_eq_neg_one_or_eq_one := φ.weight_eq_neg_one_or_eq_one
  ncard_weight_neg := by
    rw [manifoldMorseIndex_smul_of_pos hc]
    exact φ.ncard_weight_neg

/-- The rescaled Morse chart has the same chart. -/
@[simp]
theorem smul_toChart : (φ.smul hc).toChart = φ.toChart :=
  rfl

/-- The rescaled Morse chart has the coordinates of `φ` multiplied by `√c`. -/
-- Not `@[simp]`: `simp` unfolds the reducible rescaled chart and reaches the right-hand side.
theorem smul_coord_apply (z : E) : (φ.smul hc).coord z = √c • φ.coord z :=
  φ.toMorseBottChart.smul_coord_apply hc z

/-- The rescaled Morse chart has the same weights. -/
@[simp]
theorem smul_weight : (φ.smul hc).weight = φ.weight :=
  rfl

/-- **Linear fields stay linear after rescaling.** If `X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in
the Morse chart `φ` of `f`, then it is the linear field of the rescaled chart of `c • f`. -/
theorem coord_mfderiv_smul
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∀ y ∈ (φ.smul hc).toChart.source,
      (φ.smul hc).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.smul hc).toChart y (X y)) =
        fun i ↦ -((φ.smul hc).weight i * (φ.smul hc).coord ((φ.smul hc).toChart y) i) :=
  φ.toMorseBottChart.coord_mfderiv_smul hc hφ

end MorseChart

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Rescaling the function.** If `X` is a pseudo-gradient adapted to `f`, then it is adapted to
`c • f` for every constant `c > 0`: near each critical point `X` is linear in the rescaled Morse
chart `TauCeti.MorseChart.smul` of `c • f`. -/
theorem smul (hX : IsAdaptedPseudoGradient f X) (hc : 0 < c) :
    IsAdaptedPseudoGradient (c • f) X where
  contMDiff := hX.contMDiff
  mvfderiv_apply_lt_zero := (hX.isBottAdaptedPseudoGradient.smul hc).mvfderiv_apply_lt_zero
  exists_morseChart y hy := by
    have hy' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 := by
      rw [← mem_criticalPoints_iff_mfderiv_eq_zero, ← criticalPoints_const_smul hc.ne',
        mem_criticalPoints_iff_mfderiv_eq_zero]
      exact hy
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart y hy'
    exact ⟨φ.smul hc, φ.coord_mfderiv_smul hc hφ⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] (hX : IsAdaptedPseudoGradient f X)
  (hc : 0 < c)

/-- **The flow does not change**: the pseudo-gradient `X`, adapted to `f` and to `c • f`, has a
single flow. -/
@[simp]
theorem smul_flow : (hX.smul hc).flow = hX.flow :=
  Flow.ext fun t y ↦ by rw [(hX.smul hc).flow_apply, hX.flow_apply]

/-- **The Morse–Smale condition does not change.** The pseudo-gradient `X` is Morse–Smale for
`c • f` exactly when it is Morse–Smale for `f`: the two functions have the same critical points,
and `X` has the same stable and unstable manifolds. -/
theorem isMorseSmale_smul_iff : (hX.smul hc).IsMorseSmale ↔ hX.IsMorseSmale := by
  refine ⟨fun h ↦ IsMorseSmale.of_forall fun _ _ _ _ _ hy ↦ ?_,
    fun h ↦ IsMorseSmale.of_forall fun _ _ _ _ _ hy ↦ ?_⟩
  · have h' := h.span_mtangentConeAt_sup_eq_top (by rwa [hX.smul_flow hc])
    rwa [hX.smul_flow hc] at h'
  · rw [hX.smul_flow hc] at hy ⊢
    exact h.span_mtangentConeAt_sup_eq_top hy

end IsAdaptedPseudoGradient

end TauCeti
