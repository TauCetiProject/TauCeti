/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Linear equations along a family of tangent spaces

Let `i : Q → M` be a map into a manifold and let `L u q` be endomorphisms of the tangent spaces
`T_{i q} M`, jointly continuous in `(u, q) ∈ ℝ × Q` in tangent coordinates. For each `q`, the
linear equation `A' = L(u, q) A` for endomorphisms `A u` of `T_{i q} M` has at most one solution
with a given value at a given time.

This is the uniqueness step identifying the differentials of a time-dependent flow with the
solution of a prescribed variational equation, as in the contact flows with a prescribed
linearization along a submanifold.

## Main results

* `TauCeti.Manifold.eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates`: solutions of
  `A' = L(u, q) A` agreeing at one time agree everywhere, for `L` continuous in tangent
  coordinates.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Q : Type*} [TopologicalSpace Q] {i : Q → M}
  {L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}

/-- **Uniqueness for the linear equation `A' = L(u, q) A`.** If the endomorphisms `L u q` of
`T_{i q} M` are jointly continuous in `(u, q)` in tangent coordinates, then two solutions of
`A' = L(u, q) A` which agree at one time `s` agree at every time `t`. -/
theorem eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates
    (hL : ∀ p₀ : ℝ × Q, ContinuousAt
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (q : Q) {A B : ℝ → E →L[ℝ] E}
    (hA : ∀ u, HasDerivAt A ((L u q : E →L[ℝ] E).comp (A u)) u)
    (hB : ∀ u, HasDerivAt B ((L u q : E →L[ℝ] E).comp (B u)) u) {s : ℝ} (hs : A s = B s)
    (t : ℝ) : A t = B t :=
  congrFun (((ContinuousLinearMap.compL ℝ E E E).continuous.comp
    (continuous_of_continuousAt_inTangentCoordinates hL q)).eq_of_hasDerivAt_clm_apply hA hB hs) t

end TauCeti.Manifold
