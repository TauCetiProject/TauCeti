/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The model of manifolds with boundary, in every dimension

Mathlib's model `𝓡∂ n` of `n`-manifolds with boundary is the half-space `{x | 0 ≤ x 0}` in `ℝⁿ`,
which exists only for `n ≠ 0`. A manifold of dimension zero has no boundary, so its model is `ℝ⁰`.
Statements about manifolds with boundary of an arbitrary dimension `n`, such as the exact sequences
of bordism groups, need one model for all `n`: `TauCeti.borderedModel n` is `𝓡 0` for `n = 0` and
`𝓡∂ n` for `n > 0`.

## Main definitions

* `TauCeti.BorderedModelSpace n`: the model space, `ℝ⁰` or the half-space.
* `TauCeti.borderedModel n`: the model with corners.
-/

@[expose] public section

open scoped Manifold

namespace TauCeti

/-- The model space of `n`-manifolds with boundary: the Euclidean half-space for `n > 0`, and the
point `ℝ⁰` for `n = 0`. -/
@[reducible] def BorderedModelSpace : ℕ → Type
  | 0 => EuclideanSpace ℝ (Fin 0)
  | n + 1 => EuclideanHalfSpace (n + 1)

instance : (n : ℕ) → TopologicalSpace (BorderedModelSpace n)
  | 0 => inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 0)))
  | n + 1 => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace (n + 1)))

/-- The model with corners of `n`-manifolds with boundary: `𝓡∂ n` for `n > 0`, and `𝓡 0` for
`n = 0`. -/
@[reducible] noncomputable def borderedModel :
    (n : ℕ) → ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (BorderedModelSpace n)
  | 0 => 𝓡 0
  | n + 1 => 𝓡∂ (n + 1)

end TauCeti
