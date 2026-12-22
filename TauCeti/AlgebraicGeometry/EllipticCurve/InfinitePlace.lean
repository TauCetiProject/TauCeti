/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Weierstrass equations at infinite places

`WeierstrassCurve.map_embedding_of_isReal` identifies the complex equation at a real infinite
place with the base change of its real equation, using `InfinitePlace.embedding_of_isReal_apply`.

Mathlib's `WeierstrassCurve.map_Δ` computes the embedded discriminant, and its instance for
`WeierstrassCurve.map` preserves ellipticity. At the conjugate embedding, `WeierstrassCurve.map_map`
with `starRingEnd ℂ` gives the coefficientwise conjugate equation at the same place
(`InfinitePlace.mk_conjugate_eq`).
-/

public section

open NumberField

namespace WeierstrassCurve

/-- At a real infinite place, mapping the equation by the complex embedding agrees with mapping
by the real embedding and then extending coefficients along `algebraMap ℝ ℂ`. -/
theorem map_embedding_of_isReal {K : Type*} [Field K] (W : WeierstrassCurve K)
    {v : InfinitePlace K} (hv : v.IsReal) :
    W.map v.embedding = (W.map (v.embedding_of_isReal hv)).map (algebraMap ℝ ℂ) := by
  have h : (algebraMap ℝ ℂ).comp (v.embedding_of_isReal hv) = v.embedding := by
    apply RingHom.ext
    intro x
    simpa only [RingHom.comp_apply, Complex.coe_algebraMap] using v.embedding_of_isReal_apply hv x
  rw [map_map, h]

end WeierstrassCurve
