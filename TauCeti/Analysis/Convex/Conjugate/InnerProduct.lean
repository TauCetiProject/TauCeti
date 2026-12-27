/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Conjugates for the inner product and for the evaluation pairing

On a real inner product space `E` a function `f : E → EReal` has two natural Fenchel conjugates:
`fenchelConjugate (innerₗ E) f`, a function on `E`, and
`fenchelConjugate (topDualPairing ℝ E).flip f`, a function on the continuous dual `StrongDual ℝ E`.
The first is the second read through `innerSL ℝ`: the conjugate for the inner product at `y` is
the conjugate for the evaluation pairing at the functional `⟪y, ·⟫`. This transfers duality
theorems proved for the evaluation pairing, such as Fenchel–Rockafellar duality, to the inner
product. The same correspondence for subgradients is
`TauCeti.mem_subdifferential_innerₗ_iff`.

## Main results

* `TauCeti.fenchelConjugate_topDualPairing_flip_innerSL`: the conjugate for the evaluation pairing
  at `innerSL ℝ y` is the conjugate for the inner product at `y`.
* `TauCeti.fenchelConjugate_topDualPairing_flip_toDual`: the same at the functional
  `InnerProductSpace.toDual ℝ E y`, on a Hilbert space.
-/

public section

namespace TauCeti

open RealInnerProductSpace

/-- The conjugate of `f` for the evaluation pairing at the functional `innerSL ℝ y = ⟪y, ·⟫` is its
conjugate for the inner product at `y`. -/
@[simp]
theorem fenchelConjugate_topDualPairing_flip_innerSL {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) (y : E) :
    fenchelConjugate (topDualPairing ℝ E).flip f (innerSL ℝ y) =
      fenchelConjugate (innerₗ E) f y := by
  simp [fenchelConjugate_apply, real_inner_comm]

/-- On a real Hilbert space, the conjugate of `f` for the evaluation pairing at the functional
`InnerProductSpace.toDual ℝ E y` is its conjugate for the inner product at `y`. Every continuous
linear functional is of this form, so the conjugate for the evaluation pairing is the conjugate for
the inner product read through the Riesz isomorphism. -/
@[simp]
theorem fenchelConjugate_topDualPairing_flip_toDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal) (y : E) :
    fenchelConjugate (topDualPairing ℝ E).flip f (InnerProductSpace.toDual ℝ E y) =
      fenchelConjugate (innerₗ E) f y := by
  have h : InnerProductSpace.toDual ℝ E y = innerSL ℝ y := by
    ext z
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [h, fenchelConjugate_topDualPairing_flip_innerSL]

end TauCeti
