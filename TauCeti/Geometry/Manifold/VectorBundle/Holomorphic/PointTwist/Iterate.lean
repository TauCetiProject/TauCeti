/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic

/-!
# Iterated point twists of a holomorphic vector bundle

For a vector bundle `E` on a complex curve `X` and a point `x`, the bundles
`E(x), E(2x), E(3x), …` are obtained by twisting `E` repeatedly at `x`
(`TauCeti.pointTwistCore`). Their holomorphic sections are the sections of `E` with a pole of order
at most `1, 2, 3, …` at `x`. In the Riemann–Roch argument for an arbitrary holomorphic line bundle
`L` this is the staircase `L(n x)`, along which `h⁰ - h¹` rises by one at every step.

The coordinate core `TauCeti.iteratedPointTwistCore F E x n` is that of `E((n + 1) x)`: the first
twist is applied to `E` itself, and every further one to the core already built, so that each
stage is again a coordinate core carrying all the bundle instances.

## Main definitions

* `TauCeti.iteratedPointTwistCore`: the coordinate core of `E((n + 1) x)`.

## Main results

* `TauCeti.iteratedPointTwistCore.isContMDiff`: the iterated twists of a `C^n` bundle are `C^n`;
  for `n = ω` over `𝓘(ℂ)` they are holomorphic.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : X → Type*) [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- The coordinate core of the iterated point twist `E((n + 1) x)`: the point twist `E(x)` for
`n = 0`, and the point twist at `x` of the previous stage for `n + 1`. -/
def iteratedPointTwistCore (x : X) : ℕ → VectorBundleCore ℂ X F (X × Bool)
  | 0 => pointTwistCore F E x
  | n + 1 => pointTwistCore F (iteratedPointTwistCore x n).Fiber x

/-- The first iterated point twist is the point twist `E(x)`. -/
theorem iteratedPointTwistCore_zero (x : X) :
    iteratedPointTwistCore F E x 0 = pointTwistCore F E x :=
  (rfl)

/-- Each further iterated point twist is the point twist of the previous stage. -/
theorem iteratedPointTwistCore_succ (x : X) (n : ℕ) :
    iteratedPointTwistCore F E x (n + 1) =
      pointTwistCore F (iteratedPointTwistCore F E x n).Fiber x :=
  (rfl)

variable {F E} {n : ℕ∞ω} [IsManifold 𝓘(ℂ) n X] [ContMDiffVectorBundle n F E 𝓘(ℂ)]

/-- **The iterated point twists of a holomorphic bundle are holomorphic.** The coordinate changes
of `E((m + 1) x)` are `C^n` over `𝓘(ℂ)` when those of `E` are, since point twists of `C^n` bundles
are `C^n` (`TauCeti.signedPointTwistCore.isContMDiff`). -/
instance iteratedPointTwistCore.isContMDiff (x : X) (m : ℕ) :
    (iteratedPointTwistCore F E x m).IsContMDiff 𝓘(ℂ) n := by
  induction m with
  | zero => exact signedPointTwistCore.isContMDiff x true
  | succ m ih =>
    rw [iteratedPointTwistCore_succ]
    exact signedPointTwistCore.isContMDiff (E := (iteratedPointTwistCore F E x m).Fiber) x true

end TauCeti
