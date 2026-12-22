/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# The Riemann sphere is not a Stein manifold

The Riemann sphere `OnePoint ℂ` is a compact infinite complex manifold without boundary, whereas a
compact Stein manifold without boundary is finite
(`TauCeti.IsSteinManifold.finite_of_compactSpace`). Hence `OnePoint ℂ` is not Stein.

## Main declarations

* `TauCeti.not_isSteinManifold_onePoint_complex`: `OnePoint ℂ` is not a Stein manifold.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  Definition 5.1.3.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter IV, §1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

/-- The Riemann sphere `OnePoint ℂ` is not a Stein manifold. -/
theorem not_isSteinManifold_onePoint_complex : ¬ IsSteinManifold 𝓘(ℂ) (OnePoint ℂ) := fun _ ↦ by
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := .of_le (n := ω) (by simp)
  have := IsSteinManifold.finite_of_compactSpace (M := OnePoint ℂ) 𝓘(ℂ)
  exact _root_.not_finite (α := OnePoint ℂ)

end TauCeti
