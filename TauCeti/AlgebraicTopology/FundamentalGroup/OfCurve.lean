/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The loop class of a curve between two times

A continuous curve `γ : ℝ → X` passing through `x` at the times `s` and `t` defines a loop at `x`
by its affine reparametrization `τ ↦ γ (s + τ (t - s))`, `τ ∈ [0, 1]`.
`TauCeti.FundamentalGroup.ofCurve` is its class in `π₁(X, x)`, and
`TauCeti.FundamentalGroup.ofCurve_eq_fromPath` is its defining equation, through `Path.ofLine` and
`FundamentalGroup.fromPath`.

This lets statements about curves parametrized by `ℝ`, such as the holonomy of a connection from
time `s` to time `t`, be read on the fundamental group
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_ofCurve`).
-/

public section

namespace TauCeti.FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x : X} {γ : ℝ → X}

/-- The **loop class of a curve between two times**: for a continuous curve `γ` with `γ s = x` and
`γ t = x`, the class in `π₁(X, x)` of its affine reparametrization `τ ↦ γ (s + τ (t - s))`,
`τ ∈ [0, 1]`. -/
def ofCurve (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) :
    _root_.FundamentalGroup X x :=
  .fromPath (.mk (Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s)))
    (hγ.comp (by fun_prop)).continuousOn (by simpa using hs) (by simpa using ht)))

/-- The loop class of a curve between two times is the class of the restriction to `[0, 1]` of
its affine reparametrization `τ ↦ γ (s + τ (t - s))`. -/
theorem ofCurve_eq_fromPath (hγ : Continuous γ) {s t : ℝ} (hs : γ s = x) (ht : γ t = x) :
    ofCurve hγ hs ht = .fromPath (.mk (Path.ofLine (f := fun τ ↦ γ (s + τ * (t - s)))
      (hγ.comp (by fun_prop)).continuousOn (by simpa using hs) (by simpa using ht))) :=
  (rfl)

end TauCeti.FundamentalGroup
