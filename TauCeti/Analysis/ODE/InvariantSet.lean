/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic

/-!
# Invariant sets of an autonomous ODE

A set `T` is invariant under the autonomous field `f` when every solution of `x′ = f x` on an
interval of times containing `0` that starts in `T` stays in `T`, forwards and backwards in time.
Solutions are stated with Mathlib's `IsIntegralCurveOn`, so no maximal solution and no global flow
is needed.

## Main definitions

* `TauCeti.IsInvariantSet f T`: every solution of `x′ = f x` starting in `T` stays in `T`.

## Main results

* `TauCeti.IsInvariantSet.mapsTo`: a solution on an interval of times containing `0` that starts in
  an invariant set maps the interval into it.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {T : Set E}

/-- A set `T` is *invariant* under the autonomous field `f` if every solution of `x′ = f x` on an
interval of times containing `0` that starts in `T` stays in `T`. When solutions are unique, as
for a `C¹` field, each such solution is a restriction of the maximal one, so this says that `T`
contains the whole maximal orbit through each of its points (Teschl, §6.3). -/
def IsInvariantSet (f : E → E) (T : Set E) : Prop :=
  ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → ∀ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ f) J →
    γ 0 ∈ T → Set.MapsTo γ J T

/-- Unfolds `TauCeti.IsInvariantSet`. -/
theorem isInvariantSet_iff :
    IsInvariantSet f T ↔ ∀ J : Set ℝ, J.OrdConnected → 0 ∈ J → ∀ γ : ℝ → E,
      IsIntegralCurveOn γ (fun _ ↦ f) J → γ 0 ∈ T → Set.MapsTo γ J T :=
  Iff.rfl

/-- A solution on an interval of times containing `0` that starts in an invariant set stays in
it. -/
theorem IsInvariantSet.mapsTo (hT : IsInvariantSet f T) {J : Set ℝ}
    (hJ : J.OrdConnected) (h₀ : 0 ∈ J) {γ : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ f) J)
    (hγ₀ : γ 0 ∈ T) : Set.MapsTo γ J T :=
  hT J hJ h₀ γ hγ hγ₀

end TauCeti
