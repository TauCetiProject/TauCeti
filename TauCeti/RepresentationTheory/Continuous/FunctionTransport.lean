/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Transport of covariant functions through continuous intertwiners

Bounded continuous intertwiners preserve covariance, asymptotic comparison, boundedness, and
vanishing. These statements are independent of modular forms and of the upper half-plane.
-/

public section

open Asymptotics Filter
open scoped ContRepresentation Topology

variable {G X V W : Type*} [Monoid G] [MulAction G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}

namespace ContRepresentation

/-- Covariance of a vector-valued function, with an arbitrary scalar automorphy factor. -/
def IsCovariant (π : ContRepresentation ℂ G V) (j : G → X → ℂ) (F : X → V) : Prop :=
  ∀ g x, F (g • x) = j g x • π g (F x)

/-- A continuous intertwiner preserves covariance. -/
theorem IsCovariant.comp_intertwiner {j : G → X → ℂ} {F : X → V}
    (hF : π.IsCovariant j F) (T : π →ⁱL ρ) : ρ.IsCovariant j (fun x => T (F x)) := by
  intro g x
  simp only
  rw [hF, map_smul, T.isIntertwining]

end ContRepresentation

namespace ContIntertwiningMap

/-- A bounded intertwiner preserves an asymptotic comparison. -/
theorem isBigO_intertwiner (T : π →ⁱL ρ) {α E : Type*} [Norm E] {l : Filter α}
    {F : α → V} {b : α → E} (hF : F =O[l] b) : (fun x => T (F x)) =O[l] b :=
  (T.toContinuousLinearMap.isBigO_comp F l).trans hF

/-- A bounded intertwiner preserves boundedness along any filter. -/
theorem boundedAtFilter_intertwiner (T : π →ⁱL ρ) {α : Type*} {l : Filter α} {F : α → V}
    (hF : BoundedAtFilter l F) : BoundedAtFilter l (fun x => T (F x)) :=
  (T.toContinuousLinearMap.isBigO_comp F l).trans hF

/-- A bounded intertwiner preserves convergence to zero along any filter. -/
theorem zeroAtFilter_intertwiner (T : π →ⁱL ρ) {α : Type*} {l : Filter α} {F : α → V}
    (hF : ZeroAtFilter l F) : ZeroAtFilter l (fun x => T (F x)) := by
  rw [ZeroAtFilter] at hF ⊢
  -- Put the transported function in composition form so continuity composes directly with `hF`.
  change Tendsto (T.toContinuousLinearMap ∘ F) l (𝓝 0)
  simpa only [map_zero] using
    T.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hF

end ContIntertwiningMap
