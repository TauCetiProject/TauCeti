/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.WithOne
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback

/-!
# The `Lᵖ` pullback representation of a semigroup action with an identity adjoined

A measure-preserving action of a semigroup `S` on `(X, μ)` extends to a measure-preserving action
of the monoid `WithOne S` (`TauCeti.measurePreserving_withOne_smul`), and so has a pullback
representation `TauCeti.lpPullback` of `(WithOne S)ᵐᵒᵖ` on `Lᵖ(μ; E)`. Its invariant vectors are
described by the semigroup parameters alone, since the adjoined identity fixes every vector.

## Main results

* `TauCeti.mem_invariants_lpPullback_withOne_iff`: the invariant vectors of the pullback
  representation of `(WithOne S)ᵐᵒᵖ` are the classes fixed by the pullbacks along the semigroup
  parameters.
-/

public section

namespace TauCeti

open MeasureTheory Filter
open scoped ENNReal

variable {S X 𝕜 E : Type*} [Semigroup S] [SemigroupAction S X] [MeasurableSpace X]
  {μ : Measure X} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hμ : ∀ s : S, MeasurePreserving (s • ·) μ μ)

/-- The invariant vectors of the pullback representation of the extended action are the classes
fixed by the pullback along every semigroup parameter. -/
theorem mem_invariants_lpPullback_withOne_iff {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ (measurePreserving_withOne_smul hμ)).invariants ↔
      ∀ s : S, (fun x ↦ f (s • x)) =ᵐ[μ] f := by
  rw [mem_invariants_lpPullback_iff]
  exact forall_withOne_smul_iff (P := fun g ↦ (fun x ↦ f (g x)) =ᵐ[μ] f) (EventuallyEq.refl _ _)

end TauCeti
