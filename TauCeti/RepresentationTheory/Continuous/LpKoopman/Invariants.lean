/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback

/-!
# Invariant vectors of the `Lᵖ` pullback representation

Let a monoid `M` act on `X` preserving `μ`. A class `f ∈ Lᵖ(μ; E)` is fixed by every Koopman
operator `C_m f = f ∘ (m • ·)` of `TauCeti.lpPullback` exactly when it is almost everywhere
strongly measurable for the invariant σ-algebra `TauCeti.aeSMulInvariants M μ`
(`TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`). This is the `Lᵖ` form of
`TauCeti.aestronglyMeasurable_aeSMulInvariants_iff`. No finiteness of `μ` is needed.

## Main results

* `TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`: the invariant vectors are the
  classes measurable for the invariant σ-algebra.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {M X 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}

/-- **Invariant vectors are the invariant-measurable classes.** A class `f ∈ Lᵖ` is fixed by every
Koopman operator `C_m` exactly when it is almost everywhere strongly measurable for the invariant
σ-algebra of the action. -/
theorem mem_invariants_lpPullback_iff_aestronglyMeasurable {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ hμ).invariants ↔
      AEStronglyMeasurable[aeSMulInvariants M μ] f μ :=
  mem_invariants_lpPullback_iff.trans (aestronglyMeasurable_aeSMulInvariants_iff
    (Lp.aestronglyMeasurable f) fun m ↦ (hμ m).quasiMeasurePreserving).symm

end TauCeti
