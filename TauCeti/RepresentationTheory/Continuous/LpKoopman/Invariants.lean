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
(`TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`). One direction holds because the
preimages under a representative of `f` are then invariant up to null sets; for the other, a
function strongly measurable for the invariant σ-algebra is almost everywhere fixed by each
`m • ·`, since countably many Borel sets separate the points of its separable range. No
finiteness of `μ` is needed.

## Main results

* `TauCeti.mem_invariants_lpPullback_iff_aestronglyMeasurable`: the invariant vectors are the
  classes measurable for the invariant σ-algebra.
-/

public section

namespace TauCeti

open MeasureTheory MulOpposite Filter
open scoped ENNReal

variable {M X 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}

/-- **Invariant vectors are the invariant-measurable classes.** A class `f ∈ Lᵖ` is fixed by every
Koopman operator `C_m` exactly when it is almost everywhere strongly measurable for the invariant
σ-algebra of the action. -/
theorem mem_invariants_lpPullback_iff_aestronglyMeasurable {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ hμ).invariants ↔
      AEStronglyMeasurable[aeSMulInvariants M μ] f μ := by
  borelize E
  rw [mem_invariants_lpPullback_iff]
  constructor
  · intro h
    have hf := Lp.stronglyMeasurable f
    refine (stronglyMeasurable_iff_measurable_separable.2
      ⟨?_, hf.isSeparable_range⟩).aestronglyMeasurable
    exact measurable_aeSMulInvariants_dom.2 ⟨hf.measurable, fun m t _ ↦ (h m).preimage t⟩
  · rintro ⟨g, hg, hfg⟩ m
    have hinv := (measurable_aeSMulInvariants_dom.1 hg.measurable).2 m
    have := hg.isSeparable_range.secondCountableTopology
    have hgg : g ∘ (m • ·) =ᵐ[μ] g :=
      EventuallyEq.of_eventually_mem_of_forall_separating_preimage MeasurableSet
        (s := Set.range g) (.of_forall fun _ ↦ ⟨_, rfl⟩) (.of_forall fun _ ↦ ⟨_, rfl⟩)
        fun U hU ↦ hinv U hU
    exact ((hμ m).quasiMeasurePreserving.ae_eq_comp hfg).trans (hgg.trans hfg.symm)

end TauCeti
