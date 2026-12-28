/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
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
  classes measurable for the invariant σ-algebra; `TauCeti.invariants_lpPullback_eq_lpMeas` is the
  equality with Mathlib's subspace `lpMeas`.
* `TauCeti.invariants_lpKoopman`: for a group action, `TauCeti.lpKoopman` and `TauCeti.lpPullback`
  have the same invariant vectors.
* `TauCeti.starProjection_invariants_lpPullback`, `TauCeti.starProjection_invariants_lpKoopman`: the
  orthogonal projection of `L²` onto the invariant vectors is the `L²` conditional expectation onto
  the invariant σ-algebra.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

section NormedRing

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

end NormedRing

section RCLike

variable {M X 𝕜 E : Type*} [Monoid M] [MulAction M X] [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X}
  {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}

/-- The invariant vectors of the pullback representation are Mathlib's subspace `lpMeas` of the
classes measurable for the invariant σ-algebra. -/
theorem invariants_lpPullback_eq_lpMeas [NormedSpace 𝕜 E] :
    (lpPullback 𝕜 E p μ hμ).invariants = lpMeas E 𝕜 (aeSMulInvariants M μ) p μ := by
  ext f
  rw [mem_invariants_lpPullback_iff_aestronglyMeasurable, mem_lpMeas_iff_aestronglyMeasurable]

/-- The orthogonal projection of `L²` onto the invariant vectors of the pullback representation is
the `L²` conditional expectation onto the invariant σ-algebra. No finiteness of `μ` is needed. -/
theorem starProjection_invariants_lpPullback [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (f : Lp E 2 μ) :
    (lpPullback 𝕜 E 2 μ hμ).invariants.starProjection f =
      (condExpL2 E 𝕜 (aeSMulInvariants_le (M := M) (μ := μ)) f : Lp E 2 μ) := by
  have : Fact (aeSMulInvariants M μ ≤ ‹MeasurableSpace X›) := ⟨aeSMulInvariants_le⟩
  simp only [invariants_lpPullback_eq_lpMeas]
  exact (Submodule.coe_orthogonalProjectionOnto_apply _ f).symm

end RCLike

section Group

variable {G X 𝕜 E : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ}

/-- For a group action, the representation `π(g) f = f ∘ (g⁻¹ • ·)` has the same invariant vectors
as the pullback representation `C_g f = f ∘ (g • ·)`. -/
theorem invariants_lpKoopman [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    (lpKoopman 𝕜 E p μ hμ).invariants = (lpPullback 𝕜 E p μ hμ).invariants := by
  ext f
  rw [mem_invariants_lpKoopman_iff, mem_invariants_lpPullback_iff]

/-- The orthogonal projection of `L²` onto the invariant vectors of the Koopman representation of a
group action is the `L²` conditional expectation onto the invariant σ-algebra. No finiteness of `μ`
is needed. -/
theorem starProjection_invariants_lpKoopman [RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (f : Lp E 2 μ) :
    (lpKoopman 𝕜 E 2 μ hμ).invariants.starProjection f =
      (condExpL2 E 𝕜 (aeSMulInvariants_le (M := G) (μ := μ)) f : Lp E 2 μ) := by
  simp only [invariants_lpKoopman, starProjection_invariants_lpPullback]

end Group

end TauCeti
