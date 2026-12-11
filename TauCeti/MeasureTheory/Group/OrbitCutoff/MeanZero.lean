/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import Mathlib.Analysis.Convex.Integral

/-!
# A function of mean zero over a cocompact quotient is small where it is nearly constant

Let `Γ` be a discrete subgroup of a locally compact group `G` with `Γ C = G` for a compact set `C`.
If an almost everywhere strongly measurable left `Γ`-invariant function `f` has integral zero over
`Γ \ G` and stays within `D` of a value `c` on `C`, then `‖c‖ ≤ D`
(`Subgroup.norm_le_of_integral_cutoffMeasure_eq_zero`): every value of `f` lies in the closed ball
of radius `D` about `c`, hence so does its mean, which is `0`.

## Attribution

Adapted from `New.Space.norm_le_of_integral_eq_zero` in
`src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for the rational points of a unipotent
radical.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean
-/

public section

open MeasureTheory Metric Set
open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {μ : Measure G} [μ.IsHaarMeasure]

/-- **A function of mean zero is small where it is nearly constant**: if `Γ C = G` with `C` compact,
and an almost everywhere strongly measurable left `Γ`-invariant function `f` has integral zero
over `Γ \ G` and satisfies `dist (f x) c ≤ D` on `C`, then `‖c‖ ≤ D`. -/
theorem norm_le_of_integral_cutoffMeasure_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {C : Set G} (hC : IsCompact C)
    (hΓC : (Γ : Set G) * C = univ) {f : G → F} (hf : AEStronglyMeasurable f (Γ.cutoffMeasure μ))
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (h_zero : ∫ x, f x ∂Γ.cutoffMeasure μ = 0) {c : F}
    {D : ℝ} (hD : ∀ x ∈ C, dist (f x) c ≤ D) : ‖c‖ ≤ D := by
  have := Γ.isFiniteMeasure_cutoffMeasure_of_isCompact (μ := μ) hC hΓC
  -- Every value of `f` is a value on `C`, so lies within `D` of `c`; hence so does the mean.
  have h_near (x : G) : f x ∈ closedBall c D := by
    obtain ⟨γ, hγ, y, hy, rfl⟩ : x ∈ (Γ : Set G) * C := hΓC ▸ mem_univ x
    rw [mem_closedBall, hinv γ hγ y]
    exact hD y hy
  have h_mean : ⨍ x, f x ∂Γ.cutoffMeasure μ ∈ closedBall c D :=
    (convex_closedBall c D).average_mem isClosed_closedBall (.of_forall h_near) <|
      .of_bound hf (‖c‖ + D)
        (.of_forall fun x ↦ norm_le_of_mem_closedBall (h_near x))
  simpa [average_eq, h_zero] using h_mean

end Subgroup
