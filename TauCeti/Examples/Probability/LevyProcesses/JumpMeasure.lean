/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Jump.Poisson
public import TauCeti.Probability.LevyProcesses.Poisson.Basic
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.MeasureTheory.Measure.Count.Enumeration
import TauCeti.Probability.InfinitelyDivisible.Uniqueness

/-!
# Examples: the jump measure of a Lévy process

The jumps of a Lévy process with Lévy measure `ν` form a Poisson random measure of intensity
`ds ⊗ ν`. In two cases the jump measure is known explicitly.

* The jump measure of a Poisson process `K` of rate `r` consists of the points `(τ, 1)` at the
  arrival times `τ` of `K`, on every path. It is a Poisson random measure of intensity
  `r ds ⊗ δ₁`, so the arrival times form a Poisson random measure of rate `r` on the half-line.
* The only triplet of the zero process is `(0, 0, 0)`, and its jump measure is `0`, the Poisson
  random measure of intensity `0`.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.JumpMeasure

variable {Ω : Type*}

/-! ### The Poisson process -/

/-- At an outcome where the process `K` has a simple counting path, its jump measure is the sum of
the unit masses at the points `(τ, 1)`, over the discontinuities `τ` of the path. -/
theorem levyJumpMeasure_of_isSimpleCountingPath {K : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hK : IsSimpleCountingPath (K · ω)) :
    levyJumpMeasure (fun t ω ↦ (K t ω : ℝ)) ω =
      Measure.sum fun τ : {τ : ℝ≥0 // ¬ ContinuousAt (K · ω) τ} ↦
        Measure.dirac ((τ : ℝ≥0), (1 : ℝ)) := by
  have hcast {s : ℝ≥0} (hs : ¬ ContinuousAt (K · ω) s) :
      (K s ω : ℝ) - Function.leftLim (fun t ↦ (K t ω : ℝ)) s = 1 := by
    have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ hK.continuousAt_zero)
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
    have hlim : Function.leftLim (fun t ↦ (K t ω : ℝ)) s = (Function.leftLim (K · ω) s : ℕ) :=
      leftLim_eq_of_tendsto <|
        (continuous_of_discreteTopology.tendsto _).comp (hK.monotone.tendsto_leftLim s)
    rw [hlim, ← hK.leftLim_add_one_eq_of_not_continuousAt hs]
    simp
  ext A hA
  rw [levyJumpMeasure_apply hK.isCadlag_natCast hA, sum_dirac_apply _ hA,
    ← Subtype.val_injective.encard_image]
  congr 2
  ext s
  by_cases hs : ContinuousAt (K · ω) s
  · have hcont : ContinuousAt (fun t ↦ (K t ω : ℝ)) s :=
      continuous_of_discreteTopology.continuousAt.comp hs
    have hs' := hcont.continuousWithinAt.leftLim_eq
    simp [hs, hs']
  · have hne : Function.leftLim (fun t ↦ (K t ω : ℝ)) s ≠ K s ω := fun h ↦ by
      simpa [h] using hcast hs
    simp [hs, hne, hcast hs]

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0}
  {K : ℝ≥0 → Ω → ℕ}

/-- **The points `(τ, 1)` of a Poisson process.** For a Poisson process of rate `r` all of whose
paths are simple counting paths, the points `(τ, 1)` at the arrival times `τ` form a Poisson random
measure of intensity `r ds ⊗ δ₁`. -/
theorem isPoissonRandomMeasure_sum_dirac_arrival
    (hK : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (K t ω : ℝ)) P)
    (hpath : ∀ ω, IsSimpleCountingPath (K · ω)) :
    IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun τ : {τ : ℝ≥0 // ¬ ContinuousAt (K · ω) τ} ↦
        Measure.dirac ((τ : ℝ≥0), (1 : ℝ)))
      (nnvolume.prod (r • Measure.dirac 1)) := by
  have hc (ω : Ω) := (hpath ω).isCadlag_natCast
  have h := IsLevyProcess.isPoissonRandomMeasure_levyJumpMeasure
    ⟨hK.isLevyProcessInLaw, ae_of_all _ hc⟩ hc (T := .poisson r)
    (by simpa using hK.hasLevyTriplet_map_eval 1)
  simpa only [funext fun ω ↦ levyJumpMeasure_of_isSimpleCountingPath (hpath ω),
    LevyTriplet.poisson_levyMeasure] using h

/-- **The arrival times of a Poisson process** of rate `r` form a Poisson random measure of
intensity `r ds` on the half-line. -/
example (hK : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (K t ω : ℝ)) P)
    (hpath : ∀ ω, IsSimpleCountingPath (K · ω)) :
    IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun τ : {τ : ℝ≥0 // ¬ ContinuousAt (K · ω) τ} ↦
        Measure.dirac (τ : ℝ≥0)) (r • nnvolume) := by
  have h := (isPoissonRandomMeasure_sum_dirac_arrival hK hpath).map measurable_fst
  simpa [Measure.map_sum measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    Measure.map_fst_prod] using h

/-! ### The zero process -/

/-- The triplet of the zero process is `(0, 0, 0)`, and no other. -/
example {T : LevyTriplet} : HasLevyTriplet (Measure.dirac 0) T ↔ T = 0 := by
  have h0 : HasLevyTriplet (Measure.dirac 0) 0 := by simp
  exact ⟨fun h ↦ h.unique h0, fun h ↦ h ▸ h0⟩

/-- The zero process has no jumps: its jump measure is `0` at every outcome. -/
example : levyJumpMeasure (0 : ℝ≥0 → Ω → ℝ) = 0 := by
  ext1 ω
  have hc : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ) := continuous_const
  exact (levyJumpMeasure_def _ _).trans <| (Cadlag.jumpPointMeasure_eq_zero_iff _).2 <| by
    simpa [Cadlag.coe_ofFun hc.isCadlag] using hc

end TauCeti.Examples.JumpMeasure
