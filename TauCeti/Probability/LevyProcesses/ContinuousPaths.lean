/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.LevyProcesses.Gaussian
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Topology.Order.Cadlag

/-!
# Lévy processes with continuous paths

Let `X` be a Lévy process whose law at time `1` has the Lévy–Khintchine triplet `(b, σ², ν)`. Its
paths are almost surely continuous exactly when `ν = 0`. If moreover `σ² ≠ 0`, then
`(X t - b t) / σ` is a Brownian motion: up to drift and scale, Brownian motion is the only Lévy
process with continuous paths and `σ² ≠ 0`. The deterministic drift `t ↦ b t` has continuous paths
and `σ² = 0`.

For a measurable set `B` with `0 ∉ B`, almost surely no jump of `X` lies in `B` if and only if
`ν B = 0` (`TauCeti.IsLevyProcess.ae_forall_sub_leftLim_notMem_iff`). With `B` the set of nonzero
sizes, `ν = 0` if and only if the paths almost surely have no jump, and a càdlàg path without jumps
is continuous. For a Lévy process in law
with `ν = 0`, whose paths need not be càdlàg, the laws of `X` are Gaussian, and the
Kolmogorov–Chentsov theorem for Brownian motion gives a modification of `X` with continuous paths.
The paths of `X` itself need not be continuous: see
`TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous`.

## Main results

* `TauCeti.IsLevyProcessInLaw.levyMeasure_eq_zero_of_ae_continuous`: a Lévy process in law with
  almost surely continuous paths has Lévy measure `0`.
* `TauCeti.IsLevyProcessInLaw.exists_continuous_modification`: a Lévy process in law with Lévy
  measure `0` has a modification with continuous paths.
* `TauCeti.IsLevyProcess.ae_continuous_iff`: the paths of a Lévy process are almost surely
  continuous iff its Lévy measure is `0`.
* `TauCeti.IsLevyProcess.isBrownianReal_sub_div`: if `ν = 0` and `σ² ≠ 0`, then `(X t - b t) / σ`
  is a Brownian motion.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 21.1.
* A. Papapantoleon, *An introduction to Lévy processes with applications in finance*, lecture
  notes, 2008, §2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti

/-- If almost every path of a Lévy process in law is continuous, then its Lévy measure is `0`. -/
theorem IsLevyProcessInLaw.levyMeasure_eq_zero_of_ae_continuous (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    T.levyMeasure = 0 := by
  have hX' : IsLevyProcess X P := ⟨hX, hc.mono fun _ h ↦ h.isCadlag⟩
  -- Continuous paths have no jump in `{0}ᶜ`, and a Lévy measure has no atom at `0`.
  have h := (hX'.ae_forall_sub_leftLim_notMem_iff hT (measurableSet_singleton 0).compl (by simp)).1
    (hc.mono fun ω hω t ↦ by simp [hω.continuousWithinAt.leftLim_eq])
  rw [← Measure.measure_univ_eq_zero, ← union_compl_self {(0 : ℝ)}]
  exact measure_union_null T.measure_zero h

/-- A Lévy process in law with Lévy measure `0` has a modification with measurable coordinates, all
of whose paths are continuous. Its own paths need not be continuous. -/
theorem IsLevyProcessInLaw.exists_continuous_modification (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : T.levyMeasure = 0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  have h1 := hT.eq_gaussianReal hν
  rcases eq_or_ne T.gaussVar 0 with hσ | hσ
  · -- If `σ² = 0`, then `X t = b t` almost surely.
    refine ⟨fun t _ ↦ t * T.drift, fun _ ↦ measurable_const, fun _ ↦ by fun_prop, fun t ↦ ?_⟩
    have h := hX.map_eval_eq_gaussianReal h1 t
    rw [hσ, mul_zero, gaussianReal_zero_var] at h
    exact (HasLaw.mk (hX.aemeasurable t) h).ae_eq_of_dirac.symm
  · -- Otherwise `(X t - b t) / σ` is a pre-Brownian motion.
    obtain ⟨W, hWm, hWc, -, hW⟩ :=
      (hX.isPreBrownianReal_sub_div h1 hσ).exists_continuous_modification
    refine ⟨fun t ω ↦ √T.gaussVar * W t ω + T.drift * t, fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
    · have := hWm t
      fun_prop
    · have := hWc ω
      fun_prop
    · filter_upwards [hW t] with ω hω
      rw [hω, mul_div_cancel₀ _ (by simpa using hσ), sub_add_cancel]

/-- **Lévy processes with continuous paths** (Sato, Theorem 21.1). If the law of `X 1` has the
triplet `T`, the paths of the Lévy process `X` are almost surely continuous iff the Lévy measure of
`T` is `0`. -/
theorem IsLevyProcess.ae_continuous_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ↔ T.levyMeasure = 0 := by
  refine ⟨hX.levyMeasure_eq_zero_of_ae_continuous hT, fun hν ↦ ?_⟩
  filter_upwards [hX.ae_isCadlag, (hX.ae_forall_sub_leftLim_notMem_iff hT
    (measurableSet_singleton 0).compl (by simp)).2 (by simp [hν])] with ω hω h
  -- A càdlàg path without jumps is continuous.
  exact continuous_iff_continuousAt.2 fun t ↦
    hω.inseparable_leftLim_iff.1 (.symm (.of_eq (by simpa [sub_eq_zero] using h t)))

/-- **Brownian motion with drift.** If the law of `X 1` has the triplet `(b, σ², 0)` with
`σ² ≠ 0`, then the Lévy process `X` is a Brownian motion with drift: `(X t - b t) / σ` is a
Brownian motion. -/
theorem IsLevyProcess.isBrownianReal_sub_div (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : T.levyMeasure = 0) (hσ : T.gaussVar ≠ 0) :
    IsBrownianReal (fun t ω ↦ (X t ω - T.drift * t) / √T.gaussVar) P where
  toIsPreBrownianReal := hX.isPreBrownianReal_sub_div (hT.eq_gaussianReal hν) hσ
  cont := ((hX.ae_continuous_iff hT).2 hν).mono fun ω hω ↦ by fun_prop

end TauCeti
