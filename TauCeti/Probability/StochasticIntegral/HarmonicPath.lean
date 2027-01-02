/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.GoodIntegrator.Basic
public import TauCeti.Probability.Process.SimpleProcess.HarmonicPath
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.StochasticIntegral.ControlProcess.BoundedInProbability
import TauCeti.Probability.StochasticIntegral.ControlProcess.OrthogonalIncrements
import TauCeti.Probability.StochasticIntegral.Extension.BoundedInProbability

/-!
# A path in `ℓ²` with a control process for the real integrands but not for the dual ones

Let `x = TauCeti.harmonicPath` be the path `x t = ∑_{n : 1 / (n + 1) ≤ t} (n + 1)⁻¹ e_n` in `ℓ²`,
seen as a deterministic process on a space with a measure `P`. This file shows that `x` has a
control process for the real integrands, that it has none for the integrands with values in the dual
of `ℓ²` if `P` is finite and nonzero, and that for the latter integrands the elementary integral has
no extension if `P` is nonzero.

* For the real integrands, `x` has a control process, because its increments over disjoint intervals
  are orthogonal and `∑ n, (n + 1)⁻²` converges.
* For the integrands with values in the dual of `ℓ²`, paired with `x` by evaluation, `x` is not a
  good integrator (`ContinuousLinearMap.IsGoodIntegrator`) if `P` is nonzero: as `∑ n, (n + 1)⁻¹`
  diverges, for every `C` some simple process bounded by `1` has an elementary integral at time `1`
  whose norm is everywhere at least `C`. So the elementary integral has no extension which satisfies
  the dominated convergence theorem, and `x` has no control process if `P` is moreover finite.

Hence, for a process with values in an infinite-dimensional Hilbert space, a control process for the
real integrands does not provide one for the dual integrands.

## Main statements

* `MeasureTheory.Filtration.isControlProcess_lsmul_harmonicPath`: a control process for the real
  integrands.
* `TauCeti.not_isGoodIntegrator_id_harmonicPath`: for the dual integrands and a nonzero measure, the
  path is not a good integrator.
* `TauCeti.not_isControlProcess_id_harmonicPath`: for the dual integrands and a finite nonzero
  measure, the path has no control process.
* `TauCeti.not_isElementaryIntegralExtension_id_harmonicPath`: for the dual integrands and a nonzero
  measure, the elementary integral against the path has no extension.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 23.15.

## Provenance

This example is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/HilbertSemimartingale/Counterexample.lean`. The statement on extensions and
the proofs here were written for this file.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal TauCeti.SimpleProcess

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- **The path has a control process for the real integrands**: the process
`1 + ∑_{n : 1 / (n + 1) ≤ t} (n + 1)⁻²`. -/
theorem _root_.MeasureTheory.Filtration.isControlProcess_lsmul_harmonicPath
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (ContinuousLinearMap.lsmul ℝ ℝ).IsControlProcess (fun t _ ↦ harmonicPath t)
      (fun t _ ↦ 1 + harmonicPathMeasure.real (Iic t)) 𝓕 P :=
  Adapted.isControlProcess_lsmul_one_add_of_norm_sub_sq_eq
    (A := fun t _ ↦ harmonicPathMeasure.real (Iic t)) (fun _ ↦ measurable_const)
    (fun _ _ ↦ measureReal_nonneg)
    (fun _ t ↦ tendsto_measureReal_Iic_nhdsGT ⟨t + 1, lt_add_one t, measure_ne_top _ _⟩)
    fun _ _ _ ↦ norm_harmonicPath_sub_sq

/-- **The path is not a good integrator for the dual integrands**: for a nonzero measure `P`, which
need not be finite, the path is not a good integrator for the integrands with values in the dual of
`ℓ²`, paired by evaluation. -/
theorem not_isGoodIntegrator_id_harmonicPath [NeZero P] :
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)).IsGoodIntegrator
      (fun t _ ↦ harmonicPath t) 𝓕 P := by
  intro h
  -- the elementary integrals of the simple processes bounded by `1` are unbounded at time `1`
  obtain ⟨ε, hε, hεP⟩ := exists_between (Measure.measure_univ_pos.2 (NeZero.ne P))
  obtain ⟨C, hC⟩ := ContinuousLinearMap.isGoodIntegrator_iff.1 h 1 ε hε
  obtain ⟨V, hV, hV_le⟩ := exists_simpleProcess_le_integralEval_harmonicPath 𝓕 C
  refine hεP.not_ge ((measure_mono fun ω _ ↦ ?_).trans (hC V hV))
  exact (hV_le ω).trans (Real.le_norm_self _)

/-- **The path has no control process for the dual integrands**: for a finite nonzero measure `P`,
the path has no control process for the integrands with values in the dual of `ℓ²`, paired by
evaluation, although it has one for the real integrands. -/
theorem not_isControlProcess_id_harmonicPath [IsFiniteMeasure P] [NeZero P] (A : ℝ≥0 → Ω → ℝ) :
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)).IsControlProcess
      (fun t _ ↦ harmonicPath t) A 𝓕 P := fun hA ↦
  not_isGoodIntegrator_id_harmonicPath (hA.isGoodIntegrator fun _ ↦ aestronglyMeasurable_const)

/-- **The elementary integral of the dual integrands against the path has no extension**: for a
nonzero measure `P`, which need not be finite, no extension on any domain satisfies the dominated
convergence theorem. -/
theorem not_isElementaryIntegralExtension_id_harmonicPath [NeZero P]
    (I : (ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)) → ℝ≥0 → Ω → ℝ)
    (S : Set (ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ))) :
    ¬ IsElementaryIntegralExtension (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ))
      (fun t _ ↦ harmonicPath t) 𝓕 P I S := fun hI ↦
  not_isGoodIntegrator_id_harmonicPath hI.isGoodIntegrator

end TauCeti
