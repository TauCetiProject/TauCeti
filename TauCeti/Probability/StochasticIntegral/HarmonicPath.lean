/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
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
* For the integrands with values in the dual of `ℓ²`, paired with `x` by evaluation, the elementary
  integrals of the simple processes bounded by `1` are not bounded in probability if `P` is finite
  and nonzero, because `∑ n, (n + 1)⁻¹` diverges. So `x` has no control process for such a `P`. For
  the same reason its elementary integral has no extension which satisfies the dominated convergence
  theorem; this only needs `P` to be nonzero.

Hence, for a process with values in an infinite-dimensional Hilbert space, a control process for the
real integrands does not provide one for the dual integrands.

## Main statements

* `MeasureTheory.Filtration.isControlProcess_lsmul_harmonicPath`: a control process for the real
  integrands.
* `TauCeti.not_isBoundedInProbabilityAlong_integralEval_harmonicPath`: for the dual integrands
  and a finite nonzero measure, the path is not a good integrator.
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

/-- **The path is not a good integrator for the dual integrands**: for a finite nonzero measure `P`,
the elementary integrals at time `1` of the simple processes with values in the dual of `ℓ²`,
bounded by `1` and paired by evaluation, are not bounded in probability. -/
theorem not_isBoundedInProbabilityAlong_integralEval_harmonicPath [IsFiniteMeasure P] [NeZero P] :
    ¬ IsBoundedInProbabilityAlong
      (fun _ : {V : SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕 // ∀ s ω, ‖V s ω‖ ≤ 1} ↦ P)
      (fun V ↦ (V.val ●L fun t _ ↦ harmonicPath t) 1) ⊤ := by
  intro h
  obtain ⟨C, -, hC⟩ := isBoundedInProbabilityAlong_iff.1 h (P.real univ / 2)
    (half_pos measureReal_univ_pos)
  obtain ⟨V, hV, hV_le⟩ := exists_simpleProcess_le_integralEval_harmonicPath 𝓕 (C + 1)
  have h_univ : {ω | C < ‖(V ●L fun t _ ↦ harmonicPath t) 1 ω‖} = univ :=
    eq_univ_of_forall fun ω ↦
      (lt_add_one C).trans_le ((hV_le ω).trans (Real.le_norm_self _))
  have := eventually_top.1 hC ⟨V, hV⟩
  rw [h_univ] at this
  exact (half_lt_self measureReal_univ_pos).not_ge this

/-- **The path has no control process for the dual integrands**: for a finite nonzero measure `P`,
the path has no control process for the integrands with values in the dual of `ℓ²`, paired by
evaluation, although it has one for the real integrands. -/
theorem not_isControlProcess_id_harmonicPath [IsFiniteMeasure P] [NeZero P] (A : ℝ≥0 → Ω → ℝ) :
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)).IsControlProcess
      (fun t _ ↦ harmonicPath t) A 𝓕 P := fun hA ↦
  not_isBoundedInProbabilityAlong_integralEval_harmonicPath
    (hA.isBoundedInProbabilityAlong_integral (fun _ ↦ aestronglyMeasurable_const) 1 1)

/-- **The elementary integral of the dual integrands against the path has no extension**: for a
nonzero measure `P`, which need not be finite, no extension on any domain satisfies the dominated
convergence theorem. -/
theorem not_isElementaryIntegralExtension_id_harmonicPath [NeZero P]
    (I : (ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)) → ℝ≥0 → Ω → ℝ)
    (S : Set (ℝ≥0 → Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ))) :
    ¬ IsElementaryIntegralExtension (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ))
      (fun t _ ↦ harmonicPath t) 𝓕 P I S := by
  intro hI
  obtain ⟨ε, hε, hεP⟩ := exists_between (Measure.measure_univ_pos.2 (NeZero.ne P))
  obtain ⟨C, hC⟩ := hI.exists_forall_measure_le_iSup_eNorm_integral_le 1 1 hε
  obtain ⟨V, hV, hV_le⟩ := exists_simpleProcess_le_integralEval_harmonicPath 𝓕 C
  refine hεP.not_ge ((measure_mono fun ω _ ↦ ?_).trans (hC V hV))
  refine le_iSup₂_of_le (f := fun s (_ : s ≤ 1) ↦ ‖(V ●L fun t _ ↦ harmonicPath t) s ω‖ₑ)
    1 le_rfl ?_
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact (hV_le ω).trans (Real.le_norm_self _)

end TauCeti
