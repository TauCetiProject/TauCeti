/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.Martingale.Local.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.SimpleProcess.WeakOne
import TauCeti.Probability.Process.StopIndicator

/-!
# Elementary integrals against local martingales are bounded in probability

Let `M` be a local martingale with values in a Hilbert space and `B` a continuous bilinear map into
an inner product space. For a finite measure, this file proves that, at every time `t`, the
elementary integrals `(V ●[B] M) t` of the simple processes `V` with `‖V‖ ≤ c` are bounded in
probability, uniformly in `V`.

This follows from the weak `L¹` bound for elementary integrals against martingales
(`TauCeti.SimpleProcess.eLorentzNorm_integral_apply_le`), applied before a time of a localizing
sequence which is later than `t` with high probability. No usual conditions on the filtration are
needed.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.isBoundedInProbabilityAlong_integral`: the bound for local
  martingales.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {M : ι → Ω → F}

namespace ProbabilityTheory.IsLocalMartingale

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

/-- **Elementary integrals against local martingales are bounded in probability.** Let `M` be a
local martingale with values in a Hilbert space and let `P` be finite. At every time `t`, the
elementary integrals `(V ●[B] M) t` of the simple processes `V` bounded by `c` are bounded in
probability, uniformly in `V`. -/
theorem isBoundedInProbabilityAlong_integral [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] M) t) ⊤ := by
  refine isBoundedInProbabilityAlong_of_forall_measure_le one_pos fun δ hδ ↦ ?_
  obtain ⟨τ, hτ, hmart⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hM)
  -- choose a localizing time which is at most `t` with probability at most `δ`
  obtain ⟨n, hn⟩ := ((hτ.tendsto_measure_le t).eventually_le_const
    (ENNReal.ofReal_pos.2 hδ)).exists
  set N : ι → Ω → F := stopIndicator (τ n) M
  have hNt : eLpNorm (N t - N ⊥) 1 P ≠ ∞ := (memLp_one_iff_integrable.2
    (((hmart n).1.integrable t).sub ((hmart n).1.integrable ⊥))).eLpNorm_ne_top
  -- the constant of the weak `L¹` bound for the integrals against the stopped martingale
  refine ⟨26 * ‖B‖ₑ * c.toNNReal * eLpNorm (N t - N ⊥) 1 P,
    ENNReal.mul_ne_top (by finiteness) hNt, fun R hR ↦ eventually_top.2 fun V ↦ ?_⟩
  have htail : P {ω | R < ‖(V.val ●[B] N) t ω‖} ≤
      26 * ‖B‖ₑ * c.toNNReal * eLpNorm (N t - N ⊥) 1 P / ENNReal.ofReal R := by
    have hweak := V.val.eLorentzNorm_integral_apply_le (B := B) (P := P) (c := c.toNNReal)
      (hmart n).1 t
      fun s _ ↦ ae_of_all _ fun ω ↦ (V.property s ω).trans (Real.le_coe_toNNReal c)
    simp_rw [← ofReal_lt_eNorm_iff hR.le]
    refine (measure_gt_le_eLorentzNorm_top_div_rpow one_ne_zero ENNReal.one_ne_top
      (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.toReal_one, ENNReal.rpow_one]
    exact ENNReal.div_le_div_right hweak _
  -- strictly before `τ n`, the integrals against `M` and against the stopped process agree
  have hsub : {ω | R < ‖(V.val ●[B] M) t ω‖} ⊆
      {ω | τ n ω ≤ t} ∪ {ω | R < ‖(V.val ●[B] N) t ω‖} := by
    intro ω hω
    refine or_iff_not_imp_left.2 fun ht ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at ht
    rwa [Set.mem_ofPred_eq, ← V.val.stopIndicator_integral M (τ n), stopIndicator_apply_of_lt ht]
  rw [ENNReal.rpow_one]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hn htail))

end ProbabilityTheory.IsLocalMartingale
