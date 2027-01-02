/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.Semimartingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.SimpleProcess.WeakOne
import TauCeti.Probability.Process.StopIndicator
import TauCeti.Probability.StochasticIntegral.ControlProcess.BoundedInProbability
import TauCeti.Probability.StochasticIntegral.ControlProcess.FiniteVariation

/-!
# Elementary integrals against semimartingales are bounded in probability

Let `X` be a semimartingale with values in a Hilbert space and `B` a continuous bilinear map into an
inner product space. For a finite measure, this file proves that, at every time `t`, the elementary
integrals `(V ●[B] X) t` of the simple processes `V` with `‖V‖ ≤ c` are bounded in probability,
uniformly in `V`: `X` is a good integrator in the sense of the Bichteler–Dellacherie theorem.

For a local martingale this follows from the weak `L¹` bound for elementary integrals against
martingales (`TauCeti.SimpleProcess.eLorentzNorm_integral_apply_le`), applied before a time of a
localizing sequence which is later than `t` with high probability. A process of finite variation has
a control process. No usual conditions on the filtration are needed.

## Main statements

* `ProbabilityTheory.IsLocalMartingale.isBoundedInProbabilityAlong_integral`: the bound for local
  martingales.
* `TauCeti.IsSemimartingaleDecomposition.isBoundedInProbabilityAlong_integral`: the bound for a
  process with a semimartingale decomposition.
* `TauCeti.IsSemimartingale.isBoundedInProbabilityAlong_integral`: semimartingales are good
  integrators.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X M A : ι → Ω → F}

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
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hmart⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hM)
  -- choose a localizing time which is at most `t` with probability at most `ε / 2`
  obtain ⟨n, hn⟩ := ((hτ.tendsto_measure_le t).eventually_le_const
    (ENNReal.ofReal_pos.2 (half_pos hε))).exists
  set N : ι → Ω → F := stopIndicator (τ n) M
  -- the weak `L¹` bound `D` for the stopped martingale, and a threshold `R` with `D / R ≤ ε / 2`
  set D : ℝ≥0∞ := 26 * ‖B‖ₑ * c.toNNReal * eLpNorm (N t - N ⊥) 1 P
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (by finiteness)
    (memLp_one_iff_integrable.2 (((hmart n).1.integrable t).sub
      ((hmart n).1.integrable ⊥))).eLpNorm_ne_top
  set R : ℝ := 1 + D.toReal / (ε / 2)
  have hR : 0 < R := by positivity
  have hDR : ENNReal.ofReal (R ^ (-1 : ℝ)) * D ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one]
    refine ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hR).2 ?_)
    calc D.toReal = D.toReal / (ε / 2) * (ε / 2) := by field_simp
      _ ≤ R * (ε / 2) := by gcongr; exact le_add_of_nonneg_left zero_le_one
  refine ⟨R, hR, eventually_top.2 fun V ↦ ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  have hbound : P {ω | ENNReal.ofReal R < ‖(V.val ●[B] N) t ω‖ₑ} ≤ ENNReal.ofReal (ε / 2) := by
    have h := V.val.eLorentzNorm_integral_apply_le (B := B) (hmart n).1 (c := c.toNNReal)
      (ae_of_all _ fun ω s ↦ (V.property s ω).trans (Real.le_coe_toNNReal c)) t
    rw [← ENNReal.ofReal_one] at h
    refine (measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top one_pos hR).trans
      (le_trans ?_ hDR)
    rw [ENNReal.rpow_one]
    gcongr
    simpa only [ENNReal.ofReal_one] using h
  -- strictly before `τ n`, the integrals against `M` and against the stopped process agree
  have hsub : {ω | R < ‖(V.val ●[B] M) t ω‖} ⊆
      {ω | τ n ω ≤ t} ∪ {ω | ENNReal.ofReal R < ‖(V.val ●[B] N) t ω‖ₑ} := by
    intro ω hω
    refine or_iff_not_imp_left.2 fun ht ↦ ?_
    rw [Set.mem_ofPred_eq, not_le] at ht
    have heq : (V.val ●[B] N) t ω = (V.val ●[B] M) t ω :=
      V.val.integral_apply_congr fun s hs ↦
        stopIndicator_apply_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt ht)
    rw [Set.mem_ofPred_eq, heq, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hR.trans hω)).2 hω
  calc P {ω | R < ‖(V.val ●[B] M) t ω‖}
      ≤ P {ω | τ n ω ≤ t} + P {ω | ENNReal.ofReal R < ‖(V.val ●[B] N) t ω‖ₑ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn hbound
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end ProbabilityTheory.IsLocalMartingale

namespace TauCeti

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ}

/-- If `X = X ⊥ + M + A` is a semimartingale decomposition with values in a Hilbert space and `P` is
finite, then at every time `t` the elementary integrals `(V ●[B] X) t` of the simple processes `V`
bounded by `c` are bounded in probability, uniformly in `V`. -/
theorem IsSemimartingaleDecomposition.isBoundedInProbabilityAlong_integral [IsFiniteMeasure P]
    (h : IsSemimartingaleDecomposition X M A 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] X) t) ⊤ := by
  have hA := (h.hasFiniteVariation.isControlProcess h.stronglyAdapted B P
    ).isBoundedInProbabilityAlong_integral
      (fun s ↦ ((h.stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable) c t
  have hXMA (V : SimpleProcess E 𝓕) : (V ●[B] X) = (V ●[B] M) + (V ●[B] A) := by
    rw [← V.integral_add_right, ← V.integral_sub_const_right X (X ⊥)]
    congr 1
    funext s ω
    rw [h.eq_add s ω, Pi.add_apply, Pi.add_apply]
    abel
  simp only [hXMA]
  exact (h.isLocalMartingale.isBoundedInProbabilityAlong_integral B c t).add hA

/-- **Semimartingales are good integrators.** Let `X` be a semimartingale with values in a Hilbert
space and let `P` be finite. For every continuous bilinear map `B` into an inner product space and
every time `t`, the elementary integrals `(V ●[B] X) t` of the simple processes `V` bounded by `c`
are bounded in probability, uniformly in `V`. -/
theorem IsSemimartingale.isBoundedInProbabilityAlong_integral [IsFiniteMeasure P]
    (hX : IsSemimartingale X 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G) (c : ℝ) (t : ι) :
    IsBoundedInProbabilityAlong (fun _ : {V : SimpleProcess E 𝓕 // ∀ s ω, ‖V s ω‖ ≤ c} ↦ P)
      (fun V ↦ (V.val ●[B] X) t) ⊤ :=
  let ⟨_, _, h⟩ := hX.exists_isSemimartingaleDecomposition
  h.isBoundedInProbabilityAlong_integral B c t

end TauCeti
