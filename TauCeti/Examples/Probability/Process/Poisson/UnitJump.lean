/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.Poisson.UnitJump
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.Examples.Probability.Process.Poisson.Microscopic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.LevyProcesses.Poisson.Regularization
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Topology.Order.LeftRightLim

/-!
# Examples: counting processes with unit jumps

A process `Y : ℝ≥0 → Ω → ℕ` with independent and stationary increments, whose paths are
nondecreasing and right-continuous with jumps of size at most one, has Poisson increments
(`ProbabilityTheory.HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one`).

* The zero process satisfies the hypotheses, and its rate is `0`.
* The bound on the jumps cannot be dropped. For a Poisson process `K` of rate `1` with simple
  counting paths, the process `2 K` satisfies all the other hypotheses. Its jumps have size `2`, and
  its increments are Poisson for no rate.
* Right-continuity cannot be dropped either. The left-continuous version `t ↦ 2 K(t-)` of the same
  process has no jumps from the left, so it satisfies all the other hypotheses, including the bound
  on the jumps. It agrees with `2 K` almost surely at each fixed time, so its increments have the
  same laws, which are Poisson for no rate.

## References

* René L. Schilling, *An Introduction to Lévy and Feller Processes*, in *From Lévy-Type
  Processes to Parabolic SPDEs*, Birkhäuser, 2016, Theorem 8.1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.UnitJump

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### The zero process -/

/-- The zero process satisfies the hypotheses of the characterization. -/
example [IsProbabilityMeasure P] :
    ∃ r : ℝ≥0, ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ (0 : ℝ≥0 → Ω → ℕ) t ω - (0 : ℝ≥0 → Ω → ℕ) s ω)
        (poissonMeasure (r * (t - s))) P :=
  HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one
    (fun _ _ _ ↦ iIndepFun_of_ae_eq_const_outside_subsingleton subsingleton_empty
      fun _ _ ↦ ⟨0, .rfl⟩) (fun _ _ ↦ .refl aemeasurable_const)
    (ae_of_all _ fun _ ↦ monotone_const) (ae_of_all _ fun _ ↦ .const)
    (ae_of_all _ fun _ _ ht ↦ ⟨0, ht, zero_le⟩)

/-- The increments of the zero process are Poisson of rate `r` exactly when `r = 0`. -/
example [IsProbabilityMeasure P] (r : ℝ≥0) :
    (∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω ↦ (0 : ℝ≥0 → Ω → ℕ) t ω - (0 : ℝ≥0 → Ω → ℕ) s ω)
      (poissonMeasure (r * (t - s))) P) ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := (h 0 1 zero_le).measureReal_eq (p := fun n ↦ n = 0) .of_discrete
    simpa [ofPred_eq_eq_singleton, poissonMeasure_real_singleton_zero, eq_comm (a := (1 : ℝ))]
      using h1
  · rintro rfl s t -
    simpa using hasLaw_dirac_of_ae_eq (P := P) (ae_of_all _ fun _ ↦ rfl)

/-! ### The doubled Poisson process -/

section Doubled

variable {r : ℝ≥0} {K Y : ℝ≥0 → Ω → ℕ}

/-- If `K` has stationary increments and `Y` agrees with the doubled process `2 K` almost surely at
each fixed time, then `Y` has stationary increments. -/
theorem identDistrib_add_sub_of_ae_eq_two_mul
    (hK : ∀ s t, IdentDistrib (fun ω ↦ K (s + t) ω - K s ω) (K t) P P)
    (hY : ∀ t, (fun ω ↦ 2 * K t ω) =ᵐ[P] Y t) (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P := by
  have h : IdentDistrib (fun ω ↦ 2 * K (s + t) ω - 2 * K s ω) (fun ω ↦ 2 * K t ω) P P := by
    simpa only [comp_def, ← Nat.mul_sub] using
      (hK s t).comp (measurable_of_countable fun n : ℕ ↦ 2 * n)
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst ((hY (s + t)).sub (hY s))).symm.trans
    (h.trans (.of_ae_eq h.aemeasurable_snd (hY t)))

/-- If `K` has Poisson marginals of rate `r ≠ 0` and `Y` agrees with the doubled process `2 K`
almost surely at each fixed time, then the increments of `Y` are Poisson for no rate. -/
theorem not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul
    (hK : ∀ t, HasLaw (K t) (poissonMeasure (r * t)) P) (hr : r ≠ 0)
    (hY : ∀ t, (fun ω ↦ 2 * K t ω) =ᵐ[P] Y t) :
    ¬ ∃ r' : ℝ≥0, ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r' * (t - s))) P := by
  rintro ⟨r', h⟩
  have hK0 : ∀ᵐ ω ∂P, K 0 ω = 0 := by
    have h0 := hK 0
    rw [mul_zero, poissonMeasure_zero] at h0
    exact h0.ae_eq_of_dirac
  refine PoissonMicroscopic.not_forall_hasLaw_two_mul_poissonMeasure hK hr r'
    fun t ↦ (tsub_zero t ▸ h 0 t zero_le).congr ?_
  filter_upwards [hK0, hY 0, hY t] with ω h0 hY0 hYt
  simp [← hY0, ← hYt, h0]

/-- The jumps of twice a simple counting path have size `2`. -/
example {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) {t : ℝ≥0} (ht : ¬ ContinuousAt f t) :
    leftLim (fun s ↦ 2 * f s) t + 2 = 2 * f t := by
  have hlim : leftLim (fun s ↦ 2 * f s) t = 2 * leftLim f t :=
    ContinuousAt.leftLim_comp (g := fun n : ℕ ↦ 2 * n) continuous_of_discreteTopology.continuousAt
      (hf.isCadlag.tendsto_nhdsLT t)
  rw [hlim, ← hf.leftLim_add_one_eq_of_not_continuousAt ht]
  ring

/-- **The bound on the jumps cannot be dropped.** For a Poisson process with simple counting paths,
the doubled process has independent and stationary increments, and all its paths are nondecreasing
and right-continuous, with jumps of size at most `2`. But its increments are Poisson for no rate. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ),
    HasIndepIncrements Y P ∧
      (∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) ∧
      (∀ ω, Monotone (Y · ω)) ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      (∀ ω, ∀ t > 0, ∃ s < t, Y t ω ≤ Y s ω + 2) ∧
      ¬ ∃ r : ℝ≥0, ∀ s t, s ≤ t →
        HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  obtain ⟨Ω, _, P, K, _, hK, hpath⟩ := exists_isFilteredPoissonProcess 1
  refine ⟨Ω, _, P, fun t ω ↦ 2 * K t ω, hK.hasIndepIncrements.of_natCast.const_mul 2,
    identDistrib_add_sub_of_ae_eq_two_mul (identDistrib_sub_of_hasLaw_poissonMeasure
      (fun s t _ ↦ hK.hasLaw_sub_nat s t) hK.hasLaw_eval_nat) fun _ ↦ .rfl,
    fun ω ↦ (hpath ω).monotone.const_mul' 2, fun ω ↦
      (hpath ω).isRightContinuous.continuous_comp (g := fun n ↦ 2 * n)
        continuous_of_discreteTopology,
    fun ω t ht ↦ ?_, not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul hK.hasLaw_eval_nat
      one_ne_zero fun _ ↦ .rfl⟩
  obtain ⟨s, hst, hs⟩ := (hpath ω).le_add_one ht
  exact ⟨s, hst, by lia⟩

/-- **Right-continuity cannot be dropped.** For a Poisson process with simple counting paths, the
left-continuous version of the doubled process has independent and stationary increments, and all
its paths are nondecreasing, without jumps from the left. But its increments are Poisson for no
rate. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ),
    HasIndepIncrements Y P ∧
      (∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) ∧
      (∀ ω, Monotone (Y · ω)) ∧ (∀ ω, ∀ t > 0, ∃ s < t, Y t ω ≤ Y s ω) ∧
      ¬ ∃ r : ℝ≥0, ∀ s t, s ≤ t →
        HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  obtain ⟨Ω, _, P, K, _, hK, hpath⟩ := exists_isFilteredPoissonProcess 1
  have hLevy : IsLevyProcess (fun t ω ↦ (K t ω : ℝ)) P :=
    ⟨hK.isLevyProcessInLaw, ae_of_all _ fun ω ↦ (hpath ω).isCadlag_natCast⟩
  -- At a fixed time, almost every path is continuous, so its left limit is its value.
  have hae (t : ℝ≥0) : (fun ω ↦ 2 * K t ω) =ᵐ[P] fun ω ↦ 2 * leftLim (K · ω) t := by
    filter_upwards [hLevy.ae_continuousAt t] with ω hω
    have hc : ContinuousAt (K · ω) t :=
      Nat.isClosedEmbedding_coe_real.isInducing.continuousAt_iff.2 hω
    rw [hc.continuousWithinAt.leftLim_eq]
  refine ⟨Ω, _, P, _, (hK.hasIndepIncrements.of_natCast.const_mul 2).congr hae,
    identDistrib_add_sub_of_ae_eq_two_mul (identDistrib_sub_of_hasLaw_poissonMeasure
      (fun s t _ ↦ hK.hasLaw_sub_nat s t) hK.hasLaw_eval_nat) hae,
    fun ω ↦ (hpath ω).monotone.leftLim.const_mul' 2, fun ω t ht ↦ ?_,
    not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul hK.hasLaw_eval_nat one_ne_zero hae⟩
  -- The left-limit path is left-continuous with discrete values, so it is constant just before `t`.
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hev : ∀ᶠ s in 𝓝[<] t, leftLim (K · ω) s = leftLim (K · ω) t := by
    simpa [ContinuousWithinAt, nhds_discrete, tendsto_pure] using
      (continuousWithinAt_leftLim_Iic ((hpath ω).monotone.tendsto_leftLim t)).mono
        Iio_subset_Iic_self
  obtain ⟨s, hs, hst⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨s, hst, by rw [hs]⟩

end Doubled

end TauCeti.Examples.UnitJump
