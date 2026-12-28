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

/-!
# Examples: counting processes with unit jumps

A process `Y : ℝ≥0 → Ω → ℕ` with independent and stationary increments, whose paths are
nondecreasing and right-continuous with jumps of size at most one, has Poisson increments
(`ProbabilityTheory.HasIndepIncrements.exists_hasLaw_sub_poissonMeasure_of_jump_le_one`).

* The zero process satisfies the hypotheses, and its rate is `0`.
* The bound on the jumps cannot be dropped. For a Poisson process `K` of rate `1`, the process `2 K`
  satisfies all the other hypotheses. Its jumps have size `2`, and its increments are Poisson for no
  rate.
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

variable {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0} {K Y : ℝ≥0 → Ω → ℕ}

/-- If `Y` agrees with the doubled Poisson process `2 K` almost surely at each fixed time, then `Y`
has stationary increments. -/
theorem identDistrib_add_sub_of_ae_eq_two_mul
    (hK : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (K t ω : ℝ)) P)
    (hY : ∀ t, (fun ω ↦ 2 * K t ω) =ᵐ[P] Y t) (s t : ℝ≥0) :
    IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P := by
  have h : IdentDistrib (fun ω ↦ 2 * K (s + t) ω - 2 * K s ω) (fun ω ↦ 2 * K t ω) P P := by
    simpa only [comp_def, ← Nat.mul_sub] using
      (identDistrib_sub_of_hasLaw_poissonMeasure (fun s t _ ↦ hK.hasLaw_sub_nat s t)
        hK.hasLaw_eval_nat s t).comp (measurable_of_countable fun n : ℕ ↦ 2 * n)
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst ((hY (s + t)).sub (hY s))).symm.trans
    (h.trans (.of_ae_eq h.aemeasurable_snd (hY t)))

/-- If `Y` agrees with the doubled Poisson process `2 K` of rate `r ≠ 0` almost surely at each fixed
time, then the increments of `Y` are Poisson for no rate. -/
theorem not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul
    (hK : IsFilteredPoissonProcess ℱ r (fun t ω ↦ (K t ω : ℝ)) P) (hr : r ≠ 0)
    (hY : ∀ t, (fun ω ↦ 2 * K t ω) =ᵐ[P] Y t) :
    ¬ ∃ r' : ℝ≥0, ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r' * (t - s))) P := by
  rintro ⟨r', h⟩
  refine PoissonMicroscopic.not_forall_hasLaw_two_mul_poissonMeasure hK.hasLaw_eval_nat hr r'
    fun t ↦ (tsub_zero t ▸ h 0 t zero_le).congr ?_
  filter_upwards [hK.eval_zero_ae_eq_zero, hY 0, hY t] with ω h0 hY0 hYt
  have h0' : K 0 ω = 0 := mod_cast h0
  simp [← hY0, ← hYt, h0']

/-- The jumps of twice a simple counting path have size `2`. -/
example {f : ℝ≥0 → ℕ} (hf : IsSimpleCountingPath f) {t : ℝ≥0} (ht : ¬ ContinuousAt f t) :
    leftLim (fun s ↦ 2 * f s) t + 2 = 2 * f t := by
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ hf.continuousAt_zero)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht0⟩
  have hlim : leftLim (fun s ↦ 2 * f s) t = 2 * leftLim f t :=
    leftLim_eq_of_tendsto ((hf.monotone.tendsto_leftLim t).const_mul 2)
  rw [hlim, ← hf.leftLim_add_one_eq_of_not_continuousAt ht]
  ring

/-- **The bound on the jumps cannot be dropped.** The doubled Poisson process has independent and
stationary increments, and all its paths are nondecreasing and right-continuous, with jumps of size
at most `2`. But its increments are Poisson for no rate. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℕ),
    HasIndepIncrements Y P ∧
      (∀ s t, IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P) ∧
      (∀ ω, Monotone (Y · ω)) ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      (∀ ω, ∀ t > 0, ∃ s < t, Y t ω ≤ Y s ω + 2) ∧
      ¬ ∃ r : ℝ≥0, ∀ s t, s ≤ t →
        HasLaw (fun ω ↦ Y t ω - Y s ω) (poissonMeasure (r * (t - s))) P := by
  obtain ⟨Ω, _, P, K, _, hK, hpath⟩ := exists_isFilteredPoissonProcess 1
  refine ⟨Ω, _, P, fun t ω ↦ 2 * K t ω, hK.hasIndepIncrements.of_natCast.const_mul 2,
    identDistrib_add_sub_of_ae_eq_two_mul hK fun _ ↦ .rfl,
    fun ω ↦ (hpath ω).monotone.const_mul' 2, fun ω ↦
      (hpath ω).isRightContinuous.continuous_comp (g := fun n ↦ 2 * n)
        continuous_of_discreteTopology,
    fun ω t ht ↦ ?_, not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul hK one_ne_zero
      fun _ ↦ .rfl⟩
  obtain ⟨s, hst, hs⟩ := (hpath ω).le_add_one ht
  exact ⟨s, hst, by lia⟩

/-- **Right-continuity cannot be dropped.** The left-continuous version of the doubled Poisson
process has independent and stationary increments, and all its paths are nondecreasing, without
jumps from the left. But its increments are Poisson for no rate. -/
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
    identDistrib_add_sub_of_ae_eq_two_mul hK hae, fun ω ↦ (hpath ω).monotone.leftLim.const_mul' 2,
    fun ω t ht ↦ ?_, not_exists_hasLaw_sub_poissonMeasure_of_ae_eq_two_mul hK one_ne_zero hae⟩
  -- Before `t`, the path is constant on some interval `[u, t)`.
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hev : ∀ᶠ u in 𝓝[<] t, K u ω = leftLim (K · ω) t := by
    simpa [nhds_discrete, tendsto_pure] using (hpath ω).monotone.tendsto_leftLim t
  obtain ⟨u, hu, hut⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨s, hus, hst⟩ := exists_between (α := ℝ≥0) hut
  exact ⟨s, hst, Nat.mul_le_mul_left 2 (hu ▸ (hpath ω).monotone.le_leftLim hus)⟩

end Doubled

end TauCeti.Examples.UnitJump
