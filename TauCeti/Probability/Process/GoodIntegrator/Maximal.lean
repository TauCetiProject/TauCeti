/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.GoodIntegrator.Basic
import TauCeti.Probability.Process.SimpleProcess.Restrict
import TauCeti.Probability.Process.Stopping
import TauCeti.Topology.Order.LeftRight

/-!
# Maximal inequality for the elementary integral, and stopped good integrators

Suppose that the elementary integrals at time `T` of the simple processes bounded by `1` against an
adapted process `X` have norm at least `C` with probability at most `ε`. Then the same bound holds
along any countable set of times up to `T`: for each such simple process `V`, the probability that
`‖(V ●[B] X) u‖` is at least `C` for some `u ≤ T` in that set is at most `ε`. If the paths of `X`
are almost surely right-continuous, the probability that the supremum of `‖(V ●[B] X) u‖` over all
`u ≤ T` is strictly greater than `C` is at most `ε`. Indeed, stopping `V` at the first time among
finitely many at which the norm is at least `C` gives a simple process, still bounded by `1`, whose
elementary integral at time `T` is the value of `V ●[B] X` at that time. No martingale property is
involved, and nothing is lost in the constant.

Consequently the elementary integrals of the simple processes bounded by `1` against an adapted,
almost surely right-continuous good integrator are bounded in probability uniformly on `[⊥, t]`, and
such a process stopped at any random time, not necessarily a stopping time, is again a good
integrator.

## Main statements

* `TauCeti.measure_exists_le_norm_integral_le`: the maximal inequality along a countable set of
  times.
* `TauCeti.measure_lt_iSup_enorm_integral_le`: the maximal inequality over `[⊥, T]`, for almost
  surely right-continuous paths.
* `TauCeti.IsGoodIntegrator.exists_measure_lt_iSup_enorm_integral_le`: the elementary integrals
  of the simple processes bounded by `1` against an adapted, almost surely right-continuous good
  integrator are bounded in probability, uniformly on `[⊥, t]`.
* `TauCeti.IsGoodIntegrator.stoppedProcess`: an adapted, almost surely right-continuous good
  integrator stopped at any random time is a good integrator.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

The maximal inequality along a finite set of times is
`ProbabilityTheory.measure_exists_le_norm_integral_le` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean` by Rémy Degenne. The statement and the
idea of stopping at the first crossing follow that file. The proof here stops the simple process by
restriction instead of rewriting it along a grid containing its endpoints, so that the set of times
is arbitrary.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {T : ι} {C : ℝ} {ε : ℝ≥0∞}

/-- The maximal inequality along a finite set of times. -/
private theorem measure_exists_mem_finset_le_norm_integral_le (hX : StronglyAdapted 𝓕 X)
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ 1) (D : Finset ι) (hD : ∀ u ∈ D, u ≤ T) :
    P {ω | ∃ u ∈ D, C ≤ ‖(V ●[B] X) u ω‖} ≤ ε := by
  classical
  -- `ρ` is the first time in `D` at which the integral has norm at least `C`
  set ρ : Ω → WithTop ι := fun ω ↦ {u ∈ D | ω ∈ {ω | C ≤ ‖(V ●[B] X) u ω‖}}.min
  have hρ : IsStoppingTime 𝓕 ρ := D.isStoppingTime_min_filter fun u _ ↦
    (stronglyMeasurable_const.measurableSet_le (V.stronglyAdapted_integral hX u).norm)
  have hfin : (Set.range ρ).Finite := by
    refine ((D.finite_toSet.image ((↑) : ι → WithTop ι)).insert ⊤).subset ?_
    rintro _ ⟨ω, rfl⟩
    rcases eq_or_ne (ρ ω) ⊤ with hω | hω
    · exact .inl hω
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hω
      exact .inr ⟨u, (Finset.mem_filter.1 (Finset.mem_of_min hu.symm)).1, hu⟩
  refine (measure_mono ?_).trans (h (V.stop hρ hfin) fun s ω ↦
    (V.norm_stop_apply_le hρ hfin s ω).trans (hV s ω))
  rintro ω ⟨u, huD, hu⟩
  have hρu : ρ ω ≤ u := Finset.min_le (Finset.mem_filter.2 ⟨huD, hu⟩)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hρu)
  obtain ⟨hvD, hCv⟩ := Finset.mem_filter.1 (Finset.mem_of_min hv.symm)
  rw [Set.mem_ofPred_eq, V.integral_stop,
    stoppedProcess_eq_of_ge (hv ▸ WithTop.coe_le_coe.2 (hD v hvD)), ← hv]
  exact hCv

/-- **Maximal inequality for the elementary integral.** Let `X` be an adapted process such that the
elementary integrals at time `T` of the simple processes bounded by `1` have norm at least `C` with
probability at most `ε`. Then for every such simple process `V` and every countable set `S` of
times, `‖(V ●[B] X) u‖ ≥ C` for some `u ∈ S` with `u ≤ T` with probability at most `ε`. -/
theorem measure_exists_le_norm_integral_le (hX : StronglyAdapted 𝓕 X)
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ 1) {S : Set ι} (hS : S.Countable) :
    P {ω | ∃ u ∈ S, u ≤ T ∧ C ≤ ‖(V ●[B] X) u ω‖} ≤ ε := by
  classical
  have : Countable ↥(S ∩ Set.Iic T) := (hS.mono Set.inter_subset_left).to_subtype
  have heq : {ω | ∃ u ∈ S, u ≤ T ∧ C ≤ ‖(V ●[B] X) u ω‖} =
      ⋃ D : Finset ↥(S ∩ Set.Iic T), {ω | ∃ u ∈ D.map (.subtype _), C ≤ ‖(V ●[B] X) u ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨u, huS, huT, hu⟩
      exact ⟨{⟨u, huS, huT⟩}, u, by simp, hu⟩
    · rintro ⟨D, u, hu, hCu⟩
      obtain ⟨⟨v, hvS, hvT⟩, _, rfl⟩ := Finset.mem_map.1 hu
      exact ⟨v, hvS, hvT, hCu⟩
  have hmono : Monotone fun D : Finset ↥(S ∩ Set.Iic T) ↦
      {ω | ∃ u ∈ D.map (.subtype _), C ≤ ‖(V ●[B] X) u ω‖} :=
    fun D D' hDD' ω ⟨u, hu, hCu⟩ ↦ ⟨u, Finset.map_subset_map.2 hDD' hu, hCu⟩
  rw [heq, hmono.measure_iUnion]
  refine iSup_le fun D ↦ measure_exists_mem_finset_le_norm_integral_le hX h V hV _ fun u hu ↦ ?_
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hu
  exact v.property.2

section RightContinuous

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Maximal inequality for the elementary integral**, over a whole interval of times. Let `X` be
an adapted process with almost surely right-continuous paths, such that the elementary integrals at
time `T` of the simple processes bounded by `1` have norm at least `C` with probability at most `ε`.
Then for every such simple process `V`, the supremum of `‖V ●[B] X‖` over `[⊥, T]` exceeds `C` with
probability at most `ε`. -/
theorem measure_lt_iSup_enorm_integral_le (hX : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ 1) :
    P {ω | ENNReal.ofReal C < ⨆ u ≤ T, ‖(V ●[B] X) u ω‖ₑ} ≤ ε := by
  obtain ⟨S, hS, hST, hsup⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  refine (measure_mono_ae ?_).trans (measure_exists_le_norm_integral_le hX h V hV hS)
  filter_upwards [hXrc] with ω hω hC
  rw [← hsup fun t _ ↦ ((V.isRightContinuous_integral hω) t).eNorm] at hC
  obtain ⟨u, hu, hCu⟩ := lt_biSup_iff.1 hC
  rw [← ofReal_norm] at hCu
  exact ⟨u, hu, hST hu, (ENNReal.ofReal_lt_ofReal_iff'.1 hCu).1.le⟩

/-- The elementary integrals of the simple processes bounded by `1` against an adapted good
integrator with almost surely right-continuous paths are bounded in probability uniformly on
`[⊥, t]`. -/
theorem IsGoodIntegrator.exists_measure_lt_iSup_enorm_integral_le (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (t : ι) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ 1) →
      P {ω | ENNReal.ofReal C < ⨆ u ≤ t, ‖(V ●[B] X) u ω‖ₑ} ≤ ε :=
  let ⟨C, hC₀, hC⟩ := hX.exists_nonneg t hε
  ⟨C, hC₀, measure_lt_iSup_enorm_integral_le hXa hXrc hC⟩

/-- An adapted good integrator with almost surely right-continuous paths, stopped at any random
time, is a good integrator. The random time need not be a stopping time, nor be measurable. -/
theorem IsGoodIntegrator.stoppedProcess (hX : IsGoodIntegrator B X 𝓕 P)
    (hXa : StronglyAdapted 𝓕 X) (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsGoodIntegrator B (stoppedProcess X τ) 𝓕 P := by
  refine isGoodIntegrator_iff.2 fun t ε hε ↦ ?_
  obtain ⟨C, hC₀, hC⟩ := hX.exists_measure_lt_iSup_enorm_integral_le hXa hXrc t hε
  refine ⟨C + 1, fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans (hC V hV)⟩
  rw [Set.mem_ofPred_eq, ← V.stoppedProcess_integral, stoppedProcess_apply] at hω
  have hle : (min (t : WithTop ι) (τ ω)).untopA ≤ t := WithTop.untopA_le (min_le_left _ _)
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(V ●[B] X) u ω‖ₑ) _ hle)
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₀).2 ((lt_add_one C).trans_le hω)

end RightContinuous

end TauCeti
