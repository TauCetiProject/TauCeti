/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.GoodIntegrator.Basic
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.Process.HittingTime.Sampled
import TauCeti.Probability.Process.SimpleProcess.Stopping
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Topology.Order.LeftRight

/-!
# Maximal inequality for the elementary integral

Suppose that the elementary integrals at time `T` of the simple processes bounded by `d` against a
strongly adapted process `X` have norm at least `C` with probability at most `ε`. Then the same
bound holds along any countable set of times up to `T`: for each such simple process `V`, the
probability that `‖(V ●[B] X) u‖` is at least `C` for some `u ≤ T` in that set is at most `ε`. No
topology on the time index and no path regularity are needed for this. If the time index is second
countable, with its order topology, and the paths of `X` are almost surely right-continuous, the
probability that the supremum of `‖(V ●[B] X) u‖` over all `u ≤ T` is strictly greater than `C` is
at most `ε`. Indeed, stopping `V` at the first time among finitely many at which the norm is at
least `C` gives a simple process, still bounded by `d`, whose elementary integral at time `T` is the
value of `V ●[B] X` at that time. No martingale property is involved, and nothing is lost in the
constant.

Consequently, for a second countable time index with its order topology, the elementary integrals of
the simple processes bounded by `d` against a strongly adapted, almost surely right-continuous good
integrator are bounded in probability uniformly on `[⊥, t]`.

## Main statements

* `MeasureTheory.StronglyAdapted.measure_exists_le_norm_integral_le`: the maximal inequality along a
  countable set of times.
* `MeasureTheory.StronglyAdapted.measure_lt_iSup_eNorm_integral_le`: the maximal inequality over
  `[⊥, T]`, for a second countable time index with its order topology and almost surely
  right-continuous paths.
* `ContinuousLinearMap.IsGoodIntegrator.exists_measure_lt_iSup_eNorm_integral_le`: under the same
  assumptions, the elementary integrals of the simple processes bounded by a constant against a
  strongly adapted good integrator are bounded in probability, uniformly on `[⊥, t]`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).

## Provenance

The maximal inequality along a finite set of times is
`ProbabilityTheory.measure_exists_le_norm_integral_le` of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/GoodIntegrator.lean` by Rémy Degenne. The statement and the
idea of stopping at the first crossing follow that file. There the set of times is a finite grid
which contains the endpoints of the simple process, and the simple processes are bounded by `1`;
here it is any countable set, and the bound is any constant.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {T : ι} {C d : ℝ} {ε : ℝ≥0∞}

namespace MeasureTheory.StronglyAdapted

/-- The maximal inequality along a finite set of times. -/
private theorem measure_exists_mem_finset_le_norm_integral_le (hX : StronglyAdapted 𝓕 X)
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ d) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ d) (D : Finset ι) (hD : ∀ u ∈ D, u ≤ T) :
    P {ω | ∃ u ∈ D, C ≤ ‖(V ●[B] X) u ω‖} ≤ ε := by
  -- `ρ` is the first time in `D` at which the integral has norm at least `C`
  set ρ : Ω → WithTop ι := sampledHit (fun u ω ↦ ‖(V ●[B] X) u ω‖) (Set.Ici C) D
  have hρ : IsStoppingTime 𝓕 ρ := Adapted.isStoppingTime_sampledHit
    (fun u ↦ (V.stronglyAdapted_integral hX u).norm.measurable) measurableSet_Ici D
  obtain ⟨W, hW, hWX⟩ :=
    hρ.exists_simpleProcess_integral_eq_stoppedProcess (finite_range_sampledHit _ _ _) B X V
  refine (measure_mono ?_).trans (h W fun s ω ↦ ?_)
  · rintro ω ⟨u, huD, hu⟩
    have hρ_top : ρ ω ≠ ⊤ := fun htop ↦ sampledHit_eq_top_iff.1 htop u huD hu
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hρ_top
    obtain ⟨hvD, hCv, -⟩ := sampledHit_eq_coe_iff.1 hv.symm
    have hWv : (W ●[B] X) T ω = (V ●[B] X) v ω := by
      rw [hWX]
      exact (stoppedProcess_eq_of_ge (hv ▸ WithTop.coe_le_coe.2 (hD v hvD))).trans
        (stoppedValue_of_eq hv.symm)
    rw [Set.mem_ofPred_eq, hWv]
    exact hCv
  · have hWs : W s ω = {p : ι × Ω | (p.1 : WithTop ι) ≤ ρ p.2}.indicator (Function.uncurry V)
        (s, ω) := congrFun hW (s, ω)
    rw [hWs]
    exact (norm_indicator_le_norm_self _ _).trans (hV s ω)

/-- **Maximal inequality for the elementary integral.** Let `X` be a strongly adapted process such
that the elementary integrals at time `T` of the simple processes bounded by `d` have norm at least
`C` with probability at most `ε`. Then for every such simple process `V` and every countable set `S`
of times, `‖(V ●[B] X) u‖ ≥ C` for some `u ∈ S` with `u ≤ T` with probability at most `ε`. -/
theorem measure_exists_le_norm_integral_le (hX : StronglyAdapted 𝓕 X)
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ d) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ d) {S : Set ι} (hS : S.Countable) :
    P {ω | ∃ u ∈ S, u ≤ T ∧ C ≤ ‖(V ●[B] X) u ω‖} ≤ ε := by
  have hset : {ω | ∃ u ∈ S, u ≤ T ∧ C ≤ ‖(V ●[B] X) u ω‖} =
      {ω | ∃ u ∈ S ∩ Set.Iic T, C ≤ ‖(V ●[B] X) u ω‖} := by
    simp only [Set.mem_inter_iff, Set.mem_Iic, and_assoc]
  rw [hset, ← one_mul (P _)]
  exact mul_measure_exists_mem_le_of_forall_finset (hS.mono Set.inter_subset_left) fun D hD ↦
    (one_mul _).trans_le <|
      hX.measure_exists_mem_finset_le_norm_integral_le h V hV D fun _ hu ↦ (hD hu).2

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

/-- **Maximal inequality for the elementary integral**, over a whole interval of times. Let the time
index be second countable, with its order topology, and let `X` be a strongly adapted process with
almost surely right-continuous paths, such that the elementary integrals at time `T` of the simple
processes bounded by `d` have norm at least `C` with probability at most `ε`. Then for every such
simple process `V`, the supremum of `‖V ●[B] X‖` over `[⊥, T]` exceeds `C` with probability at most
`ε`. -/
theorem measure_lt_iSup_eNorm_integral_le (hX : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (h : ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ d) → P {ω | C ≤ ‖(V ●[B] X) T ω‖} ≤ ε)
    (V : SimpleProcess E 𝓕) (hV : ∀ s ω, ‖V s ω‖ ≤ d) :
    P {ω | ENNReal.ofReal C < ⨆ u ≤ T, ‖(V ●[B] X) u ω‖ₑ} ≤ ε := by
  obtain ⟨S, hS, hST, hsup⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_biSup_eq (α := ℝ≥0∞) T
  refine (measure_mono_ae ?_).trans (hX.measure_exists_le_norm_integral_le h V hV hS)
  filter_upwards [hXrc] with ω hω hC
  rw [← hsup fun t _ ↦ ((V.isRightContinuous_integral hω) t).eNorm] at hC
  obtain ⟨u, hu, hCu⟩ := lt_biSup_iff.1 hC
  rw [← ofReal_norm] at hCu
  exact ⟨u, hu, hST hu, (ENNReal.ofReal_lt_ofReal_iff'.1 hCu).1.le⟩

end MeasureTheory.StronglyAdapted

/-- For a second countable time index with its order topology, the elementary integrals of the
simple processes bounded by a constant `d` against a strongly adapted good integrator with almost
surely right-continuous paths are bounded in probability uniformly on `[⊥, t]`. -/
theorem ContinuousLinearMap.IsGoodIntegrator.exists_measure_lt_iSup_eNorm_integral_le
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hX : B.IsGoodIntegrator X 𝓕 P) (hXa : StronglyAdapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (d : ℝ) (t : ι) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SimpleProcess E 𝓕, (∀ s ω, ‖V s ω‖ ≤ d) →
      P {ω | ENNReal.ofReal C < ⨆ u ≤ t, ‖(V ●[B] X) u ω‖ₑ} ≤ ε :=
  let ⟨C, hC₀, hC⟩ := hX.exists_nonneg_of_norm_le d t hε
  ⟨C, hC₀, hXa.measure_lt_iSup_eNorm_integral_le hXrc hC⟩
