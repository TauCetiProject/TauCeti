/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Reliability.AgeingClasses
public import TauCeti.Probability.Reliability.Lifetime
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Reliability.Closure

/-!
# Exponential components: IFR is not closed under the formation of systems

An exponential law has constant failure rate, so it has increasing failure rate (IFR). The
parallel system of two independent exponential components of distinct rates does not: its failure
rate ends up decreasing towards the smaller of the two rates, because at large times the component
still alive is most likely the one that fails more slowly. So the class IFR is not closed under the
formation of monotone systems, while the larger class IFRA is, and the implication IFR ⇒ IFRA is
strict.

## Main statements

* `TauCeti.Reliability.isIFR_expMeasure`: an exponential law is IFR.
* `TauCeti.Reliability.not_isIFR_map_lifetime_parallelSystem_expMeasure`: the lifetime of the
  parallel system of two independent exponential components of distinct positive rates is not IFR.
* `TauCeti.Reliability.isIFRA_and_not_isIFR_parallel_exp`: for the rates `1` and `2` this lifetime
  is IFRA and not IFR.

## References

* J. Enger, *Om IFRA-fördelningar*, course note, Matematisk statistik, KTH (SF2937),
  https://www.math.kth.se/matstat/gru/sf2937/ifra.pdf: the example before Definition 1, for the
  rates `1` and `2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology

namespace TauCeti.Reliability

/-- An exponential law is IFR. For `r ≤ 0` the measure `expMeasure r` is zero and the statement
holds trivially. -/
theorem isIFR_expMeasure (r : ℝ) : IsIFR (expMeasure r) := by
  refine isIFR_def.2
    ⟨measure_eq_zero_iff_ae_notMem.2 ((ae_pos_expMeasure r).mono fun _ hx ↦ hx.le.not_gt), ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simpa [expMeasure_of_nonpos hr] using logConcave_const 0
  · have hS : (fun x ↦ expMeasure r (Ioi x)) = fun x ↦ ENNReal.ofReal (exp (-(r * max x 0))) := by
      ext x
      rw [measure_Ioi_expMeasure hr]
      split_ifs with hx
      · rw [max_eq_left hx]
      · simp [max_eq_right (not_le.1 hx).le]
    rw [hS, logConcave_ofReal_exp_iff]
    exact (((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).smul hr.le).neg

/-- The survival function at `t ≥ 0` of the parallel system of two independent exponential
components. -/
private theorem measureReal_map_lifetime_parallelSystem_expMeasure {r : Fin 2 → ℝ}
    (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun i ↦ expMeasure (r i)).map (lifetime (parallelSystem (Fin 2)))).real (Ioi t) =
      1 - (1 - exp (-(r 0 * t))) * (1 - exp (-(r 1 * t))) := by
  have := fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  rw [measureReal_map_lifetime_Ioi isCoherent_parallelSystem.isMonotoneSystem]
  simp [measureReal_Ioi_expMeasure (hr _), ht]

/-- **IFR is not closed under the formation of systems.** The lifetime of the parallel system of
two independent exponential components of distinct rates is not IFR. -/
theorem not_isIFR_map_lifetime_parallelSystem_expMeasure {r : Fin 2 → ℝ} (hr : ∀ i, 0 < r i)
    (hne : r 0 ≠ r 1) :
    ¬ IsIFR ((Measure.pi fun i ↦ expMeasure (r i)).map (lifetime (parallelSystem (Fin 2)))) := by
  have := fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  intro hIFR
  -- With `A = e^{-r₀ t}`, `B = e^{-r₁ t}`, `u = e^{-r₀}`, `v = e^{-r₁}`, the difference
  -- `S(t + 2) S(t) - S(t + 1)²` is `A B ((u - v)² - A u² (1 - v)² - B v² (1 - u)²)`,
  -- which is positive as soon as `A + B < (u - v)²`.
  have hlim (i : Fin 2) : Tendsto (fun t ↦ exp (-(r i * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hr i))
  have hpos : 0 < (exp (-r 0) - exp (-r 1)) ^ 2 := by
    have : exp (-r 0) - exp (-r 1) ≠ 0 :=
      sub_ne_zero.2 fun h ↦ hne (neg_injective (exp_injective h))
    positivity
  obtain ⟨t, hAB, ht⟩ := (((hlim 0).add (hlim 1)).eventually_lt_const
    (by simpa using hpos) |>.and (eventually_ge_atTop 0)).exists
  have h := (isIFR_iff.1 hIFR).2 t (t + 1) 1 (by linarith) zero_le_one
  have hadd (i : Fin 2) (s : ℝ) : exp (-(r i * (s + 1))) = exp (-(r i * s)) * exp (-r i) := by
    rw [← exp_add]; ring_nf
  rw [measureReal_map_lifetime_parallelSystem_expMeasure hr (by positivity : 0 ≤ t + 1 + 1),
    measureReal_map_lifetime_parallelSystem_expMeasure hr (by positivity : 0 ≤ t + 1),
    measureReal_map_lifetime_parallelSystem_expMeasure hr ht] at h
  simp only [hadd] at h
  have hmem (i : Fin 2) : exp (-r i) ∈ Icc 0 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (hr i).le)⟩
  have hu := hmem 0
  have hv := hmem 1
  have hA := exp_pos (-(r 0 * t))
  have hB := exp_pos (-(r 1 * t))
  generalize exp (-(r 0 * t)) = A at *
  generalize exp (-(r 1 * t)) = B at *
  generalize exp (-r 0) = u at *
  generalize exp (-r 1) = v at *
  have huv := unitInterval.mul_mem hu (Icc.mem_iff_one_sub_mem.mp hv)
  have hvu := unitInterval.mul_mem hv (Icc.mem_iff_one_sub_mem.mp hu)
  have h₁ : A * (u * (1 - v)) ^ 2 ≤ A :=
    mul_le_of_le_one_right hA.le (pow_le_one₀ huv.1 huv.2)
  have h₂ : B * (v * (1 - u)) ^ 2 ≤ B :=
    mul_le_of_le_one_right hB.le (pow_le_one₀ hvu.1 hvu.2)
  have h₃ : 0 < A * B * ((u - v) ^ 2 - A * (u * (1 - v)) ^ 2 - B * (v * (1 - u)) ^ 2) :=
    mul_pos (mul_pos hA hB) (by linarith)
  linarith

/-- **The implication IFR ⇒ IFRA is strict.** The lifetime of the parallel system of two
independent exponential components of rates `1` and `2` is IFRA and not IFR. -/
theorem isIFRA_and_not_isIFR_parallel_exp :
    IsIFRA ((Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)).map
        (lifetime (parallelSystem (Fin 2)))) ∧
      ¬ IsIFR ((Measure.pi fun i : Fin 2 ↦ expMeasure ((i : ℝ) + 1)).map
        (lifetime (parallelSystem (Fin 2)))) := by
  have hr (i : Fin 2) : 0 < (i : ℝ) + 1 := by positivity
  have := fun i ↦ isProbabilityMeasure_expMeasure (hr i)
  exact ⟨isIFRA_map_lifetime isCoherent_parallelSystem.isMonotoneSystem _ fun i ↦
    (isIFR_expMeasure _).isIFRA, not_isIFR_map_lifetime_parallelSystem_expMeasure hr (by simp)⟩

end TauCeti.Reliability
