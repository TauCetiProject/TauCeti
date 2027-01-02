/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Asymptotic equidistribution of sequences

Asymptotic equidistribution of sequences in topological measurable spaces, defined as weak
convergence of `TauCeti.Probability.empiricalMeasure x` to a limiting probability measure `μ`.

## Main definitions

* `TauCeti.AsympEquidistributed`: weak convergence of `TauCeti.Probability.empiricalMeasure x`
  to `μ`.
* `TauCeti.TotallyAsympEquidistributed`: `AsympEquidistributed` along every arithmetic
  progression `n ↦ x (q * n + r)` (`q > 0`).
* `TauCeti.AsympEquidistributedInt`: two-sided equidistribution of `x : ℤ → X` via both halves
  `n ↦ x (n + 1)` and `n ↦ x (-(n + 1))`.
* `TauCeti.TotallyAsympEquidistributedInt`: `AsympEquidistributedInt` along every progression
  `n ↦ x (q * n + r)` (`q > 0`, `r : ℤ`).

## Main results

* **Integral criteria:** `asympEquidistributed_iff_integral_tendsto_rclike`,
  `asympEquidistributed_iff_integral_tendsto`, `asympEquidistributed_iff_integral_tendsto_complex`.
* **Basics and invariance:** `asympEquidistributed_diracProba_of_tendsto`,
  `asympEquidistributed_const`, `asympEquidistributed_const_iff`, `AsympEquidistributed.unique`,
  `asympEquidistributed_of_subsingleton`, `AsympEquidistributed.comp`,
  `asympEquidistributed_congr_of_eventuallyEq`, `AsympEquidistributed.congr_of_eventuallyEq`,
  `asympEquidistributed_update_iff`, `asympEquidistributed_comp_succ_iff`,
  `asympEquidistributed_comp_add_iff`, `asympEquidistributed_of_periodic`.
* **Portmanteau frequencies and density:** `AsympEquidistributed.tendsto_frequency` (without
  assuming measurability of `E`), `AsympEquidistributed.eventually_frequency_gt_of_lt`,
  `AsympEquidistributed.exists_pos_eventually_frequency_ge`, `AsympEquidistributed.denseRange`.
* **Progressions and two-sided indexing:** `TotallyAsympEquidistributed.asympEquidistributed`,
  `TotallyAsympEquidistributed.comp`, `TotallyAsympEquidistributed.comp_mul_add`,
  `totallyAsympEquidistributed_comp_add_iff`, `totallyAsympEquidistributed_congr_of_eventuallyEq`,
  `TotallyAsympEquidistributed.congr_of_eventuallyEq`, `totallyAsympEquidistributed_const`,
  `totallyAsympEquidistributed_const_iff`, `not_totallyAsympEquidistributed_of_periodic`,
  `AsympEquidistributedInt.natCast`, `AsympEquidistributedInt.neg_natCast`,
  `asympEquidistributedInt_iff_natCast_and_neg_natCast`, `AsympEquidistributedInt.comp`,
  `asympEquidistributedInt_update_iff`, `asympEquidistributedInt_update_zero_iff`,
  `asympEquidistributedInt_comp_neg_iff`, `asympEquidistributedInt_comp_add_iff`,
  `TotallyAsympEquidistributedInt.asympEquidistributedInt`, `TotallyAsympEquidistributedInt.comp`,
  `TotallyAsympEquidistributedInt.comp_mul_add`, `totallyAsympEquidistributedInt_comp_neg_iff`,
  `totallyAsympEquidistributedInt_comp_add_iff`,
  `TotallyAsympEquidistributedInt.totallyAsympEquidistributed_natCast`,
  `TotallyAsympEquidistributedInt.totallyAsympEquidistributed_neg_natCast`,
  `totallyAsympEquidistributedInt_iff`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, Section 1.1.1.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti

private theorem abs_average_periodic_sub_le {X : Type*} [TopologicalSpace X] {x : ℕ → X} {q : ℕ}
    [NeZero q] (hper : Function.Periodic x q) (f : X →ᵇ ℝ) (n : ℕ) :
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j)| ≤ (2 * (q : ℝ) * ‖f‖) / ((n + 1 : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr_le : (((n + 1) % q : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (Nat.mod_lt (n + 1) (NeZero.pos q)).le
  have hqr : (q : ℝ) * (((n + 1) / q : ℕ) : ℝ) + (((n + 1) % q : ℕ) : ℝ) = (n + 1 : ℕ) := by
    exact_mod_cast Nat.div_add_mod (n + 1) q
  have hperSum : ∑ i ∈ Finset.range (n + 1), f (x i) =
      (((n + 1) / q : ℕ) : ℝ) * ∑ j ∈ Finset.range q, f (x j) +
        ∑ j ∈ Finset.range ((n + 1) % q), f (x j) := by
    have h := Finset.sum_range_mul_add_of_periodic (hper.comp f) ((n + 1) / q) ((n + 1) % q)
    rwa [Nat.div_add_mod', nsmul_eq_mul] at h
  have hEq : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j) =
      ((∑ j ∈ Finset.range ((n + 1) % q), f (x j)) -
        (((n + 1) % q : ℕ) : ℝ) * ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j))) /
          ((n + 1 : ℕ) : ℝ) := by
    rw [hperSum]; field_simp [hq.ne']
    linear_combination (∑ j ∈ Finset.range q, f (x j)) * hqr
  have hsum_le (k : ℕ) : |∑ j ∈ Finset.range k, f (x j)| ≤ (k : ℝ) * ‖f‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ f.norm_coe_le_norm (x j)).trans (by simp)
  have hS : |(q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j)| ≤ ‖f‖ := by
    rw [abs_mul, abs_inv, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left (hsum_le q) (by positivity)).trans
      (by rw [inv_mul_cancel_left₀ hq.ne'])
  rw [hEq, abs_div, Nat.abs_cast]; gcongr
  have hR := (hsum_le ((n + 1) % q)).trans (mul_le_mul_of_nonneg_right hr_le (norm_nonneg f))
  have hrS : |(((n + 1) % q : ℕ) : ℝ) * ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j))| ≤
      (q : ℝ) * ‖f‖ := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul hr_le hS (abs_nonneg _) hq.le
  linarith [abs_sub (∑ j ∈ Finset.range ((n + 1) % q), f (x j))
    ((((n + 1) % q : ℕ) : ℝ) * ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j)))]

/-! ### Definition, integral characterizations, and basic properties -/

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A sequence `x : ℕ → X` is asymptotically equidistributed for `μ : ProbabilityMeasure X` if
`TauCeti.Probability.empiricalMeasure x` converges weakly to `μ`. -/
def AsympEquidistributed (x : ℕ → X) (μ : ProbabilityMeasure X) : Prop :=
  Tendsto (Probability.empiricalMeasure x) atTop (𝓝 μ)

/-- Equidistribution is equivalent to convergence of empirical averages of bounded continuous
`𝕜`-valued functions (`𝕜 = ℝ` or `ℂ`) to their `μ`-integrals. -/
theorem asympEquidistributed_iff_integral_tendsto_rclike (𝕜 : Type*) [RCLike 𝕜]
    (x : ℕ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed x μ ↔ ∀ f : X →ᵇ 𝕜,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  rw [AsympEquidistributed, ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜]
  refine forall_congr' fun f ↦ ?_
  simp only [Probability.integral_empiricalMeasure f.continuous.stronglyMeasurable,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]

/-- Real bounded continuous test-function characterization of asymptotic equidistribution. -/
theorem asympEquidistributed_iff_integral_tendsto (x : ℕ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed x μ ↔ ∀ f : X →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) :=
  asympEquidistributed_iff_integral_tendsto_rclike ℝ x μ

/-- Complex bounded continuous test-function characterization of asymptotic equidistribution. -/
theorem asympEquidistributed_iff_integral_tendsto_complex (x : ℕ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed x μ ↔ ∀ f : X →ᵇ ℂ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) :=
  asympEquidistributed_iff_integral_tendsto_rclike ℂ x μ

/-- Any sequence converging to `p` is asymptotically equidistributed for `diracProba p`. -/
theorem asympEquidistributed_diracProba_of_tendsto {x : ℕ → X} {p : X}
    (hx : Tendsto x atTop (𝓝 p)) : AsympEquidistributed x (diracProba p) := by
  rw [asympEquidistributed_iff_integral_tendsto]
  intro f
  rw [diracProba_toMeasure, integral_dirac' f p f.continuous.stronglyMeasurable]
  simpa only [Function.comp_def] using
    ((f.continuous.tendsto p).comp hx).cesaro.comp (tendsto_add_atTop_nat 1)

/-- Every constant sequence is asymptotically equidistributed for the Dirac mass at its value. -/
@[simp]
theorem asympEquidistributed_const (p : X) :
    AsympEquidistributed (fun _ : ℕ ↦ p) (diracProba p) :=
  asympEquidistributed_diracProba_of_tendsto tendsto_const_nhds

/-- When `ProbabilityMeasure X` is Hausdorff (e.g. under `HasOuterApproxClosed X` and
`BorelSpace X`), a sequence is asymptotically equidistributed for at most one measure. -/
theorem AsympEquidistributed.unique [T2Space (ProbabilityMeasure X)] {x : ℕ → X}
    {μ ν : ProbabilityMeasure X} (hμ : AsympEquidistributed x μ)
    (hν : AsympEquidistributed x ν) : μ = ν :=
  tendsto_nhds_unique hμ hν

/-- Under `T2Space (ProbabilityMeasure X)` (e.g. `HasOuterApproxClosed X` and `BorelSpace X`),
the constant sequence at `p` is equidistributed for `μ` iff `μ = diracProba p`. -/
@[simp]
theorem asympEquidistributed_const_iff [T2Space (ProbabilityMeasure X)] (p : X)
    (μ : ProbabilityMeasure X) : AsympEquidistributed (fun _ : ℕ ↦ p) μ ↔ μ = diracProba p :=
  ⟨fun h ↦ h.unique (asympEquidistributed_const p), fun h ↦ h ▸ asympEquidistributed_const p⟩

/-- On a subsingleton space, every sequence is asymptotically equidistributed for every law. -/
theorem asympEquidistributed_of_subsingleton [Subsingleton X] (x : ℕ → X)
    (μ : ProbabilityMeasure X) : AsympEquidistributed x μ := by
  have hμ : μ = diracProba (x 0) :=
    ProbabilityMeasure.toMeasure_injective (Measure.eq_dirac_of_subsingleton (μ : Measure X) (x 0))
  rw [show x = fun _ ↦ x 0 from funext fun n ↦ Subsingleton.elim (x n) (x 0), hμ]
  exact asympEquidistributed_const (x 0)

/-- Continuous `μ`-almost everywhere measurable pushforwards preserve asymptotic equidistribution.
-/
theorem AsympEquidistributed.comp {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributed x μ) {f : X → Y} (hf : Continuous f)
    (hm : AEMeasurable f (μ : Measure X)) :
    AsympEquidistributed (f ∘ x) (μ.map f) := by
  rw [asympEquidistributed_iff_integral_tendsto] at hx ⊢
  intro g
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm g.continuous.aestronglyMeasurable]
  exact hx (g.compContinuous ⟨f, hf⟩)

/-! ### Invariance under finite modifications, shifts, and periodicity -/

/-- Sequences agreeing for all sufficiently large indices have the same equidistribution limits. -/
theorem asympEquidistributed_congr_of_eventuallyEq {x y : ℕ → X} (hxy : x =ᶠ[atTop] y)
    (μ : ProbabilityMeasure X) : AsympEquidistributed x μ ↔ AsympEquidistributed y μ := by
  simp only [asympEquidistributed_iff_integral_tendsto]
  refine forall_congr' fun f ↦ ?_
  have h0 : Tendsto (fun i : ℕ ↦ f (x i) - f (y i)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hxy.mono fun i hi ↦ by simp [hi])
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (y i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Finset.sum_sub_distrib, mul_sub] using
      h0.cesaro.comp (tendsto_add_atTop_nat 1)
  exact ⟨fun hx ↦ by simpa using hx.sub hdiff, fun hy ↦ by simpa using hy.add hdiff⟩

/-- Dot-notation form of `asympEquidistributed_congr_of_eventuallyEq`. -/
theorem AsympEquidistributed.congr_of_eventuallyEq {x y : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributed x μ) (hxy : x =ᶠ[atTop] y) : AsympEquidistributed y μ :=
  (asympEquidistributed_congr_of_eventuallyEq hxy μ).1 hx

/-- Modifying a single entry of a sequence does not change asymptotic equidistribution. -/
@[simp]
theorem asympEquidistributed_update_iff (x : ℕ → X) (k : ℕ) (a : X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (Function.update x k a) μ ↔ AsympEquidistributed x μ :=
  asympEquidistributed_congr_of_eventuallyEq
    (eventually_atTop.2 ⟨k + 1, fun n hn ↦ Function.update_of_ne (by omega : n ≠ k) a x⟩) μ

/-- Shifting a sequence by `1` preserves asymptotic equidistribution. -/
theorem asympEquidistributed_comp_succ_iff (x : ℕ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (fun n ↦ x (n + 1)) μ ↔ AsympEquidistributed x μ := by
  simp only [asympEquidistributed_iff_integral_tendsto]
  refine forall_congr' fun f ↦ ?_
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x (i + 1)) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp (tendsto_add_atTop_nat 1))
    have hsum : ∑ i ∈ Finset.range (n + 1), f (x (i + 1)) -
        ∑ i ∈ Finset.range (n + 1), f (x i) = f (x (n + 1)) - f (x 0) := by
      have h := (Finset.sum_range_succ (fun i ↦ f (x i)) (n + 1)).symm.trans
        (Finset.sum_range_succ' (fun i ↦ f (x i)) (n + 1))
      linarith
    rw [Real.norm_eq_abs, ← mul_sub, hsum, abs_mul, abs_inv, Nat.abs_cast,
      Function.comp_apply, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((Real.dist_eq _ _).symm ▸ f.dist_le_two_norm (x (n + 1)) (x 0)) (by positivity)
  exact ⟨fun h ↦ by simpa using h.sub hdiff, fun h ↦ by simpa using h.add hdiff⟩

/-- Shifting the index of a sequence by `m` does not change asymptotic equidistribution. -/
@[simp]
theorem asympEquidistributed_comp_add_iff (x : ℕ → X) (m : ℕ) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (fun n ↦ x (n + m)) μ ↔ AsympEquidistributed x μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [add_right_comm _ 1 m, add_assoc] using
      (asympEquidistributed_comp_succ_iff (fun n ↦ x (n + m)) μ).trans ih

/-- Every periodic sequence of positive period `q` is asymptotically equidistributed for the
empirical probability measure of one period. -/
theorem asympEquidistributed_of_periodic {x : ℕ → X} {q : ℕ} [NeZero q]
    (hper : Function.Periodic x q) :
    AsympEquidistributed x (Probability.empiricalMeasureOfFintype (fun i : Fin q ↦ x i)) := by
  rw [asympEquidistributed_iff_integral_tendsto]
  intro f
  have hint : ∫ y, f y ∂(Probability.empiricalMeasureOfFintype (fun i : Fin q ↦ x i) :
      Measure X) = (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j) := by
    rw [Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i ↦ f (x i)) q]
  rw [hint, ← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm
    (fun n ↦ by simpa [Real.norm_eq_abs] using abs_average_periodic_sub_le hper f n)
    ((tendsto_const_div_atTop_nhds_zero_nat (2 * (q : ℝ) * ‖f‖)).comp (tendsto_add_atTop_nat 1))

/-! ### Visiting frequencies, Portmanteau bounds, and dense range -/

/-- **Portmanteau frequency limit.** In a space with `HasOuterApproxClosed X`, if `x` is
asymptotically equidistributed for `μ` and `E` has `μ`-null frontier, then
`#{i < n + 1 : x i ∈ E} / (n + 1) → μ.real E`. No measurability assumption on `E` is needed. -/
theorem AsympEquidistributed.tendsto_frequency [HasOuterApproxClosed X] {x : ℕ → X}
    {μ : ProbabilityMeasure X} (hx : AsympEquidistributed x μ) {E : Set X}
    [DecidablePred (· ∈ E)] (hE : (μ : Measure X) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦
        (((Finset.range (n + 1)).filter fun i ↦ x i ∈ E).card : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 ((μ : Measure X).real E)) := by
  classical
  -- Sandwich `E` between the measurable sets `interior E` and `closure E`.
  have hlim (S : Set X) (hSm : MeasurableSet S) (hfr : frontier S ⊆ frontier E)
      (hμS : (μ : Measure X) S = (μ : Measure X) E) :
      Tendsto (fun n : ℕ ↦ (((Finset.range (n + 1)).filter fun i ↦ x i ∈ S).card : ℝ) /
        (n + 1 : ℝ)) atTop (𝓝 ((μ : Measure X).real E)) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) S)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hx
        (measure_mono_null hfr hE))
    simpa only [Function.comp_def, ← measureReal_def, hμS,
      Probability.empiricalMeasure_real_apply_eq_card_filter hSm] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlim (interior E) isOpen_interior.measurableSet frontier_interior_subset
      (measure_interior_of_null_frontier hE))
    (hlim (closure E) isClosed_closure.measurableSet frontier_closure_subset
      (measure_closure_of_null_frontier hE))
    (fun _ ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 <| Finset.card_le_card fun _ hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.left, interior_subset hi.right⟩)
      (by positivity))
    (fun _ ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 <| Finset.card_le_card fun _ hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.left, subset_closure hi.right⟩)
      (by positivity))

/-- In a space with `HasOuterApproxClosed X`, for an open set `U` and `c < μ.real U`, visiting
frequencies of `U` eventually exceed `c`. -/
theorem AsympEquidistributed.eventually_frequency_gt_of_lt [HasOuterApproxClosed X] {x : ℕ → X}
    {μ : ProbabilityMeasure X} (hx : AsympEquidistributed x μ) {U : Set X}
    [DecidablePred (· ∈ U)] (hU : IsOpen U) {c : ℝ} (hc : c < (μ : Measure X).real U) :
    ∀ᶠ n : ℕ in atTop,
      c < (((Finset.range (n + 1)).filter fun i ↦ x i ∈ U).card : ℝ) / (n + 1 : ℝ) := by
  rcases le_or_gt 0 c with hc0 | hc0
  · have hlt : ENNReal.ofReal c < atTop.liminf fun n ↦
        (Probability.empiricalMeasure x n : Measure X) U :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top _ _)).2 hc)
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx hU)
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    rw [← Probability.empiricalMeasure_real_apply_eq_card_filter hU.measurableSet, measureReal_def]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top _ _)).1 hn
  · exact Eventually.of_forall fun _ ↦ hc0.trans_le (by positivity)

/-- In a space with `HasOuterApproxClosed X`, an open set `U` of positive `μ`-measure is visited
with positive lower density. -/
theorem AsympEquidistributed.exists_pos_eventually_frequency_ge [HasOuterApproxClosed X]
    {x : ℕ → X} {μ : ProbabilityMeasure X} (hx : AsympEquidistributed x μ) {U : Set X}
    [DecidablePred (· ∈ U)] (hU : IsOpen U) (hμU : 0 < (μ : Measure X) U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (((Finset.range (n + 1)).filter fun i ↦ x i ∈ U).card : ℝ) / (n + 1 : ℝ) := by
  have hpos : 0 < (μ : Measure X).real U := ENNReal.toReal_pos hμU.ne' (measure_ne_top _ _)
  exact ⟨(μ : Measure X).real U / 2, half_pos hpos,
    (hx.eventually_frequency_gt_of_lt hU (half_lt_self hpos)).mono fun _ h ↦ h.le⟩

/-- In a space with `HasOuterApproxClosed X`, if `μ` charges every nonempty open set and `x` is
asymptotically equidistributed for `μ`, then `x` has dense range. -/
theorem AsympEquidistributed.denseRange [HasOuterApproxClosed X] {x : ℕ → X}
    {μ : ProbabilityMeasure X} [(μ : Measure X).IsOpenPosMeasure]
    (hx : AsympEquidistributed x μ) : DenseRange x :=
  Probability.denseRange_of_tendsto_empiricalMeasure hx

end Basic

/-! ### Total asymptotic equidistribution on `ℕ` -/

section TotalNat

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- `x : ℕ → X` is totally asymptotically equidistributed for `μ` if `n ↦ x (q * n + r)` is
asymptotically equidistributed for `μ` for all `q > 0` and `r : ℕ`. -/
def TotallyAsympEquidistributed (x : ℕ → X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ q r : ℕ, 0 < q → AsympEquidistributed (fun n ↦ x (q * n + r)) μ

/-- Total asymptotic equidistribution implies plain asymptotic equidistribution (`q = 1`, `r = 0`).
-/
theorem TotallyAsympEquidistributed.asympEquidistributed {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributed x μ) : AsympEquidistributed x μ := by
  simpa only [one_mul, add_zero] using hx 1 0 zero_lt_one

/-- Continuous `μ`-almost everywhere measurable pushforwards preserve total asymptotic
equidistribution. -/
theorem TotallyAsympEquidistributed.comp {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributed x μ) {f : X → Y} (hf : Continuous f)
    (hm : AEMeasurable f (μ : Measure X)) :
    TotallyAsympEquidistributed (f ∘ x) (μ.map f) :=
  fun q r hq ↦ (hx q r hq).comp hf hm

/-- Passing to any positive-step arithmetic progression preserves total equidistribution. -/
theorem TotallyAsympEquidistributed.comp_mul_add {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributed x μ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    TotallyAsympEquidistributed (fun n ↦ x (q * n + r)) μ := by
  intro q' r' hq'
  rw [show (fun n ↦ x (q * (q' * n + r') + r)) = fun n ↦ x ((q * q') * n + (q * r' + r)) from
    funext fun _ ↦ by ring_nf]
  exact hx (q * q') (q * r' + r) (Nat.mul_pos hq hq')

/-- Shifting a sequence by `m` preserves total asymptotic equidistribution. -/
@[simp]
theorem totallyAsympEquidistributed_comp_add_iff (x : ℕ → X) (m : ℕ) (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributed (fun n ↦ x (n + m)) μ ↔ TotallyAsympEquidistributed x μ := by
  refine ⟨fun h q r hq ↦ ?_, fun h q r hq ↦ by simpa only [add_assoc] using h q (r + m) hq⟩
  rw [← asympEquidistributed_comp_add_iff (fun n ↦ x (q * n + r)) m,
    show (fun n ↦ x (q * (n + m) + r)) = fun n ↦ x ((q * n + (r + (q - 1) * m)) + m) from
      funext fun _ ↦ by congr 1; cases q with | zero => omega | succ _ => simp; ring]
  exact h q (r + (q - 1) * m) hq

/-- Eventually equal sequences have the same total asymptotic equidistribution limits. -/
theorem totallyAsympEquidistributed_congr_of_eventuallyEq {x y : ℕ → X} (hxy : x =ᶠ[atTop] y)
    (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributed x μ ↔ TotallyAsympEquidistributed y μ := by
  refine forall₃_congr fun q _ hq ↦ asympEquidistributed_congr_of_eventuallyEq ?_ μ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxy
  exact eventually_atTop.2 ⟨N, fun n hn ↦ hN _ (by have := Nat.le_mul_of_pos_left n hq; omega)⟩

/-- Dot-notation form of `totallyAsympEquidistributed_congr_of_eventuallyEq`. -/
theorem TotallyAsympEquidistributed.congr_of_eventuallyEq {x y : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributed x μ) (hxy : x =ᶠ[atTop] y) :
    TotallyAsympEquidistributed y μ :=
  (totallyAsympEquidistributed_congr_of_eventuallyEq hxy μ).1 hx

/-- Every constant sequence is totally asymptotically equidistributed for its Dirac mass. -/
@[simp]
theorem totallyAsympEquidistributed_const (p : X) :
    TotallyAsympEquidistributed (fun _ : ℕ ↦ p) (diracProba p) :=
  fun _ _ _ ↦ asympEquidistributed_const p

/-- Under `T2Space (ProbabilityMeasure X)`, a constant sequence is totally equidistributed for `μ`
iff `μ = diracProba p`. -/
@[simp]
theorem totallyAsympEquidistributed_const_iff [T2Space (ProbabilityMeasure X)] (p : X)
    (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributed (fun _ : ℕ ↦ p) μ ↔ μ = diracProba p :=
  ⟨fun h ↦ h.asympEquidistributed.unique (asympEquidistributed_const p),
    fun h ↦ h ▸ totallyAsympEquidistributed_const p⟩

/-- A non-constant periodic sequence of positive period `q` is never totally asymptotically
equidistributed when `ProbabilityMeasure X` is Hausdorff and `MeasurableSpace.SeparatesPoints X`
holds. -/
theorem not_totallyAsympEquidistributed_of_periodic [T2Space (ProbabilityMeasure X)]
    [MeasurableSpace.SeparatesPoints X] {x : ℕ → X} {q : ℕ} (hq : 0 < q)
    (hper : Function.Periodic x q) {r₁ r₂ : ℕ} (hne : x r₁ ≠ x r₂)
    (μ : ProbabilityMeasure X) : ¬ TotallyAsympEquidistributed x μ := by
  intro htot
  have hc (r : ℕ) : (fun n : ℕ ↦ x (q * n + r)) = fun _ ↦ x r := funext fun n ↦ by
    rw [add_comm, mul_comm]; simpa only [Nat.cast_id] using hper.nat_mul n r
  have h1 : μ = diracProba (x r₁) := by
    have := htot q r₁ hq; rwa [hc r₁, asympEquidistributed_const_iff] at this
  have h2 : μ = diracProba (x r₂) := by
    have := htot q r₂ hq; rwa [hc r₂, asympEquidistributed_const_iff] at this
  exact hne (injective_diracProba (h1.symm.trans h2))

end TotalNat

/-! ### Two-sided integer indexing -/

section TwoSidedInt

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Two-sided asymptotic equidistribution on `ℤ`: both halves `n ↦ x (n + 1)` and
`n ↦ x (-(n + 1))` are asymptotically equidistributed for `μ`, omitting `x 0`. -/
def AsympEquidistributedInt (x : ℤ → X) (μ : ProbabilityMeasure X) : Prop :=
  AsympEquidistributed (fun n : ℕ ↦ x ((n : ℤ) + 1)) μ ∧
    AsympEquidistributed (fun n : ℕ ↦ x (-((n : ℤ) + 1))) μ

/-- Total two-sided asymptotic equidistribution on `ℤ` along all progressions `q * n + r`
(`q > 0`, `r : ℤ`). -/
def TotallyAsympEquidistributedInt (x : ℤ → X) (μ : ProbabilityMeasure X) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ r : ℤ, AsympEquidistributedInt (fun n : ℤ ↦ x ((q : ℤ) * n + r)) μ

/-- Restriction of a two-sided asymptotically equidistributed sequence to `ℕ`. -/
theorem AsympEquidistributedInt.natCast {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributedInt x μ) : AsympEquidistributed (fun n : ℕ ↦ x n) μ := by
  rw [← asympEquidistributed_comp_succ_iff]; simpa only [Nat.cast_add_one] using hx.left

/-- Restriction of a two-sided asymptotically equidistributed sequence to `-ℕ`. -/
theorem AsympEquidistributedInt.neg_natCast {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributedInt x μ) : AsympEquidistributed (fun n : ℕ ↦ x (-(n : ℤ))) μ := by
  rw [← asympEquidistributed_comp_succ_iff]; simpa only [Nat.cast_add_one] using hx.right

/-- Two-sided equidistribution is equivalent to one-sided equidistribution of `x n` and `x (-n)`.
-/
theorem asympEquidistributedInt_iff_natCast_and_neg_natCast (x : ℤ → X)
    (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt x μ ↔
      AsympEquidistributed (fun n : ℕ ↦ x n) μ ∧
        AsympEquidistributed (fun n : ℕ ↦ x (-(n : ℤ))) μ :=
  ⟨fun h ↦ ⟨h.natCast, h.neg_natCast⟩, fun ⟨hpos, hneg⟩ ↦
    ⟨by simpa only [Nat.cast_add_one] using (asympEquidistributed_comp_succ_iff _ μ).2 hpos,
      by simpa only [Nat.cast_add_one] using (asympEquidistributed_comp_succ_iff _ μ).2 hneg⟩⟩

/-- Continuous `μ`-almost everywhere measurable pushforwards preserve two-sided asymptotic
equidistribution. -/
theorem AsympEquidistributedInt.comp {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributedInt x μ) {f : X → Y} (hf : Continuous f)
    (hm : AEMeasurable f (μ : Measure X)) :
    AsympEquidistributedInt (f ∘ x) (μ.map f) :=
  ⟨hx.left.comp hf hm, hx.right.comp hf hm⟩

/-- Modifying a single entry of a two-sided sequence does not change two-sided asymptotic
equidistribution. -/
@[simp]
theorem asympEquidistributedInt_update_iff (x : ℤ → X) (k : ℤ) (a : X)
    (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (Function.update x k a) μ ↔ AsympEquidistributedInt x μ :=
  and_congr
    (asympEquidistributed_congr_of_eventuallyEq
      (eventually_atTop.2 ⟨k.natAbs, fun _ _ ↦ Function.update_of_ne (by omega) a x⟩) μ)
    (asympEquidistributed_congr_of_eventuallyEq
      (eventually_atTop.2 ⟨k.natAbs, fun _ _ ↦ Function.update_of_ne (by omega) a x⟩) μ)

/-- Changing `x 0` has no effect on two-sided asymptotic equidistribution. -/
theorem asympEquidistributedInt_update_zero_iff (x : ℤ → X) (a : X) (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (Function.update x 0 a) μ ↔ AsympEquidistributedInt x μ :=
  asympEquidistributedInt_update_iff x 0 a μ

/-- Reversing the sign of the integer index preserves two-sided asymptotic equidistribution. -/
@[simp]
theorem asympEquidistributedInt_comp_neg_iff (x : ℤ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (fun n : ℤ ↦ x (-n)) μ ↔ AsympEquidistributedInt x μ := by
  simp only [AsympEquidistributedInt, neg_neg, and_comm]

private theorem asympEquidistributedInt_comp_add_nat_iff (x : ℤ → X) (m : ℕ)
    (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (fun n : ℤ ↦ x (n + m)) μ ↔ AsympEquidistributedInt x μ := by
  rw [AsympEquidistributedInt, AsympEquidistributedInt]
  refine and_congr ?_ ?_
  · rw [show (fun n : ℕ ↦ x ((n : ℤ) + 1 + (m : ℤ))) =
        fun n : ℕ ↦ x (((n + m : ℕ) : ℤ) + 1) from funext fun _ ↦ by push_cast; ring_nf]
    exact asympEquidistributed_comp_add_iff (fun n : ℕ ↦ x ((n : ℤ) + 1)) m μ
  · rw [← asympEquidistributed_comp_add_iff (fun n : ℕ ↦ x (-((n : ℤ) + 1) + (m : ℤ))) m,
      show (fun n : ℕ ↦ x (-(((n + m : ℕ) : ℤ) + 1) + (m : ℤ))) =
        fun n : ℕ ↦ x (-((n : ℤ) + 1)) from funext fun _ ↦ by push_cast; ring_nf]

/-- Shifting a two-sided sequence by any integer `r` preserves two-sided equidistribution. -/
@[simp]
theorem asympEquidistributedInt_comp_add_iff (x : ℤ → X) (r : ℤ) (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (fun n : ℤ ↦ x (n + r)) μ ↔ AsympEquidistributedInt x μ := by
  cases r with
  | ofNat m => exact asympEquidistributedInt_comp_add_nat_iff x m μ
  | negSucc m =>
    rw [← asympEquidistributedInt_comp_neg_iff (fun n : ℤ ↦ x (n + Int.negSucc m)),
      show (fun n : ℤ ↦ x (-n + Int.negSucc m)) =
        fun n : ℤ ↦ x (-(n + ((m + 1 : ℕ) : ℤ))) from funext fun _ ↦ by
          rw [Int.negSucc_eq]; push_cast; ring_nf,
      asympEquidistributedInt_comp_add_nat_iff (fun n : ℤ ↦ x (-n)) (m + 1) μ,
      asympEquidistributedInt_comp_neg_iff]

/-- Total two-sided equidistribution implies plain two-sided equidistribution (`q = 1`, `r = 0`).
-/
theorem TotallyAsympEquidistributedInt.asympEquidistributedInt {x : ℤ → X}
    {μ : ProbabilityMeasure X} (hx : TotallyAsympEquidistributedInt x μ) :
    AsympEquidistributedInt x μ := by
  simpa only [Nat.cast_one, one_mul, add_zero] using hx 1 zero_lt_one 0

/-- Continuous `μ`-almost everywhere measurable pushforwards preserve total two-sided asymptotic
equidistribution. -/
theorem TotallyAsympEquidistributedInt.comp {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributedInt x μ) {f : X → Y} (hf : Continuous f)
    (hm : AEMeasurable f (μ : Measure X)) :
    TotallyAsympEquidistributedInt (f ∘ x) (μ.map f) :=
  fun q hq r ↦ (hx q hq r).comp hf hm

/-- Passing to any progression with nonzero integer step `q ≠ 0` and integer shift `r` preserves
total two-sided equidistribution. -/
theorem TotallyAsympEquidistributedInt.comp_mul_add {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributedInt x μ) {q : ℤ} (hq : q ≠ 0) (r : ℤ) :
    TotallyAsympEquidistributedInt (fun n : ℤ ↦ x (q * n + r)) μ := by
  intro q' hq' r'
  have hmul : q * (q' : ℤ) ≠ 0 := mul_ne_zero hq (Int.natCast_ne_zero.2 hq'.ne')
  rw [show (fun n : ℤ ↦ x (q * ((q' : ℤ) * n + r') + r)) =
      fun n : ℤ ↦ x ((q * q') * n + (q * r' + r)) from funext fun _ ↦ by ring_nf]
  rcases lt_or_gt_of_ne hmul with hlt | hgt
  · rw [← asympEquidistributedInt_comp_neg_iff,
      show (fun n : ℤ ↦ x (q * q' * -n + (q * r' + r))) =
        fun n : ℤ ↦ x (((-(q * q')).toNat : ℤ) * n + (q * r' + r)) from
        funext fun _ ↦ by rw [Int.toNat_of_nonneg (by omega)]; ring_nf]
    exact hx (-(q * q')).toNat (by omega) (q * r' + r)
  · rw [show (fun n : ℤ ↦ x (q * q' * n + (q * r' + r))) =
        fun n : ℤ ↦ x (((q * q').toNat : ℤ) * n + (q * r' + r)) from
        funext fun _ ↦ by rw [Int.toNat_of_nonneg (by omega)]]
    exact hx (q * q').toNat (by omega) (q * r' + r)

/-- Reversing the sign of the integer index preserves total two-sided equidistribution. -/
@[simp]
theorem totallyAsympEquidistributedInt_comp_neg_iff (x : ℤ → X) (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributedInt (fun n : ℤ ↦ x (-n)) μ ↔
      TotallyAsympEquidistributedInt x μ :=
  ⟨fun h ↦ by simpa only [neg_one_mul, add_zero, neg_neg] using
      h.comp_mul_add (neg_ne_zero.2 one_ne_zero) 0,
    fun h ↦ by simpa only [neg_one_mul, add_zero] using
      h.comp_mul_add (neg_ne_zero.2 one_ne_zero) 0⟩

/-- Shifting a two-sided sequence by any integer `r` preserves total two-sided equidistribution. -/
@[simp]
theorem totallyAsympEquidistributedInt_comp_add_iff (x : ℤ → X) (r : ℤ)
    (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributedInt (fun n : ℤ ↦ x (n + r)) μ ↔
      TotallyAsympEquidistributedInt x μ :=
  ⟨fun h ↦ by simpa only [one_mul, add_assoc, neg_add_cancel, add_zero] using
      h.comp_mul_add one_ne_zero (-r),
    fun h ↦ by simpa only [one_mul] using h.comp_mul_add one_ne_zero r⟩

/-- Total two-sided equidistribution on `ℤ` implies total one-sided equidistribution of `x n`. -/
theorem TotallyAsympEquidistributedInt.totallyAsympEquidistributed_natCast {x : ℤ → X}
    {μ : ProbabilityMeasure X} (hx : TotallyAsympEquidistributedInt x μ) :
    TotallyAsympEquidistributed (fun n : ℕ ↦ x n) μ := fun q r hq ↦ by
  simpa only [Nat.cast_add, Nat.cast_mul] using (hx q hq r).natCast

/-- Total two-sided equidistribution on `ℤ` implies total one-sided equidistribution of `x (-n)`.
-/
theorem TotallyAsympEquidistributedInt.totallyAsympEquidistributed_neg_natCast {x : ℤ → X}
    {μ : ProbabilityMeasure X} (hx : TotallyAsympEquidistributedInt x μ) :
    TotallyAsympEquidistributed (fun n : ℕ ↦ x (-(n : ℤ))) μ := by
  intro q r hq
  have h := (hx q hq (-(r : ℤ))).neg_natCast
  rwa [show (fun n : ℕ ↦ x ((q : ℤ) * -(n : ℤ) + -(r : ℤ))) =
      fun n : ℕ ↦ x (-((q * n + r : ℕ) : ℤ)) from funext fun _ ↦ by push_cast; ring_nf] at h

/-- Total two-sided equidistribution is equivalent to total one-sided equidistribution of both
`n ↦ x n` and `n ↦ x (-n)`. -/
theorem totallyAsympEquidistributedInt_iff (x : ℤ → X) (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributedInt x μ ↔
      TotallyAsympEquidistributed (fun n : ℕ ↦ x n) μ ∧
        TotallyAsympEquidistributed (fun n : ℕ ↦ x (-(n : ℤ))) μ := by
  refine ⟨fun h ↦ ⟨h.totallyAsympEquidistributed_natCast,
      h.totallyAsympEquidistributed_neg_natCast⟩, fun ⟨hpos, hneg⟩ q hq r ↦ ?_⟩
  have hqZ : (0 : ℤ) < q := Int.natCast_pos.2 hq
  set k : ℤ := r / q; set s : ℕ := (r % q).toNat
  have hs_lt : s < q := by
    have := Int.emod_lt_of_pos r hqZ; have := Int.emod_nonneg r hqZ.ne'; omega
  have hr : r = (q : ℤ) * k + s := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg r hqZ.ne')]; linarith [Int.mul_ediv_add_emod r (q : ℤ)]
  rw [show (fun n : ℤ ↦ x ((q : ℤ) * n + r)) = fun n : ℤ ↦ x ((q : ℤ) * (n + k) + s) from
      funext fun _ ↦ by rw [hr]; ring_nf,
    asympEquidistributedInt_comp_add_iff (fun n : ℤ ↦ x ((q : ℤ) * n + s)) k μ]
  refine ⟨?_, ?_⟩
  · rw [show (fun n : ℕ ↦ x ((q : ℤ) * ((n : ℤ) + 1) + s)) =
        fun n : ℕ ↦ x ((q * n + (q + s) : ℕ) : ℤ) from funext fun _ ↦ by push_cast; ring_nf]
    exact hpos q (q + s) hq
  · rw [show (fun n : ℕ ↦ x ((q : ℤ) * (-((n : ℤ) + 1)) + s)) =
        fun n : ℕ ↦ x (-((q * n + (q - s) : ℕ) : ℤ)) from funext fun _ ↦ by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs_lt.le]; ring_nf]
    exact hneg q (q - s) hq

end TwoSidedInt

/-! ### Worked examples and sharpness controls -/

section Examples

private def oscillatingBool (n : ℕ) : Bool := decide (n ≠ 0 ∧ Nat.log 2 n % 2 = 0)

private theorem oscillatingBool_of_pow {k n : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    oscillatingBool n = decide (k % 2 = 0) := by
  have hpos : 0 < 2 ^ k := by positivity
  have hn : n ≠ 0 := by omega
  simp [oscillatingBool, hn, (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hn⟩)).2 ⟨h1, h2⟩]

private theorem card_oscillatingBool (m : ℕ) :
    3 * ((Finset.range (2 ^ (2 * m + 1))).filter fun i ↦ oscillatingBool i = true).card + 1 =
      2 * 2 ^ (2 * m + 1) ∧
    3 * ((Finset.range (2 ^ (2 * m + 2))).filter fun i ↦ oscillatingBool i = true).card + 1 =
      2 ^ (2 * m + 2) := by
  have hsplit {a b : ℕ} (hab : a ≤ b) :
      ((Finset.range b).filter fun i ↦ oscillatingBool i = true).card =
        ((Finset.range a).filter fun i ↦ oscillatingBool i = true).card +
          ((Finset.Ico a b).filter fun i ↦ oscillatingBool i = true).card := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab, Finset.filter_union,
      Finset.card_union_of_disjoint ((Finset.Ico_disjoint_Ico_consecutive 0 a b).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hf (k : ℕ) : (Finset.Ico (2 ^ (2 * k + 1)) (2 ^ (2 * k + 2))).filter
      (fun i ↦ oscillatingBool i = true) = ∅ :=
    Finset.filter_false_of_mem fun _ hi ↦ by
      obtain ⟨ha, hb⟩ := Finset.mem_Ico.1 hi
      rw [oscillatingBool_of_pow (k := 2 * k + 1) ha hb]; simp [Nat.add_mod]
  have hodd : ∀ k : ℕ, 3 * ((Finset.range (2 ^ (2 * k + 1))).filter
      fun i ↦ oscillatingBool i = true).card + 1 = 2 * 2 ^ (2 * k + 1) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      have ht : (Finset.Ico (2 ^ (2 * k + 2)) (2 ^ (2 * (k + 1) + 1))).filter
          (fun i ↦ oscillatingBool i = true) =
          Finset.Ico (2 ^ (2 * k + 2)) (2 ^ (2 * (k + 1) + 1)) :=
        Finset.filter_true_of_mem fun _ hi ↦ by
          obtain ⟨ha, hb⟩ := Finset.mem_Ico.1 hi
          rw [oscillatingBool_of_pow (k := 2 * (k + 1)) ha hb]; simp [Nat.mul_mod_right]
      rw [hsplit (Nat.pow_le_pow_right two_pos (by omega : 2 * k + 2 ≤ _)),
        hsplit (Nat.pow_le_pow_right two_pos (by omega : 2 * k + 1 ≤ _)),
        ht, hf k, Finset.card_empty, add_zero, Nat.card_Ico]
      have : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by ring
      have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  refine ⟨hodd m, ?_⟩
  rw [hsplit (Nat.pow_le_pow_right two_pos (by omega : 2 * m + 1 ≤ _)), hf m,
    Finset.card_empty, add_zero, show 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) by ring]
  exact hodd m

-- Tao Example 1.1.1: `oscillatingBool` is equidistributed for no probability measure on `Bool`.
example (μ : ProbabilityMeasure Bool) : ¬ AsympEquidistributed oscillatingBool μ := by
  intro hμ
  have hfreq := hμ.tendsto_frequency (E := {true}) (by simp [isClopen_discrete])
  have hsub (d : ℕ) (c : ℝ)
      (hc : ∀ m : ℕ, (3 : ℝ) * (((Finset.range (2 ^ (2 * m + d))).filter
        fun i ↦ oscillatingBool i = true).card : ℝ) + 1 = 3 * c * (2 : ℝ) ^ (2 * m + d)) :
      c = (μ : Measure Bool).real {true} := by
    have ht_idx : Tendsto (fun m : ℕ ↦ 2 ^ (2 * m + d) - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun N ↦ ⟨N + 1, fun m hm ↦ by
        have : 2 * m + d < 2 ^ (2 * m + d) := Nat.lt_two_pow_self; omega⟩
    have h0 : Tendsto (fun m : ℕ ↦ 1 / (3 * (2 : ℝ) ^ (2 * m + d))) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).comp
        ((tendsto_add_atTop_nat d).comp (tendsto_id.const_mul_atTop' two_pos))
      simpa only [one_div, Function.comp_def, id_eq] using
        tendsto_inv_atTop_zero.comp (hp.const_mul_atTop (by positivity : (0 : ℝ) < 3))
    have hlim : Tendsto (fun m : ℕ ↦ c - 1 / (3 * (2 : ℝ) ^ (2 * m + d))) atTop
        (𝓝 ((μ : Measure Bool).real {true})) := by
      refine (hfreq.comp ht_idx).congr fun m ↦ ?_
      have hpos : 1 ≤ 2 ^ (2 * m + d) := Nat.one_le_two_pow
      have hden : (2 : ℝ) ^ (2 * m + d) ≠ 0 := by positivity
      simp only [Function.comp_apply, Nat.sub_add_cancel hpos, Set.mem_singleton_iff]
      rw [show ((2 ^ (2 * m + d) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (2 * m + d) by
        exact_mod_cast Nat.sub_add_cancel hpos]
      field_simp [hden]; linarith [hc m]
    exact tendsto_nhds_unique (by simpa using tendsto_const_nhds.sub h0) hlim
  have h1 := hsub 1 (2 / 3) fun m ↦ by
    have : (3 : ℝ) * (((Finset.range (2 ^ (2 * m + 1))).filter
        fun i ↦ oscillatingBool i = true).card : ℝ) + 1 = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast (card_oscillatingBool m).left
    linarith
  have h2 := hsub 2 (1 / 3) fun m ↦ by
    have : (3 : ℝ) * (((Finset.range (2 ^ (2 * m + 2))).filter
        fun i ↦ oscillatingBool i = true).card : ℝ) + 1 = (2 : ℝ) ^ (2 * m + 2) := by
      exact_mod_cast (card_oscillatingBool m).right
    linarith
  linarith

-- Alternating `Bool` sequence: equidistributed for uniform `Bool`, not totally equidistributed.
example :
    AsympEquidistributed (fun n : ℕ ↦ decide (n % 2 = 1))
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)).toProbabilityMeasure ∧
    ∀ μ : ProbabilityMeasure Bool,
      ¬ TotallyAsympEquidistributed (fun n : ℕ ↦ decide (n % 2 = 1)) μ := by
  have hper : Function.Periodic (fun n : ℕ ↦ decide (n % 2 = 1)) 2 := fun _ ↦ by simp
  refine ⟨?_, fun μ ↦ not_totallyAsympEquidistributed_of_periodic two_pos hper
    (r₁ := 0) (r₂ := 1) (by decide) μ⟩
  let e : Fin 2 ≃ Bool :=
    ⟨fun i ↦ decide ((i : ℕ) % 2 = 1), fun b ↦ if b then 1 else 0, by decide, by decide⟩
  have hEq : Probability.empiricalMeasureOfFintype (fun i : Fin 2 ↦ decide ((i : ℕ) % 2 = 1)) =
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)).toProbabilityMeasure := by
    rw [show (fun i : Fin 2 ↦ decide ((i : ℕ) % 2 = 1)) = id ∘ e from rfl,
      Probability.empiricalMeasureOfFintype_comp_equiv]
    exact ProbabilityMeasure.toMeasure_injective <| by
      rw [Probability.empiricalMeasureOfFintype_eq_map_uniformOn, Measure.map_id,
        Measure.coe_toProbabilityMeasure]
  rw [← hEq]; exact asympEquidistributed_of_periodic hper

private theorem half_ne_zero_unitAddCircle : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun h ↦ by
  have h0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)).1 h
  norm_num at h0

-- `n ↦ n • (1 / 2)` in `UnitAddCircle`: equidistributed for `(δ₀ + δ_{1/2})/2`, not total.
example :
    AsympEquidistributed (fun n : ℕ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle))
      (Probability.empiricalMeasureOfFintype
        (fun i : Fin 2 ↦ (i : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle))) ∧
    ∀ μ : ProbabilityMeasure UnitAddCircle,
      ¬ TotallyAsympEquidistributed (fun n : ℕ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle)) μ := by
  have htwo : (2 : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num [AddCircle.coe_period]
  have hper : Function.Periodic (fun n : ℕ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle)) 2 := fun _ ↦ by
    dsimp only; rw [add_nsmul, htwo, add_zero]
  have hne : (0 : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle) ≠ (1 : ℕ) • ((1 / 2 : ℝ) : UnitAddCircle) := by
    simpa only [zero_nsmul, one_nsmul] using half_ne_zero_unitAddCircle.symm
  exact ⟨asympEquidistributed_of_periodic hper,
    fun μ ↦ not_totallyAsympEquidistributed_of_periodic two_pos hper hne μ⟩

-- Two-sided split sequence: symmetric averages converge, yet `AsympEquidistributedInt` fails.
example :
    let x : ℤ → UnitAddCircle := fun n ↦ if 0 ≤ n then 0 else ((1 / 2 : ℝ) : UnitAddCircle)
    (∀ f : UnitAddCircle → ℝ,
      Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (x n)) atTop
        (𝓝 ((f 0 + f ((1 / 2 : ℝ) : UnitAddCircle)) / 2))) ∧
    (∀ μ : ProbabilityMeasure UnitAddCircle, ¬ AsympEquidistributedInt x μ) := by
  intro x
  refine ⟨fun f ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hsum (N : ℕ) : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (x n) =
        ((N + 1 : ℕ) : ℝ) * f 0 + (N : ℝ) * f ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        ← Finset.Ico_union_Ico_eq_Ico (b := (0 : ℤ)) (by omega) (by omega),
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.sum_congr (s₁ := Finset.Ico (-(N : ℤ)) 0) rfl
          (g := fun _ ↦ f ((1 / 2 : ℝ) : UnitAddCircle)) fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn; dsimp only [x]; rw [ite_eq_right (by omega)],
        Finset.sum_congr (s₁ := Finset.Ico (0 : ℤ) ((N : ℤ) + 1)) rfl
          (g := fun _ ↦ f 0) fun n hn ↦ by
            simp only [Finset.mem_Ico] at hn; dsimp only [x]; rw [ite_eq_left hn.left]]
      simp [Int.card_Ico, add_comm]
    have h0 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun N : ℕ ↦ (f 0 + f ((1 / 2 : ℝ) : UnitAddCircle)) / 2 +
        ((f 0 - f ((1 / 2 : ℝ) : UnitAddCircle)) / 2) * (2 * (N : ℝ) + 1)⁻¹)
        atTop (𝓝 ((f 0 + f ((1 / 2 : ℝ) : UnitAddCircle)) / 2)) := by
      simpa using tendsto_const_nhds.add (h0.const_mul _)
    refine hlim.congr fun N ↦ ?_
    rw [hsum N]; have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hden]; ring
  · have hpos : (fun n : ℕ ↦ x ((n : ℤ) + 1)) = fun _ ↦ 0 :=
      funext fun _ ↦ by dsimp only [x]; rw [ite_eq_left (by omega)]
    have hneg : (fun n : ℕ ↦ x (-((n : ℤ) + 1))) = fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle) :=
      funext fun _ ↦ by dsimp only [x]; rw [ite_eq_right (by omega)]
    have h1 : μ = diracProba 0 := by
      have := hμ.left; rwa [hpos, asympEquidistributed_const_iff] at this
    have h2 : μ = diracProba ((1 / 2 : ℝ) : UnitAddCircle) := by
      have := hμ.right; rwa [hneg, asympEquidistributed_const_iff] at this
    exact half_ne_zero_unitAddCircle (injective_diracProba (h2.symm.trans h1))

-- Sharpness of `T2Space (ProbabilityMeasure X)` and `HasOuterApproxClosed X` on Sierpiński `Prop`.
example :
    let : MeasurableSpace Prop := ⊤
    let : OpensMeasurableSpace Prop := ⟨fun _ _ ↦ trivial⟩
    AsympEquidistributed (fun _ : ℕ ↦ False) (diracProba True) ∧
    diracProba True ≠ diracProba False ∧ IsOpen ({True} : Set Prop) ∧
    (diracProba True : Measure Prop) (frontier ({True} : Set Prop)) = 0 ∧
    (diracProba True : Measure Prop).IsOpenPosMeasure ∧ ¬ DenseRange (fun _ : ℕ ↦ False) := by
  let : MeasurableSpace Prop := ⊤
  let : OpensMeasurableSpace Prop := ⟨fun _ _ ↦ trivial⟩
  have hconst_cont (f : Prop → ℝ) (hf : Continuous f) : f False = f True :=
    tendsto_nhds_unique ((hf.continuousAt (x := False)).mono_left (by simp))
      (tendsto_pure_nhds f True)
  have hequi : AsympEquidistributed (fun _ : ℕ ↦ False) (diracProba True) := by
    rw [asympEquidistributed_iff_integral_tendsto]
    intro f
    have hint : ∫ y, f y ∂(diracProba True : Measure Prop) =
        ∫ y, f y ∂(diracProba False : Measure Prop) := by
      simp [integral_dirac' f _ f.continuous.stronglyMeasurable, hconst_cont f f.continuous]
    rw [hint]
    exact (asympEquidistributed_iff_integral_tendsto _ _).1 (asympEquidistributed_const False) f
  have hfr_true : frontier ({True} : Set Prop) = {False} := by
    have hcl : closure ({True} : Set Prop) = Set.univ := Set.eq_univ_of_forall fun p ↦ by
      by_cases hp : p
      · exact subset_closure (by simp [hp])
      · exact eq_false hp ▸ mem_closure_iff_nhds.2 fun t ht ↦
          ⟨True, by simp [Filter.mem_top.1 (nhds_false ▸ ht)]⟩
    rw [frontier, hcl, isOpen_singleton_true.interior_eq]; ext p; by_cases hp : p <;> simp [hp]
  have hopen_pos : (diracProba True : Measure Prop).IsOpenPosMeasure := ⟨fun U hU ⟨p, hp⟩ ↦ by
    have htrue : True ∈ U := by
      by_cases h : p
      · exact eq_true h ▸ hp
      · exact (Filter.mem_top.1 (nhds_false ▸ hU.mem_nhds (eq_false h ▸ hp))).symm ▸ trivial
    simp [htrue]⟩
  exact ⟨hequi, injective_diracProba.ne true_ne_false, isOpen_singleton_true, by simp [hfr_true],
    hopen_pos, fun hd ↦ by
      obtain ⟨_, hyU, ⟨_, rfl⟩⟩ := hd.inter_open_nonempty {True} isOpen_singleton_true ⟨True, rfl⟩
      exact absurd (Set.mem_singleton_iff.1 hyU) false_ne_true⟩

-- Sharpness of null frontier (`tendsto_frequency`), openness, and continuity (`comp`).
example :
    let x : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
    let f : ℝ → ℝ := ({0} : Set ℝ).indicator 1
    AsympEquidistributed x (diracProba 0) ∧
    (diracProba (0 : ℝ) : Measure ℝ).real (Set.Iic 0) = 1 ∧
    (∀ n : ℕ, (((Finset.range (n + 1)).filter fun i ↦ x i ∈ Set.Iic (0 : ℝ)).card : ℝ) /
      (n + 1 : ℝ) = 0) ∧
    Measurable f ∧ ¬ AsympEquidistributed (f ∘ x) ((diracProba 0).map f) := by
  intro x f
  have ht : Tendsto x atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hm : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  have hcomp : f ∘ x = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    have hpos : (0 : ℝ) < x n := by dsimp [x]; positivity
    simp [f, hpos.ne']
  have hmap : (diracProba (0 : ℝ)).map f = diracProba (1 : ℝ) := by
    rw [ProbabilityMeasure.map_diracProba hm]; simp [f]
  refine ⟨asympEquidistributed_diracProba_of_tendsto ht,
    by rw [measureReal_def, diracProba_toMeasure_apply' _ measurableSet_Iic]; simp,
    fun n ↦ ?_, hm, fun h ↦ ?_⟩
  · have hemp : ((Finset.range (n + 1)).filter fun i ↦ x i ∈ Set.Iic (0 : ℝ)) = ∅ :=
      Finset.filter_false_of_mem fun _ _ ↦ by dsimp [x]; simp only [Set.mem_Iic, not_le]; positivity
    rw [hemp]; simp
  · rw [hcomp, hmap, asympEquidistributed_const_iff] at h
    exact one_ne_zero (injective_diracProba h)

end Examples

end TauCeti
