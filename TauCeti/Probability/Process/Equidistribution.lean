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
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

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
* **Basics and invariance:** `empiricalMeasure_const`, `asympEquidistributed_const`,
  `asympEquidistributed_const_iff`, `AsympEquidistributed.unique`,
  `asympEquidistributed_of_subsingleton`, `asympEquidistributed_diracProba_of_tendsto`,
  `AsympEquidistributed.comp`, `asympEquidistributed_congr_of_eventuallyEq`,
  `AsympEquidistributed.congr_of_eventuallyEq`, `asympEquidistributed_update`,
  `asympEquidistributed_comp_add_iff`, `asympEquidistributed_of_periodic`.
* **Portmanteau frequencies and density:** `AsympEquidistributed.tendsto_frequency` (without
  assuming measurability of `E`), `eventually_frequency_gt_of_lt`, `eventually_frequency_ge`,
  `denseRange`.
* **Progressions and two-sided indexing:** `TotallyAsympEquidistributed.asympEquidistributed`,
  `TotallyAsympEquidistributed.comp_affine`, `totallyAsympEquidistributed_comp_add_iff`,
  `totallyAsympEquidistributed_congr_of_eventuallyEq`, `totallyAsympEquidistributed_const_iff`,
  `not_totallyAsympEquidistributed_of_periodic`, `AsympEquidistributedInt.natCast`,
  `asympEquidistributedInt_update_zero`, `asympEquidistributedInt_comp_add_iff`,
  `TotallyAsympEquidistributedInt.asympEquidistributedInt`, `comp_zmul_add`,
  `totallyAsympEquidistributed_natCast`, `totallyAsympEquidistributedInt_iff`.

## References

* T. Tao, *Higher Order Fourier Analysis*, GSM 142, AMS, 2012, Section 1.1.1.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti

private theorem tendsto_const_div_add_one (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at h
  exact h.congr fun n ↦ by rw [mul_one_div, Nat.cast_add_one]

private theorem abs_sub_le_two_mul_norm {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ) (a b : X) :
    |f a - f b| ≤ 2 * ‖f‖ := by
  calc |f a - f b| ≤ |f a| + |f b| := abs_sub (f a) (f b)
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm a) (f.norm_coe_le_norm b)
    _ = 2 * ‖f‖ := by ring

private theorem abs_average_sub_average_of_forall_ge {X : Type*} [TopologicalSpace X]
    {x y : ℕ → X} {N : ℕ} (hxy : ∀ i ≥ N, x i = y i) (f : X →ᵇ ℝ) (n : ℕ) :
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (y i)| ≤
        (2 * (N : ℝ) * ‖f‖) / (n + 1 : ℕ) := by
  have hsub : ∑ i ∈ Finset.range (n + 1), (f (x i) - f (y i)) =
      ∑ i ∈ Finset.range (min (n + 1) N), (f (x i) - f (y i)) :=
    (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi hni ↦ by
      rw [Finset.mem_range] at hi hni; simp [hxy i (by omega)]).symm
  have hsum : |∑ i ∈ Finset.range (n + 1), (f (x i) - f (y i))| ≤ 2 * (N : ℝ) * ‖f‖ := by
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ abs_sub_le_two_mul_norm f (x i) (y i)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, mul_assoc]
    have hle : ((min (n + 1) N : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_right (n + 1) N
    nlinarith [norm_nonneg f]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem abs_average_shift_sub_average {X : Type*} [TopologicalSpace X]
    (x : ℕ → X) (m : ℕ) (f : X →ᵇ ℝ) (n : ℕ) :
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x (i + m)) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i)| ≤
        (2 * (m : ℝ) * ‖f‖) / (n + 1 : ℕ) := by
  have h1 : ∑ i ∈ Finset.range m, f (x i) + ∑ i ∈ Finset.range (n + 1), f (x (i + m)) =
      ∑ i ∈ Finset.range (m + (n + 1)), f (x i) := by
    rw [Finset.sum_range_add (fun i ↦ f (x i)) m (n + 1)]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
  have h2 : ∑ i ∈ Finset.range (n + 1), f (x i) + ∑ i ∈ Finset.range m, f (x (n + 1 + i)) =
      ∑ i ∈ Finset.range (m + (n + 1)), f (x i) := by
    rw [add_comm m (n + 1), Finset.sum_range_add (fun i ↦ f (x i)) (n + 1) m]
  have hdiff : ∑ i ∈ Finset.range (n + 1), f (x (i + m)) - ∑ i ∈ Finset.range (n + 1), f (x i) =
      ∑ i ∈ Finset.range m, (f (x (n + 1 + i)) - f (x i)) := by
    rw [Finset.sum_sub_distrib]; linarith
  have hbound : |∑ i ∈ Finset.range m, (f (x (n + 1 + i)) - f (x i))| ≤ 2 * (m : ℝ) * ‖f‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ abs_sub_le_two_mul_norm f (x (n + 1 + i)) (x i)).trans
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; rfl)
  rw [← mul_sub, hdiff, abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

private theorem sum_range_periodic {X : Type*} {x : ℕ → X} {q : ℕ} (hper : Function.Periodic x q)
    (g : X → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, g (x i) =
      ((m / q : ℕ) : ℝ) * ∑ j ∈ Finset.range q, g (x j) +
        ∑ j ∈ Finset.range (m % q), g (x j) := by
  have hshift (k j : ℕ) : x (q * k + j) = x j := by
    rw [show q * k + j = j + k * q by ring]; simpa only [Nat.cast_id] using hper.nat_mul k j
  have hmul (k : ℕ) : ∑ i ∈ Finset.range (q * k), g (x i) =
      (k : ℝ) * ∑ j ∈ Finset.range q, g (x j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_add_one, add_mul, one_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hshift]
  conv_lhs => rw [← Nat.div_add_mod m q]
  rw [Finset.sum_range_add, hmul]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hshift]

private theorem abs_average_periodic_sub_le {X : Type*} [TopologicalSpace X] {x : ℕ → X} {q : ℕ}
    [NeZero q] (hper : Function.Periodic x q) (f : X →ᵇ ℝ) (n : ℕ) :
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j)| ≤ (2 * (q : ℝ) * ‖f‖) / ((n + 1 : ℕ) : ℝ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr_le : (((n + 1) % q : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (Nat.mod_lt (n + 1) (NeZero.pos q)).le
  have hqr : (q : ℝ) * (((n + 1) / q : ℕ) : ℝ) + (((n + 1) % q : ℕ) : ℝ) = (n + 1 : ℕ) := by
    exact_mod_cast Nat.div_add_mod (n + 1) q
  have hEq : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j) =
      ((∑ j ∈ Finset.range ((n + 1) % q), f (x j)) -
        (((n + 1) % q : ℕ) : ℝ) * ((q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j))) /
          ((n + 1 : ℕ) : ℝ) := by
    rw [sum_range_periodic hper]; field_simp [hq.ne']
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

private theorem measure_interior_eq_and_closure_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {E : Set X} (hE : μ (frontier E) = 0) :
    μ (interior E) = μ E ∧ μ (closure E) = μ E := by
  have hsub : closure E ⊆ interior E ∪ frontier E := fun y hy ↦ by
    by_cases h : y ∈ interior E
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hle : μ (closure E) ≤ μ (interior E) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hE]))
  exact ⟨le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans hle),
    le_antisymm (hle.trans (measure_mono interior_subset)) (measure_mono subset_closure)⟩

/-! ### Definition, integral characterizations, and basic properties -/

section Basic

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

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
  have hEq : (fun n : ℕ ↦ ∫ y, f y ∂(Probability.empiricalMeasure x n : Measure X)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : 𝕜)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) :=
    funext fun n ↦ by
      rw [Probability.integral_empiricalMeasure f.continuous.stronglyMeasurable,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  rw [hEq]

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

/-- The empirical measure of a constant sequence is the Dirac probability mass at that point. -/
@[simp]
theorem empiricalMeasure_const {α : Type*} [MeasurableSpace α] (p : α) (n : ℕ) :
    Probability.empiricalMeasure (fun _ : ℕ ↦ p) n = diracProba p := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [Probability.empiricalMeasure_toMeasure, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.mul_inv_cancel (by positivity) (by simp), one_smul]; rfl

/-- Every constant sequence is asymptotically equidistributed for the Dirac mass at its value. -/
theorem asympEquidistributed_const (p : X) :
    AsympEquidistributed (fun _ : ℕ ↦ p) (diracProba p) :=
  tendsto_const_nhds.congr fun n ↦ (empiricalMeasure_const p n).symm

/-- When `ProbabilityMeasure X` is Hausdorff (e.g. under `HasOuterApproxClosed X` and
`BorelSpace X`), a sequence is asymptotically equidistributed for at most one measure. -/
theorem AsympEquidistributed.unique [T2Space (ProbabilityMeasure X)] {x : ℕ → X}
    {μ ν : ProbabilityMeasure X} (hμ : AsympEquidistributed x μ)
    (hν : AsympEquidistributed x ν) : μ = ν :=
  tendsto_nhds_unique hμ hν

/-- Under `T2Space (ProbabilityMeasure X)` (e.g. `HasOuterApproxClosed X` and `BorelSpace X`),
the constant sequence at `p` is equidistributed for `μ` iff `μ = diracProba p`. -/
theorem asympEquidistributed_const_iff [T2Space (ProbabilityMeasure X)] (p : X)
    (μ : ProbabilityMeasure X) : AsympEquidistributed (fun _ : ℕ ↦ p) μ ↔ μ = diracProba p :=
  ⟨fun h ↦ h.unique (asympEquidistributed_const p), fun h ↦ h ▸ asympEquidistributed_const p⟩

/-- On a subsingleton space, every sequence is asymptotically equidistributed for every law. -/
theorem asympEquidistributed_of_subsingleton [Subsingleton X] (x : ℕ → X)
    (μ : ProbabilityMeasure X) : AsympEquidistributed x μ := by
  have hμ : μ = diracProba (x 0) := ProbabilityMeasure.toMeasure_injective <| by
    ext s _
    by_cases h0 : x 0 ∈ s
    · simp [Set.eq_univ_of_forall fun y ↦ Subsingleton.elim (x 0) y ▸ h0]
    · simp [Set.eq_empty_of_forall_notMem fun y hy ↦ h0 (Subsingleton.elim y (x 0) ▸ hy)]
  rw [show x = fun _ ↦ x 0 from funext fun n ↦ Subsingleton.elim (x n) (x 0), hμ]
  exact asympEquidistributed_const (x 0)

/-- Any sequence converging to `p` is asymptotically equidistributed for `diracProba p`. -/
theorem asympEquidistributed_diracProba_of_tendsto {x : ℕ → X} {p : X}
    (hx : Tendsto x atTop (𝓝 p)) : AsympEquidistributed x (diracProba p) := by
  rw [asympEquidistributed_iff_integral_tendsto]; intro f
  have hint : ∫ y, f y ∂(diracProba p : Measure X) = f p :=
    integral_dirac' f p f.continuous.stronglyMeasurable
  rw [hint]
  simpa only [Function.comp_def] using
    ((f.continuous.tendsto p).comp hx).cesaro.comp (tendsto_add_atTop_nat 1)

/-- Continuous measurable pushforwards preserve asymptotic equidistribution. -/
theorem AsympEquidistributed.comp [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributed x μ) {f : X → Y} (hf : Continuous f) (hm : Measurable f) :
    AsympEquidistributed (f ∘ x) (μ.map f) :=
  (((ProbabilityMeasure.continuous_map_of_measurable hf hm).tendsto μ).comp hx).congr fun n ↦
    Probability.map_empiricalMeasure hm x n

/-! ### Invariance under finite modifications, shifts, and periodicity -/

/-- Sequences agreeing for all sufficiently large indices have the same equidistribution limits. -/
theorem asympEquidistributed_congr_of_eventuallyEq {x y : ℕ → X} (hxy : x =ᶠ[atTop] y)
    (μ : ProbabilityMeasure X) : AsympEquidistributed x μ ↔ AsympEquidistributed y μ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxy
  simp only [asympEquidistributed_iff_integral_tendsto]
  refine forall_congr' fun f ↦ ?_
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (y i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      simpa [Real.norm_eq_abs] using abs_average_sub_average_of_forall_ge hN f n)
      (tendsto_const_div_add_one (2 * (N : ℝ) * ‖f‖))
  exact ⟨fun hx ↦ by simpa using hx.sub hdiff, fun hy ↦ by simpa using hy.add hdiff⟩

/-- Dot-notation form of `asympEquidistributed_congr_of_eventuallyEq`. -/
theorem AsympEquidistributed.congr_of_eventuallyEq {x y : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : AsympEquidistributed x μ) (hxy : x =ᶠ[atTop] y) : AsympEquidistributed y μ :=
  (asympEquidistributed_congr_of_eventuallyEq hxy μ).1 hx

/-- Modifying a single entry of a sequence does not change asymptotic equidistribution. -/
theorem asympEquidistributed_update (x : ℕ → X) (k : ℕ) (a : X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (Function.update x k a) μ ↔ AsympEquidistributed x μ :=
  asympEquidistributed_congr_of_eventuallyEq
    (eventually_atTop.2 ⟨k + 1, fun n hn ↦ Function.update_of_ne (by omega : n ≠ k) a x⟩) μ

/-- Shifting the index of a sequence by `m` does not change asymptotic equidistribution. -/
theorem asympEquidistributed_comp_add_iff (x : ℕ → X) (m : ℕ) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (fun n ↦ x (n + m)) μ ↔ AsympEquidistributed x μ := by
  simp only [asympEquidistributed_iff_integral_tendsto]
  refine forall_congr' fun f ↦ ?_
  have hdiff : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x (i + m)) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      simpa [Real.norm_eq_abs] using abs_average_shift_sub_average x m f n)
      (tendsto_const_div_add_one (2 * (m : ℝ) * ‖f‖))
  exact ⟨fun h ↦ by simpa using h.sub hdiff, fun h ↦ by simpa using h.add hdiff⟩

/-- Shifting a sequence by `1` preserves asymptotic equidistribution. -/
theorem asympEquidistributed_comp_succ_iff (x : ℕ → X) (μ : ProbabilityMeasure X) :
    AsympEquidistributed (fun n ↦ x (n + 1)) μ ↔ AsympEquidistributed x μ :=
  asympEquidistributed_comp_add_iff x 1 μ

/-- Every periodic sequence of positive period `q` is asymptotically equidistributed for the
empirical probability measure of one period. -/
theorem asympEquidistributed_of_periodic {x : ℕ → X} {q : ℕ} [NeZero q]
    (hper : Function.Periodic x q) :
    AsympEquidistributed x (Probability.empiricalMeasureOfFintype (fun i : Fin q ↦ x i)) := by
  rw [asympEquidistributed_iff_integral_tendsto]; intro f
  have hint : ∫ y, f y ∂(Probability.empiricalMeasureOfFintype (fun i : Fin q ↦ x i) :
      Measure X) = (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q, f (x j) := by
    rw [Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i ↦ f (x i)) q]
  rw [hint, ← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm
    (fun n ↦ by simpa [Real.norm_eq_abs] using abs_average_periodic_sub_le hper f n)
    (tendsto_const_div_add_one (2 * (q : ℝ) * ‖f‖))

/-! ### Visiting frequencies, Portmanteau bounds, and dense range -/

/-- **Portmanteau frequency limit.** If `x` is asymptotically equidistributed for `μ` and `E` has
`μ`-null frontier, then `#{i < n + 1 : x i ∈ E} / (n + 1) → μ.real E`. No measurability
assumption on `E` is needed. -/
theorem AsympEquidistributed.tendsto_frequency [HasOuterApproxClosed X] {x : ℕ → X}
    {μ : ProbabilityMeasure X} (hx : AsympEquidistributed x μ) {E : Set X}
    [DecidablePred (· ∈ E)] (hE : (μ : Measure X) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦
        (((Finset.range (n + 1)).filter fun i ↦ x i ∈ E).card : ℝ) / (n + 1 : ℝ))
      atTop (𝓝 ((μ : Measure X).real E)) := by
  classical
  have hlim (S : Set X) (hSm : MeasurableSet S) (hfr : frontier S ⊆ frontier E)
      (hμS : (μ : Measure X) S = (μ : Measure X) E) :
      Tendsto (fun n : ℕ ↦ (((Finset.range (n + 1)).filter fun i ↦ x i ∈ S).card : ℝ) /
        (n + 1 : ℝ)) atTop (𝓝 ((μ : Measure X).real E)) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) S)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hx
        (measure_mono_null hfr hE))
    simpa only [Function.comp_def, ← measureReal_def, hμS,
      Probability.empiricalMeasure_real_apply_eq_card_filter hSm] using h
  obtain ⟨hint_eq, hcl_eq⟩ := measure_interior_eq_and_closure_eq hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlim (interior E) isOpen_interior.measurableSet (fun _ hy ↦ by
      rw [frontier, interior_interior] at hy
      exact ⟨closure_mono interior_subset hy.left, hy.right⟩) hint_eq)
    (hlim (closure E) isClosed_closure.measurableSet (fun _ hy ↦ by
      rw [frontier, closure_closure] at hy
      exact ⟨hy.left, fun h ↦ hy.right (interior_mono subset_closure h)⟩) hcl_eq)
    (fun _ ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 <| Finset.card_le_card fun _ hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.left, interior_subset hi.right⟩)
      (by positivity))
    (fun _ ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 <| Finset.card_le_card fun _ hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.left, subset_closure hi.right⟩)
      (by positivity))

/-- For open `U` and `c < μ.real U`, visiting frequencies of `U` eventually exceed `c`. -/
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

/-- Positive lower density of visits to an open set of positive `μ`-measure. -/
theorem AsympEquidistributed.eventually_frequency_ge [HasOuterApproxClosed X] {x : ℕ → X}
    {μ : ProbabilityMeasure X} (hx : AsympEquidistributed x μ) {U : Set X}
    [DecidablePred (· ∈ U)] (hU : IsOpen U) (hμU : 0 < (μ : Measure X) U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (((Finset.range (n + 1)).filter fun i ↦ x i ∈ U).card : ℝ) / (n + 1 : ℝ) := by
  have hpos : 0 < (μ : Measure X).real U := ENNReal.toReal_pos hμU.ne' (measure_ne_top _ _)
  exact ⟨(μ : Measure X).real U / 2, half_pos hpos,
    (hx.eventually_frequency_gt_of_lt hU (half_lt_self hpos)).mono fun _ h ↦ h.le⟩

/-- If `μ` charges every nonempty open set and `x` is equidistributed for `μ`, then `x` has dense
range. -/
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

/-- Passing to any positive-step arithmetic progression preserves total equidistribution. -/
theorem TotallyAsympEquidistributed.comp_affine {x : ℕ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributed x μ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    TotallyAsympEquidistributed (fun n ↦ x (q * n + r)) μ := by
  intro q' r' hq'
  rw [show (fun n ↦ x (q * (q' * n + r') + r)) = fun n ↦ x ((q * q') * n + (q * r' + r)) from
    funext fun _ ↦ by ring_nf]
  exact hx (q * q') (q * r' + r) (Nat.mul_pos hq hq')

/-- Shifting a sequence by `m` preserves total asymptotic equidistribution. -/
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

/-- Every constant sequence is totally asymptotically equidistributed for its Dirac mass. -/
theorem totallyAsympEquidistributed_const (p : X) :
    TotallyAsympEquidistributed (fun _ : ℕ ↦ p) (diracProba p) :=
  fun _ _ _ ↦ asympEquidistributed_const p

/-- Under `T2Space (ProbabilityMeasure X)`, a constant sequence is totally equidistributed for `μ`
iff `μ = diracProba p`. -/
theorem totallyAsympEquidistributed_const_iff [T2Space (ProbabilityMeasure X)] (p : X)
    (μ : ProbabilityMeasure X) :
    TotallyAsympEquidistributed (fun _ : ℕ ↦ p) μ ↔ μ = diracProba p :=
  ⟨fun h ↦ h.asympEquidistributed.unique (asympEquidistributed_const p),
    fun h ↦ h ▸ totallyAsympEquidistributed_const p⟩

/-- A non-constant periodic sequence is never totally asymptotically equidistributed when
`ProbabilityMeasure X` is Hausdorff and `MeasurableSpace.SeparatesPoints X` holds. -/
theorem not_totallyAsympEquidistributed_of_periodic [T2Space (ProbabilityMeasure X)]
    [MeasurableSpace.SeparatesPoints X] {x : ℕ → X} {q : ℕ} (hq : 0 < q)
    (hper : Function.Periodic x q) {r₁ r₂ : ℕ} (hne : x r₁ ≠ x r₂)
    (μ : ProbabilityMeasure X) : ¬ TotallyAsympEquidistributed x μ := by
  intro htot
  have hc (r : ℕ) : (fun n : ℕ ↦ x (q * n + r)) = fun _ ↦ x r := funext fun n ↦ by
    rw [show q * n + r = r + n * q by ring]; simpa only [Nat.cast_id] using hper.nat_mul n r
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

/-- Changing `x 0` has no effect on two-sided asymptotic equidistribution. -/
theorem asympEquidistributedInt_update_zero (x : ℤ → X) (a : X) (μ : ProbabilityMeasure X) :
    AsympEquidistributedInt (Function.update x 0 a) μ ↔ AsympEquidistributedInt x μ := by
  have hpos : (fun n : ℕ ↦ Function.update x 0 a ((n : ℤ) + 1)) =
      fun n : ℕ ↦ x ((n : ℤ) + 1) := funext fun _ ↦ Function.update_of_ne (by omega) a x
  have hneg : (fun n : ℕ ↦ Function.update x 0 a (-((n : ℤ) + 1))) =
      fun n : ℕ ↦ x (-((n : ℤ) + 1)) := funext fun _ ↦ Function.update_of_ne (by omega) a x
  rw [AsympEquidistributedInt, AsympEquidistributedInt, hpos, hneg]

/-- Reversing the sign of the integer index preserves two-sided asymptotic equidistribution. -/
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

/-- Total two-sided equidistribution yields two-sided equidistribution along every nonzero
integer step `q ≠ 0` and integer shift `r`. -/
theorem TotallyAsympEquidistributedInt.comp_zmul_add {x : ℤ → X} {μ : ProbabilityMeasure X}
    (hx : TotallyAsympEquidistributedInt x μ) {q : ℤ} (hq : q ≠ 0) (r : ℤ) :
    AsympEquidistributedInt (fun n : ℤ ↦ x (q * n + r)) μ := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [← asympEquidistributedInt_comp_neg_iff,
      show (fun n : ℤ ↦ x (q * -n + r)) = fun n : ℤ ↦ x (((-q).toNat : ℤ) * n + r) from
        funext fun _ ↦ by rw [Int.toNat_of_nonneg (by omega)]; ring_nf]
    exact hx (-q).toNat (by omega) r
  · rw [show (fun n : ℤ ↦ x (q * n + r)) = fun n : ℤ ↦ x ((q.toNat : ℤ) * n + r) from
      funext fun _ ↦ by rw [Int.toNat_of_nonneg (by omega)]]
    exact hx q.toNat (by omega) r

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

private theorem card_oscillatingBool_split {a b : ℕ} (hab : a ≤ b) :
    ((Finset.range b).filter fun i ↦ oscillatingBool i = true).card =
      ((Finset.range a).filter fun i ↦ oscillatingBool i = true).card +
        ((Finset.Ico a b).filter fun i ↦ oscillatingBool i = true).card := by
  have hu : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range a) (Finset.Ico a b) := Finset.disjoint_left.2 fun _ h1 h2 ↦
    by rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private theorem card_oscillatingBool (m : ℕ) :
    3 * ((Finset.range (2 ^ (2 * m + 1))).filter fun i ↦ oscillatingBool i = true).card + 1 =
      2 * 2 ^ (2 * m + 1) ∧
    3 * ((Finset.range (2 ^ (2 * m + 2))).filter fun i ↦ oscillatingBool i = true).card + 1 =
      2 ^ (2 * m + 2) := by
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
      rw [card_oscillatingBool_split (Nat.pow_le_pow_right two_pos (by omega : 2 * k + 2 ≤ _)),
        card_oscillatingBool_split (Nat.pow_le_pow_right two_pos (by omega : 2 * k + 1 ≤ _)),
        ht, hf k, Finset.card_empty, add_zero, Nat.card_Ico]
      have : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by ring
      have : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega
  refine ⟨hodd m, ?_⟩
  rw [card_oscillatingBool_split (Nat.pow_le_pow_right two_pos (by omega : 2 * m + 1 ≤ _)), hf m,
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
  have hEq : Probability.empiricalMeasureOfFintype (fun i : Fin 2 ↦ decide ((i : ℕ) % 2 = 1)) =
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective; ext s hs
    rw [Probability.empiricalMeasureOfFintype_apply hs, Measure.coe_toProbabilityMeasure,
      ProbabilityTheory.uniformOn_univ, ENNReal.div_eq_inv_mul, Measure.count_apply hs,
      Fintype.card_fin, Fin.sum_univ_two, Fintype.card_bool]
    by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
    · simp [show s = {false, true} from Set.ext fun b ↦ by cases b <;> simp [h0, h1],
        Set.encard_pair Bool.false_ne_true, one_add_one_eq_two]
    · simp [show s = {false} from Set.ext fun b ↦ by cases b <;> simp [h0, h1]]
    · simp [show s = {true} from Set.ext fun b ↦ by cases b <;> simp [h0, h1]]
    · simp [show s = ∅ from Set.eq_empty_of_forall_notMem fun b hb ↦ by cases b <;> contradiction]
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

private theorem sum_Icc_split_unitAddCircle (f : UnitAddCircle → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      f (if 0 ≤ n then (0 : UnitAddCircle) else ((1 / 2 : ℝ) : UnitAddCircle)) =
      ((N + 1 : ℕ) : ℝ) * f 0 + (N : ℝ) * f ((1 / 2 : ℝ) : UnitAddCircle) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((N + 1 : ℕ) : ℤ)),
      ite_eq_left (by omega : (0 : ℤ) ≤ ((N + 1 : ℕ) : ℤ))]
    push_cast; ring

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
  · have h0 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun N : ℕ ↦ (f 0 + f ((1 / 2 : ℝ) : UnitAddCircle)) / 2 +
        ((f 0 - f ((1 / 2 : ℝ) : UnitAddCircle)) / 2) * (2 * (N : ℝ) + 1)⁻¹)
        atTop (𝓝 ((f 0 + f ((1 / 2 : ℝ) : UnitAddCircle)) / 2)) := by
      simpa using tendsto_const_nhds.add (h0.const_mul _)
    refine hlim.congr fun N ↦ ?_
    rw [sum_Icc_split_unitAddCircle f N]; have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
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

@[instance_reducible]
private def sierpinskiTopology : TopologicalSpace Bool where
  IsOpen s := false ∈ s → true ∈ s
  isOpen_univ _ := trivial
  isOpen_inter _ _ hs ht h := ⟨hs h.left, ht h.right⟩
  isOpen_sUnion _ hS := fun ⟨t, htS, hft⟩ ↦ ⟨t, htS, hS t htS hft⟩

-- Sharpness of `T2Space (ProbabilityMeasure X)` and `HasOuterApproxClosed X` on Sierpiński `Bool`.
example :
    let : TopologicalSpace Bool := sierpinskiTopology
    let : MeasurableSpace Bool := ⊤
    let : OpensMeasurableSpace Bool := ⟨fun _ _ ↦ trivial⟩
    AsympEquidistributed (fun _ : ℕ ↦ false) (diracProba true) ∧
    diracProba true ≠ diracProba false ∧ IsOpen ({true} : Set Bool) ∧
    (diracProba true : Measure Bool) (frontier ({true} : Set Bool)) = 0 ∧
    (diracProba true : Measure Bool).IsOpenPosMeasure ∧ ¬ DenseRange (fun _ : ℕ ↦ false) := by
  let : TopologicalSpace Bool := sierpinskiTopology
  let : MeasurableSpace Bool := ⊤
  let : OpensMeasurableSpace Bool := ⟨fun _ _ ↦ trivial⟩
  have hconst_cont : ∀ f : Bool → ℝ, Continuous f → f false = f true := fun f hf ↦ by
    by_contra hne; exact ((isOpen_ne_fun continuous_id continuous_const).preimage hf) hne rfl
  have hequi : AsympEquidistributed (fun _ : ℕ ↦ false) (diracProba true) := by
    rw [asympEquidistributed_iff_integral_tendsto]; intro f
    have hint : ∫ y, f y ∂(diracProba true : Measure Bool) = f true :=
      integral_dirac' f true f.continuous.stronglyMeasurable
    have havg (n : ℕ) : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _i ∈ Finset.range (n + 1), f false = f true := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hconst_cont f f.continuous,
        inv_mul_cancel_left₀ (by positivity)]
    rw [hint]; simpa only [havg] using tendsto_const_nhds
  have hne_dirac : diracProba true ≠ diracProba false := fun h ↦ by
    have hval := congrArg (fun μ : ProbabilityMeasure Bool ↦ (μ : Measure Bool) {true}) h
    simp [diracProba_toMeasure_apply' _ (MeasurableSet.of_discrete : MeasurableSet _)] at hval
  have hopen_true : IsOpen ({true} : Set Bool) := fun h ↦ by cases h
  have hfr_true : frontier ({true} : Set Bool) = {false} := by
    have hcl : closure ({true} : Set Bool) = Set.univ := Set.eq_univ_of_forall fun b ↦
      mem_closure_iff.2 fun U hU hbU ↦ by
        cases b with | true => exact ⟨true, hbU, rfl⟩ | false => exact ⟨true, hU hbU, rfl⟩
    rw [frontier, hcl, hopen_true.interior_eq]; ext b; cases b <;> simp
  have hopen_pos : (diracProba true : Measure Bool).IsOpenPosMeasure := ⟨fun U hU ⟨b, hb⟩ ↦ by
    have htrue : true ∈ U := by cases b with | true => exact hb | false => exact hU hb
    rw [diracProba_toMeasure_apply' _ MeasurableSet.of_discrete]; simp [htrue]⟩
  exact ⟨hequi, hne_dirac, hopen_true,
    by rw [hfr_true, diracProba_toMeasure_apply' _ MeasurableSet.of_discrete]; simp,
    hopen_pos, fun hd ↦ by
      obtain ⟨_, hyU, ⟨_, rfl⟩⟩ := hd.inter_open_nonempty {true} hopen_true ⟨true, rfl⟩; cases hyU⟩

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
  have ht : Tendsto x atTop (𝓝 (0 : ℝ)) := by
    simpa only [x, one_div] using tendsto_const_div_add_one 1
  have hm : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  have hcomp : f ∘ x = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    have hpos : (0 : ℝ) < x n := by dsimp [x]; positivity
    simp [f, hpos.ne']
  have hmap : (diracProba (0 : ℝ)).map f = diracProba (1 : ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,
      show (diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac 0 from rfl, Measure.map_dirac' hm]
    simp [f]; rfl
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
