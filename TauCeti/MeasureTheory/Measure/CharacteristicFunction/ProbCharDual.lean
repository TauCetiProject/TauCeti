/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The characters `x ↦ exp (i L x)` of a normed space

For a continuous linear form `L` on a real normed space, Mathlib's
`BoundedContinuousFunction.probCharDual L` is the character `x ↦ exp (i L x)`, whose integral
against a measure is the characteristic function of the measure at `L`. This file gives its algebra
as a function of `x`: it has modulus `1`, it turns sums into products, and so it turns the increment
of a sequence into the product of the characters of its successive increments. A character of a
random variable is integrable for a finite measure.

If a process is continuous in probability along a compact set of times, then the characters of its
increments are close to `1` in `L¹`, uniformly over the pairs of nearby times in this set
(`IsCompact.exists_pos_integral_norm_probCharDual_sub_one_lt`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace BoundedContinuousFunction

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A character has modulus `1`. -/
@[simp] theorem norm_probCharDual_apply (L : StrongDual ℝ E) (x : E) : ‖probCharDual L x‖ = 1 := by
  rw [probCharDual_apply, Complex.norm_exp_ofReal_mul_I]

/-- A character takes the value `1` at `0`. -/
@[simp] theorem probCharDual_apply_zero (L : StrongDual ℝ E) : probCharDual L 0 = 1 := by
  simp [probCharDual_apply]

/-- A character turns sums into products. -/
theorem probCharDual_apply_add (L : StrongDual ℝ E) (x y : E) :
    probCharDual L (x + y) = probCharDual L x * probCharDual L y := by
  simp only [probCharDual_apply, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The values of a character are at distance at most `2` from `1`. -/
theorem norm_probCharDual_apply_sub_one_le (L : StrongDual ℝ E) (x : E) :
    ‖probCharDual L x - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_probCharDual_apply, norm_one]; norm_num)

/-- The distance between two values of a character is that between its value at the difference and
`1`. -/
theorem norm_probCharDual_apply_sub_apply (L : StrongDual ℝ E) (x y : E) :
    ‖probCharDual L y - probCharDual L x‖ = ‖probCharDual L (y - x) - 1‖ := by
  have h : probCharDual L y - probCharDual L x =
      probCharDual L x * (probCharDual L (y - x) - 1) := by
    rw [mul_sub, mul_one, ← probCharDual_apply_add, add_sub_cancel]
  rw [h, norm_mul, norm_probCharDual_apply, one_mul]

/-- The character of the increment of a sequence is the product of the characters of its successive
increments. -/
theorem prod_range_probCharDual_apply_sub (L : StrongDual ℝ E) (z : ℕ → E) (n : ℕ) :
    ∏ i ∈ Finset.range n, probCharDual L (z (i + 1) - z i) = probCharDual L (z n - z 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, ← probCharDual_apply_add]; congr 1; abel

variable [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E}

/-- A character of a random variable is integrable. -/
theorem integrable_probCharDual_comp (L : StrongDual ℝ E) (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ probCharDual L (Z ω)) P :=
  .of_bound ((probCharDual L).continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
    (.of_forall fun _ ↦ (norm_probCharDual_apply L _).le)

/-- The distance to `1` of a character of a random variable is integrable. -/
theorem integrable_norm_probCharDual_comp_sub_one (L : StrongDual ℝ E) (hZ : AEMeasurable Z P) :
    Integrable (fun ω ↦ ‖probCharDual L (Z ω) - 1‖) P :=
  ((integrable_probCharDual_comp L hZ).sub (integrable_const 1)).norm

end BoundedContinuousFunction

open BoundedContinuousFunction in
/-- A process that is continuous in probability along a compact set `K` of times is uniformly so:
the characters of its increments between nearby times of `K` are uniformly close to `1` in `L¹`. -/
theorem IsCompact.exists_pos_integral_norm_probCharDual_sub_one_lt {T E Ω : Type*}
    [PseudoMetricSpace T] [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {K : Set T} (hK : IsCompact K) {Y : T → Ω → E}
    (hY : ∀ t, AEMeasurable (Y t) P) (hYc : ∀ t ∈ K, TendstoInMeasure P Y (𝓝[K] t) (Y t))
    (L : StrongDual ℝ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ K, ∀ t ∈ K, dist s t < δ →
      ∫ ω, ‖probCharDual L (Y t ω - Y s ω) - 1‖ ∂P < η := by
  have hi (s : T) := integrable_probCharDual_comp (P := P) L (hY s)
  let G : T → Ω →₁[P] ℂ := fun s ↦ (hi s).toL1
  have hG (s t : T) : ‖G t - G s‖ = ∫ ω, ‖probCharDual L (Y t ω - Y s ω) - 1‖ ∂P := by
    simp only [G, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, Pi.sub_apply,
      norm_probCharDual_apply_sub_apply]
  have hcont : ContinuousOn G K := by
    refine fun t ht ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [hG]
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, -, hms⟩ :=
      TendstoInMeasure.exists_seq_tendsto_ae fun ε hε ↦ (hYc t ht ε hε).comp hns
    refine ⟨ms, ?_⟩
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ ?_) ?_
    · exact (integrable_norm_probCharDual_comp_sub_one L
        ((hY _).sub (hY _))).aestronglyMeasurable
    · simpa using norm_probCharDual_apply_sub_one_le L _
    · filter_upwards [hms] with ω hω
      have := ((probCharDual L).continuous.tendsto _).comp (hω.sub_const (Y t ω))
      simpa using (this.sub_const 1).norm
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hcont) η hη
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  rw [← hG, ← dist_eq_norm, dist_comm]
  exact h s hs t ht hst
