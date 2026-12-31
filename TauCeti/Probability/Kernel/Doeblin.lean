/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Doeblin's theorem

Let `P` be a Markov kernel on a measurable space `E` such that `α ν ≤ P x` for every `x`, where
`0 < α ≤ 1` and `ν` is a probability measure. Then `P` has exactly one invariant probability
measure `π`, and for every probability measure `μ`, every `n` and every measurable set `A`,
`|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`.

The proof uses two general facts about measures. First, if two finite measures differ by at most
`ε` on every measurable set, then the integrals of a measurable function with values in `[0, M]`
differ by at most `M * ε`. Second, a sequence of probability measures that is Cauchy uniformly
over measurable sets converges, uniformly over measurable sets, to a probability measure. Under
the minorization, applying `P` contracts the oscillation of a bounded measurable function by the
factor `1 - α`, so the laws `Pⁿ x` form such a Cauchy sequence.

## References

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorem 1.2.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- If two finite measures differ by at most `ε` on every measurable set, then the integrals of a
measurable function with values in `[0, M]` differ by at most `M * ε`. -/
theorem abs_integral_sub_le_of_forall_abs_measureReal_sub_le {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) {f : E → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * ε := by
  have hbd : ∀ x, ‖f x‖ ≤ M := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hfM x
  have hμ : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbd)
  have hν : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbd)
  rw [hμ.integral_eq_integral_meas_lt (ae_of_all _ hf0),
    hν.integral_eq_integral_meas_lt (ae_of_all _ hf0)]
  have hmeas : ∀ t, MeasurableSet {a : E | t < f a} := fun t ↦ measurableSet_lt measurable_const hf
  -- beyond `M` the superlevel sets are empty
  have hzero : ∀ t, M ≤ t → {a : E | t < f a} = ∅ := fun t ht ↦
    eq_empty_of_forall_notMem fun a ha ↦ by
      have h1 : t < f a := ha
      linarith [hfM a]
  have hanti : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
      Antitone fun t ↦ ρ.real {a : E | t < f a} := fun ρ _ s t hst ↦
    measureReal_mono (fun a ha ↦ lt_of_le_of_lt hst ha) (measure_ne_top _ _)
  have hint : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
      IntegrableOn (fun t ↦ ρ.real {a : E | t < f a}) (Ioo 0 M) := by
    intro ρ _
    refine Integrable.of_bound ?_ (ρ.real univ) (ae_of_all _ fun t ↦ ?_)
    · exact (hanti ρ).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  -- the layer-cake integrals only see the interval $(0, M)$
  have hrestr : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
      ∫ t in Ioi 0, ρ.real {a : E | t < f a} = ∫ t in Ioo 0 M, ρ.real {a : E | t < f a} := by
    intro ρ _
    symm
    have hae : (fun t ↦ ρ.real {a : E | t < f a}) =ᵐ[volume.restrict (Ioi 0)]
        (Ioo 0 M).indicator (fun t ↦ ρ.real {a : E | t < f a}) := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ M := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht htM
      by_cases h : t < M
      · rw [indicator_of_mem (show t ∈ Ioo 0 M from ⟨ht, h⟩)]
      · rw [indicator_of_notMem (show t ∉ Ioo 0 M from fun h' ↦ h h'.2)]
        rw [hzero t (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm htM)).le, measureReal_empty]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    refine congrArg (fun s ↦ (volume : Measure ℝ).restrict s) ?_
    exact (inter_eq_left.2 fun t ht ↦ show t ∈ Ioi (0 : ℝ) from (mem_Ioo.1 ht).1).symm
  rw [hrestr μ, hrestr ν, ← integral_sub (hint μ) (hint ν)]
  calc |∫ t in Ioo 0 M, (μ.real {a : E | t < f a} - ν.real {a : E | t < f a})|
      ≤ ∫ t in Ioo 0 M, |μ.real {a : E | t < f a} - ν.real {a : E | t < f a}| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioo 0 M, ε :=
        setIntegral_mono_on ((hint μ).sub (hint ν)).abs
          (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
          fun t _ ↦ h _ (hmeas t)
    _ = (volume.real (Ioo 0 M)) * ε := setIntegral_const ε
    _ ≤ M * ε := by
        rw [Real.volume_real_Ioo]
        have hε : 0 ≤ ε := (abs_nonneg _).trans (h ∅ MeasurableSet.empty)
        exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hε

/-- A sequence of probability measures that is Cauchy uniformly over all measurable sets
converges, uniformly over all measurable sets, to a probability measure. -/
theorem exists_isProbabilityMeasure_forall_abs_measureReal_sub_le {μ : ℕ → Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n m, n ≤ m → ∀ A, MeasurableSet A → |(μ n).real A - (μ m).real A| ≤ ε n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      ∀ n, ∀ A, MeasurableSet A → |(μ n).real A - π.real A| ≤ ε n := by
  classical
  -- Construct the limit of the measures on each measurable set.
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ by simpa using hc n n le_rfl ∅ MeasurableSet.empty
  have hcs : ∀ A, MeasurableSet A → CauchySeq fun n ↦ (μ n).real A := by
    intro A hA
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hε) δ hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have key : ∀ a b, N ≤ a → a ≤ b → |(μ a).real A - (μ b).real A| < δ := by
      intro a b ha hab
      have h1 := hc a b hab A hA
      have h2 := hN a ha
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε0 a)] at h2
      linarith
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · exact key m n hm hmn
    · rw [abs_sub_comm]; exact key n m hn hnm
  have hconv : ∀ A, MeasurableSet A →
      ∃ t, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 t) := fun A hA ↦
    cauchySeq_tendsto_of_complete (hcs A hA)
  let t : Set E → ℝ := fun A ↦
    if hA : MeasurableSet A then Classical.choose (hconv A hA) else 0
  have ht : ∀ A (hA : MeasurableSet A),
      Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (t A)) := by
    intro A hA
    simp only [t, hA]
    exact Classical.choose_spec (hconv A hA)
  have ht0 : ∀ A, MeasurableSet A → 0 ≤ t A := fun A hA ↦
    ge_of_tendsto' (ht A hA) fun n ↦ measureReal_nonneg
  have htle : ∀ n A, MeasurableSet A → |(μ n).real A - t A| ≤ ε n := by
    intro n A hA
    have hlim : Tendsto (fun m ↦ |(μ n).real A - (μ m).real A|) atTop
        (𝓝 |(μ n).real A - t A|) := (tendsto_const_nhds.sub (ht A hA)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hc n m hm A hA
  have ht_empty : t ∅ = 0 := by
    have := ht ∅ MeasurableSet.empty
    simp only [measureReal_empty] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  -- The limiting set function is finitely additive.
  have hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      t (A ∪ B) = t A + t B := by
    intro A B hA hB hd
    have heq : (fun n ↦ (μ n).real (A ∪ B)) = fun n ↦ (μ n).real A + (μ n).real B :=
      funext fun n ↦ measureReal_union hd hB (measure_ne_top _ _)
    have h1 := ht (A ∪ B) (hA.union hB)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 ((ht A hA).add (ht B hB))
  -- the limiting set function
  let m : ∀ s : Set E, MeasurableSet s → ℝ≥0∞ := fun s _ ↦ ENNReal.ofReal (t s)
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m, ht_empty]
  have hmU : ∀ ⦃f : ℕ → Set E⦄ (hf : ∀ i, MeasurableSet (f i)), Pairwise (Function.onFun Disjoint
      f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hd
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    let S : ℕ → Set E := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hS : ∀ N, MeasurableSet (S N) := fun N ↦
      MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦ hf i
    have hSU : ∀ N, S N ⊆ ⋃ i, f i := fun N x hx ↦ by
      simp only [S, mem_iUnion, Finset.mem_range] at hx
      obtain ⟨i, -, hi⟩ := hx
      exact mem_iUnion.2 ⟨i, hi⟩
    have hsum : ∀ N, t (S N) = ∑ i ∈ Finset.range N, t (f i) := by
      intro N
      induction N with
      | zero => simp [S, ht_empty]
      | succ N ih =>
        have hdisj : Disjoint (S N) (f N) := by
          rw [Set.disjoint_left]
          intro x hx hxf
          simp only [S, mem_iUnion, Finset.mem_range] at hx
          obtain ⟨i, hi, hxi⟩ := hx
          exact Set.disjoint_left.1 (hd (by omega)) hxi hxf
        have hSeq : S (N + 1) = S N ∪ f N := by
          simp only [S, Finset.range_add_one, Finset.mem_insert, iUnion_iUnion_eq_or_left]
          ext x; simp [or_comm]
        rw [hSeq, hadd _ _ (hS N) (hf N) hdisj, ih, Finset.sum_range_succ]
    -- the tail masses tend to zero
    have htail : ∀ n, Tendsto (fun N ↦ (μ n).real ((⋃ i, f i) \ S N)) atTop (𝓝 0) := by
      intro n
      have hmono : Monotone S := fun a b hab ↦
        iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i
          (Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hab)) (subset_refl _)
      have hunion : ⋃ N, S N = ⋃ i, f i := by
        ext x
        simp only [S, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨N, i, -, hi⟩; exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩; exact ⟨i + 1, i, Nat.lt_succ_self i, hi⟩
      have h1 : Tendsto (fun N ↦ (μ n) (S N)) atTop (𝓝 ((μ n) (⋃ i, f i))) := by
        rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
      have h2 : Tendsto (fun N ↦ (μ n).real (S N)) atTop (𝓝 ((μ n).real (⋃ i, f i))) :=
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
      have h3 : ∀ N, (μ n).real ((⋃ i, f i) \ S N) = (μ n).real (⋃ i, f i) - (μ n).real (S N) :=
        fun N ↦ measureReal_sdiff (hSU N) (hS N) (measure_ne_top _ _)
      simp_rw [h3]
      simpa using (tendsto_const_nhds (x := (μ n).real (⋃ i, f i))).sub h2
    have hT : ∀ N, MeasurableSet ((⋃ i, f i) \ S N) := fun N ↦ hU.diff (hS N)
    have hsplit : ∀ N, t (⋃ i, f i) = t (S N) + t ((⋃ i, f i) \ S N) := by
      intro N
      rw [← hadd _ _ (hS N) (hT N) disjoint_sdiff_self_right]
      congr 1
      exact (union_sdiff_cancel (hSU N)).symm
    have htail0 : Tendsto (fun N ↦ t ((⋃ i, f i) \ S N)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.1 hε) (δ / 2) (half_pos hδ))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (htail n)) (δ / 2) (half_pos hδ)
      refine ⟨N, fun N' hN' ↦ ?_⟩
      have hle : t ((⋃ i, f i) \ S N') ≤ ε n + (μ n).real ((⋃ i, f i) \ S N') := by
        have := htle n _ (hT N')
        have := abs_le.1 this
        linarith
      have hεn : ε n < δ / 2 := by
        have := hn n le_rfl
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      have hμn : (μ n).real ((⋃ i, f i) \ S N') < δ / 2 := by
        have := hN N' hN'
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht0 _ (hT N'))]
      linarith
    have hpart : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, t (f i)) atTop (𝓝 (t (⋃ i, f i))) := by
      have : (fun N ↦ ∑ i ∈ Finset.range N, t (f i)) =
          fun N ↦ t (⋃ i, f i) - t ((⋃ i, f i) \ S N) := by
        funext N; rw [← hsum, hsplit N]; ring
      rw [this]
      simpa using (tendsto_const_nhds (x := t (⋃ i, f i))).sub htail0
    have hhas : HasSum (fun i ↦ t (f i)) (t (⋃ i, f i)) :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ ht0 _ (hf i)) _).2 hpart
    simp only [m]
    rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ ht0 _ (hf i)) hhas.summable]
  let π : Measure E := Measure.ofMeasurable m hm0 hmU
  have hπA : ∀ A, MeasurableSet A → π.real A = t A := by
    intro A hA
    rw [measureReal_def, Measure.ofMeasurable_apply A hA]
    exact ENNReal.toReal_ofReal (ht0 A hA)
  refine ⟨π, ⟨?_⟩, fun n A hA ↦ ?_⟩
  · rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, hπA univ MeasurableSet.univ]
    have : (fun n ↦ (μ n).real univ) = fun _ ↦ 1 := funext fun n ↦ by
      have := hμ n; simp [measureReal_def, measure_univ]
    have h1 := ht univ MeasurableSet.univ
    rw [this] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · rw [hπA A hA]; exact htle n A hA

end MeasureTheory

namespace ProbabilityTheory

open Kernel

variable {E : Type*} [MeasurableSpace E]

/-- Chapman-Kolmogorov for real measures of a measurable set. -/
theorem pow_add_apply_real (P : Kernel E E) [IsMarkovKernel P] (m n : ℕ) (x : E) {A : Set E}
    (hA : MeasurableSet A) :
    ((P ^ (m + n)) x).real A = ∫ y, ((P ^ n) y).real A ∂((P ^ m) x) := by
  rw [measureReal_def, Kernel.pow_add_apply_eq_lintegral P m n x hA,
    ← integral_toReal (Kernel.measurable_coe _ hA).aemeasurable
      (ae_of_all _ fun y ↦ measure_lt_top _ _)]
  -- Both sides integrate the real values of the transition measures.
  rfl

/-- One step, real form: the `n + 1`-step probability is the average of the `n`-step one. -/
theorem pow_succ_apply_real' (P : Kernel E E) [IsMarkovKernel P] (n : ℕ) (x : E) {A : Set E}
    (hA : MeasurableSet A) :
    ((P ^ (n + 1)) x).real A = ∫ y, ((P ^ n) y).real A ∂(P x) := by
  have h := pow_add_apply_real P 1 n x hA
  rwa [pow_one, add_comm 1 n] at h

/-- A minorization `ENNReal.ofReal α • ν ≤ μ` with `0 < α` passes to integrals of nonnegative
measurable functions, and makes such a function integrable for `ν` when it is for `μ`. -/
theorem mul_integral_le_integral_of_smul_le {μ ν : Measure E}
    {α : ℝ} (hα : 0 < α) (hle : ENNReal.ofReal α • ν ≤ μ) {g : E → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) :
    Integrable g ν ∧ α * ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ := by
  have hlint : ENNReal.ofReal α * ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hle le_rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ∞ := hgi.lintegral_lt_top.ne
  have hνi : Integrable g ν := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα).ne'] at hlint
    exact hfin (top_le_iff.1 hlint)
  refine ⟨hνi, ?_⟩
  have h1 : ∫ x, g x ∂μ = (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable
  have h2 : ∫ x, g x ∂ν = (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable
  rw [h1, h2, ← ENNReal.toReal_ofReal hα.le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin hlint

/-- The minorization step, without subtracting measures: if `α ν ≤ P x` and `|φ| ≤ w`, then
`|∫ φ ∂(P x) - α ∫ φ ∂ν| ≤ ∫ w ∂(P x) - α ∫ w ∂ν`. -/
theorem abs_integral_sub_mul_integral_le_of_minorization (P : Kernel E E)
    {ν : Measure E} {α : ℝ} (hα : 0 < α) {x : E} (hmin : ENNReal.ofReal α • ν ≤ P x)
    {φ w : E → ℝ} (hφ : Measurable φ) (hw : Measurable w) (habs : ∀ y, |φ y| ≤ w y)
    (hwi : Integrable w (P x)) :
    |∫ y, φ y ∂(P x) - α * ∫ y, φ y ∂ν| ≤ ∫ y, w y ∂(P x) - α * ∫ y, w y ∂ν := by
  have hφi : Integrable φ (P x) :=
    hwi.mono' hφ.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact habs y)
  have hsub_i : Integrable (fun y ↦ w y - φ y) (P x) := hwi.sub hφi
  have hadd_i : Integrable (fun y ↦ w y + φ y) (P x) := hwi.add hφi
  obtain ⟨hsub_ν, hsub⟩ := mul_integral_le_integral_of_smul_le hα hmin (hw.sub hφ)
    (fun y ↦ by
      simp only [Pi.sub_apply]
      linarith [neg_abs_le (φ y), le_abs_self (φ y), habs y]) hsub_i
  obtain ⟨hadd_ν, hadd⟩ := mul_integral_le_integral_of_smul_le hα hmin (hw.add hφ)
    (fun y ↦ by
      simp only [Pi.add_apply]
      linarith [neg_abs_le (φ y), le_abs_self (φ y), habs y]) hadd_i
  have hφν : Integrable φ ν := by
    have := (hadd_ν.sub hsub_ν).div_const 2
    refine this.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hwν : Integrable w ν := by
    have := (hadd_ν.add hsub_ν).div_const 2
    refine this.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp only [Pi.sub_apply] at hsub
  simp only [Pi.add_apply] at hadd
  rw [integral_sub hwi hφi, integral_sub hwν hφν] at hsub
  rw [integral_add hwi hφi, integral_add hwν hφν] at hadd
  rw [abs_le]
  constructor <;> nlinarith

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Under Doeblin's minorization, one step of the kernel contracts the oscillation of a bounded
measurable function by the factor `1 - α`. -/
theorem abs_integral_sub_integral_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {φ : E → ℝ} (hφ : Measurable φ) {K : ℝ}
    (hK : ∀ y, |φ y| ≤ K) (x x' : E) :
    |∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x')| ≤
      (1 - α) * (sSup (range φ) - sInf (range φ)) := by
  have : Nonempty E := ⟨x⟩
  have hbddA : BddAbove (range φ) := ⟨K, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hK y)⟩
  have hbddB : BddBelow (range φ) :=
    ⟨-K, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hK y)).1⟩
  set lo := sInf (range φ)
  set hi := sSup (range φ)
  have hlo : ∀ y, lo ≤ φ y := fun y ↦ csInf_le hbddB (mem_range_self y)
  have hhi : ∀ y, φ y ≤ hi := fun y ↦ le_csSup hbddA (mem_range_self y)
  set c := (hi + lo) / 2
  set w := (hi - lo) / 2
  have habs : ∀ y, |φ y - c| ≤ w := fun y ↦ by
    rw [abs_le]; simp only [c, w]; constructor <;> linarith [hlo y, hhi y]
  have hφc : Measurable fun y ↦ φ y - c := hφ.sub measurable_const
  have key : ∀ z, |∫ y, (φ y - c) ∂(P z) - α * ∫ y, (φ y - c) ∂ν| ≤ w - α * w := by
    intro z
    have h := abs_integral_sub_mul_integral_le_of_minorization P hα (hmin z) hφc
      (measurable_const (a := w)) habs (integrable_const w)
    simpa [integral_const, probReal_univ, smul_eq_mul] using h
  have hshift : ∀ z, ∫ y, (φ y - c) ∂(P z) = ∫ y, φ y ∂(P z) - c := by
    intro z
    have hφi : Integrable φ (P z) :=
      Integrable.of_bound hφ.aestronglyMeasurable K (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hK y)
    rw [integral_sub hφi (integrable_const c), integral_const, probReal_univ, one_smul]
  have h1 := key x
  have h2 := key x'
  rw [hshift] at h1 h2
  have e1 : ∫ y, φ y ∂(P x) - ∫ y, φ y ∂(P x') =
      (∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν) -
        (∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν) := by ring
  rw [e1]
  calc |(∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν) -
        (∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν)|
      ≤ |∫ y, φ y ∂(P x) - c - α * ∫ y, (φ y - c) ∂ν| +
        |∫ y, φ y ∂(P x') - c - α * ∫ y, (φ y - c) ∂ν| := abs_sub _ _
    _ ≤ (w - α * w) + (w - α * w) := add_le_add h1 h2
    _ = (1 - α) * (hi - lo) := by ring

/-- The oscillation bound for the `n`-step transition probabilities of a measurable set. -/
theorem abs_pow_apply_real_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A) (n : ℕ)
    (x x' : E) :
    |((P ^ n) x).real A - ((P ^ n) x').real A| ≤ (1 - α) ^ n := by
  induction n generalizing x x' with
  | zero =>
    rw [pow_zero, Kernel.one_apply, Kernel.one_apply]
    have h1 : (Measure.dirac x).real A ≤ 1 := by
      rw [← probReal_univ (μ := Measure.dirac x)]; exact measureReal_mono (subset_univ _)
    have h2 : (Measure.dirac x').real A ≤ 1 := by
      rw [← probReal_univ (μ := Measure.dirac x')]; exact measureReal_mono (subset_univ _)
    have h3 : 0 ≤ (Measure.dirac x).real A := measureReal_nonneg
    have h4 : 0 ≤ (Measure.dirac x').real A := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    let φ : E → ℝ := fun y ↦ ((P ^ n) y).real A
    have hφ : Measurable φ := (Kernel.measurable_coe _ hA).ennreal_toReal
    have hK : ∀ y, |φ y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := (P ^ n) y)]
      exact measureReal_mono (subset_univ _)
    have hosc : sSup (range φ) - sInf (range φ) ≤ (1 - α) ^ n := by
      have : Nonempty E := ⟨x⟩
      have hne : (range φ).Nonempty := range_nonempty φ
      have hup : sSup (range φ) - sInf (range φ) ≤ (1 - α) ^ n := by
        refine sub_le_iff_le_add.2 ?_
        refine csSup_le hne ?_
        rintro _ ⟨y, rfl⟩
        have : ∀ y', φ y - (1 - α) ^ n ≤ φ y' := fun y' ↦ by
          have := abs_le.1 (ih y y')
          linarith
        have hle : φ y - (1 - α) ^ n ≤ sInf (range φ) :=
          le_csInf hne (by rintro _ ⟨y', rfl⟩; exact this y')
        linarith
      exact hup
    have hstep := abs_integral_sub_integral_le_of_forall_smul_le P hα hmin hφ hK x x'
    simp only [φ] at hstep
    rw [pow_succ_apply_real' P n x hA, pow_succ_apply_real' P n x' hA]
    calc |∫ y, ((P ^ n) y).real A ∂P x - ∫ y, ((P ^ n) y).real A ∂P x'|
        ≤ (1 - α) * (sSup (range φ) - sInf (range φ)) := hstep
      _ ≤ (1 - α) * (1 - α) ^ n :=
          mul_le_mul_of_nonneg_left hosc (by linarith)
      _ = (1 - α) ^ (n + 1) := by ring

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The real measure of a measurable set under `μ.bind κ` is the integral of the kernel's
real measures. -/
theorem bind_apply_real (κ : Kernel E E) [IsFiniteKernel κ] (μ : Measure E) {A : Set E}
    (hA : MeasurableSet A) :
    (μ.bind κ).real A = ∫ y, (κ y).real A ∂μ := by
  rw [measureReal_def, Measure.bind_apply hA κ.aemeasurable,
    ← integral_toReal (κ.measurable_coe hA).aemeasurable (ae_of_all _ fun y ↦ measure_lt_top _ _)]
  -- Both sides integrate the real values of the transition measures.
  rfl

/-- The laws `Pⁿ x₀` are Cauchy uniformly over measurable sets, at rate `(1 - α)ⁿ`. -/
theorem abs_pow_apply_real_sub_pow_add_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A) (n k : ℕ)
    (x₀ : E) :
    |((P ^ n) x₀).real A - ((P ^ (n + k)) x₀).real A| ≤ (1 - α) ^ n := by
  rw [add_comm n k, pow_add_apply_real P k n x₀ hA]
  have hconst : ((P ^ n) x₀).real A = ∫ _y, ((P ^ n) x₀).real A ∂((P ^ k) x₀) := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hconst, ← integral_sub]
  · calc |∫ y, (((P ^ n) x₀).real A - ((P ^ n) y).real A) ∂((P ^ k) x₀)|
        ≤ ∫ y, |((P ^ n) x₀).real A - ((P ^ n) y).real A| ∂((P ^ k) x₀) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, (1 - α) ^ n ∂((P ^ k) x₀) := by
          refine integral_mono ?_ (integrable_const _) fun y ↦ ?_
          · refine Integrable.abs ?_
            exact (Integrable.of_bound
              (((Kernel.measurable_coe _ hA).ennreal_toReal).const_sub _).aestronglyMeasurable 1
              (ae_of_all _ fun y ↦ by
                rw [Real.norm_eq_abs]
                have b1 : ((P ^ n) x₀).real A ≤ 1 := by
                  rw [← probReal_univ (μ := (P ^ n) x₀)]; exact measureReal_mono (subset_univ _)
                have b2 : ((P ^ n) y).real A ≤ 1 := by
                  rw [← probReal_univ (μ := (P ^ n) y)]; exact measureReal_mono (subset_univ _)
                have b3 : 0 ≤ ((P ^ n) x₀).real A := measureReal_nonneg
                have b4 : 0 ≤ ((P ^ n) y).real A := measureReal_nonneg
                rw [abs_le]; constructor <;> linarith))
          · rw [abs_sub_comm]
            exact abs_pow_apply_real_sub_le_of_forall_smul_le P hα hα1 hmin hA n y x₀
      _ = (1 - α) ^ n := by rw [integral_const, probReal_univ, one_smul]
  · exact integrable_const _
  · exact Integrable.of_bound ((Kernel.measurable_coe _ hA).ennreal_toReal).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := (P ^ n) y)]
        exact measureReal_mono (subset_univ _))

/-- **Doeblin's theorem**, existence and uniqueness: a Markov kernel minorized everywhere by
`α ν`, with `0 < α` and `ν` a probability measure, has exactly one invariant probability. -/
theorem existsUnique_invariant_probability_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hgeom : Tendsto (fun n : ℕ ↦ (1 - α) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨π, hπprob, hπ⟩ := exists_isProbabilityMeasure_forall_abs_measureReal_sub_le
    (μ := fun n ↦ (P ^ n) x₀) (fun n ↦ IsMarkovKernel.pow P n |>.isProbabilityMeasure x₀) hgeom
    (fun n m hnm A hA ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact abs_pow_apply_real_sub_pow_add_le P hα hα1 hmin hA n k x₀)
  have hinv : P.Invariant π := by
    have := hπprob
    refine Measure.ext fun A hA ↦ ?_
    have hreal : (π.bind P).real A = π.real A := by
      rw [bind_apply_real P π hA]
      have hmeasP : Measurable fun y ↦ (P y).real A := (P.measurable_coe hA).ennreal_toReal
      have hbd : ∀ y, (P y).real A ≤ 1 := fun y ↦ by
        rw [← probReal_univ (μ := P y)]; exact measureReal_mono (subset_univ _)
      have hclose : ∀ n, |∫ y, (P y).real A ∂π - ∫ y, (P y).real A ∂((P ^ n) x₀)| ≤
          (1 - α) ^ n := fun n ↦ by
        have hB := abs_integral_sub_le_of_forall_abs_measureReal_sub_le (μ := (P ^ n) x₀)
          (ν := π) (by norm_num) (fun B hB ↦ hπ n B hB) hmeasP
          (fun y ↦ measureReal_nonneg) hbd
        rw [abs_sub_comm]; simpa using hB
      have hstep : ∀ n, ∫ y, (P y).real A ∂((P ^ n) x₀) = ((P ^ (n + 1)) x₀).real A := by
        intro n
        rw [pow_add_apply_real P n 1 x₀ hA, pow_one]
      have hlim1 : Tendsto (fun n ↦ ∫ y, (P y).real A ∂((P ^ n) x₀)) atTop (𝓝 (π.real A)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hgeom
        rw [Real.dist_eq, hstep n, abs_sub_comm]
        have h := hπ (n + 1) A hA
        rw [abs_sub_comm]
        refine h.trans ?_
        exact pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ n)
      have hlim2 : Tendsto (fun n ↦ ∫ y, (P y).real A ∂((P ^ n) x₀)) atTop
          (𝓝 (∫ y, (P y).real A ∂π)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hgeom
        rw [Real.dist_eq, abs_sub_comm]
        exact hclose n
      have := tendsto_nhds_unique hlim2 hlim1
      rw [this]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal
  refine ⟨π, ⟨hπprob, hinv⟩, ?_⟩
  rintro π' ⟨hπ'prob, hπ'inv⟩
  -- Any invariant probability is stationary and approaches the same limit.
  have := hπ'prob
  have := hπprob
  refine Measure.ext fun A hA ↦ ?_
  have hpow : ∀ n, π'.real A = ∫ y, ((P ^ n) y).real A ∂π' := by
    intro n
    rw [← bind_apply_real (P ^ n) π' hA, hπ'inv.pow_comp n]
  have hπA : ∀ n, |∫ y, ((P ^ n) y).real A ∂π' - π.real A| ≤ (1 - α) ^ n := by
    intro n
    have hconst : π.real A = ∫ _y, π.real A ∂π' := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst, ← integral_sub]
    · calc |∫ y, (((P ^ n) y).real A - π.real A) ∂π'|
          ≤ ∫ y, |((P ^ n) y).real A - π.real A| ∂π' := abs_integral_le_integral_abs
        _ ≤ ∫ _y, (1 - α) ^ n ∂π' := by
            refine integral_mono (Integrable.abs ?_) (integrable_const _) fun y ↦ ?_
            · exact Integrable.of_bound
                (((Kernel.measurable_coe _ hA).ennreal_toReal).sub_const _).aestronglyMeasurable 1
                (ae_of_all _ fun y ↦ by
                  rw [Real.norm_eq_abs]
                  have b1 : ((P ^ n) y).real A ≤ 1 := by
                    rw [← probReal_univ (μ := (P ^ n) y)]; exact measureReal_mono (subset_univ _)
                  have b2 : 0 ≤ ((P ^ n) y).real A := measureReal_nonneg
                  have b3 : π.real A ≤ 1 := by
                    rw [← probReal_univ (μ := π)]; exact measureReal_mono (subset_univ _)
                  have b4 : 0 ≤ π.real A := measureReal_nonneg
                  rw [abs_le]; constructor <;> linarith)
            · -- compare with the limit through x₀
              have hπpow : π.real A = ∫ z, ((P ^ n) z).real A ∂π := by
                rw [← bind_apply_real (P ^ n) π hA, hinv.pow_comp n]
              have hc : ∫ _z, ((P ^ n) y).real A ∂π = ((P ^ n) y).real A := by
                rw [integral_const, probReal_univ, one_smul]
              rw [hπpow, ← hc, ← integral_sub (integrable_const _) ?_]
              · calc |∫ z, (((P ^ n) y).real A - ((P ^ n) z).real A) ∂π|
                    ≤ ∫ z, |((P ^ n) y).real A - ((P ^ n) z).real A| ∂π :=
                      abs_integral_le_integral_abs
                  _ ≤ ∫ _z, (1 - α) ^ n ∂π := by
                      refine integral_mono (Integrable.abs ?_) (integrable_const _) fun z ↦ ?_
                      · refine Integrable.of_bound
                          (((Kernel.measurable_coe _ hA).ennreal_toReal).const_sub
                            _).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
                        rw [Real.norm_eq_abs]
                        have b1 : ((P ^ n) y).real A ≤ 1 := by
                          rw [← probReal_univ (μ := (P ^ n) y)]
                          exact measureReal_mono (subset_univ _)
                        have b2 : ((P ^ n) z).real A ≤ 1 := by
                          rw [← probReal_univ (μ := (P ^ n) z)]
                          exact measureReal_mono (subset_univ _)
                        have b3 : 0 ≤ ((P ^ n) y).real A := measureReal_nonneg
                        have b4 : 0 ≤ ((P ^ n) z).real A := measureReal_nonneg
                        rw [abs_le]; constructor <;> linarith
                      · exact abs_pow_apply_real_sub_le_of_forall_smul_le P hα hα1 hmin hA n y z
                  _ = (1 - α) ^ n := by rw [integral_const, probReal_univ, one_smul]
              · exact Integrable.of_bound
                  ((Kernel.measurable_coe _ hA).ennreal_toReal).aestronglyMeasurable 1
                  (ae_of_all _ fun z ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
                      ← probReal_univ (μ := (P ^ n) z)]
                    exact measureReal_mono (subset_univ _))
        _ = (1 - α) ^ n := by rw [integral_const, probReal_univ, one_smul]
    · exact Integrable.of_bound ((Kernel.measurable_coe _ hA).ennreal_toReal).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := (P ^ n) y)]
          exact measureReal_mono (subset_univ _))
    · exact integrable_const _
  have hzero : π'.real A - π.real A = 0 := by
    have hle : ∀ n, |π'.real A - π.real A| ≤ (1 - α) ^ n := fun n ↦ by
      rw [hpow n]; exact hπA n
    have : Tendsto (fun _n : ℕ ↦ |π'.real A - π.real A|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hle hgeom
    have hconst : Tendsto (fun _ : ℕ ↦ |π'.real A - π.real A|) atTop
        (𝓝 |π'.real A - π.real A|) := tendsto_const_nhds
    exact abs_eq_zero.1 (tendsto_nhds_unique hconst this)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (sub_eq_zero.1 hzero)

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Under Doeblin's minorization, the `n`-step law of every starting point is within
`(1 - α)ⁿ` of the invariant probability on every measurable set. -/
theorem abs_pow_apply_real_sub_invariant_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {A : Set E} (hA : MeasurableSet A) (n : ℕ) (x : E) :
    |((P ^ n) x).real A - π.real A| ≤ (1 - α) ^ n := by
  have hπpow : π.real A = ∫ z, ((P ^ n) z).real A ∂π := by
    rw [← bind_apply_real (P ^ n) π hA, hπ.pow_comp n]
  have hc : ∫ _z, ((P ^ n) x).real A ∂π = ((P ^ n) x).real A := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hπpow, ← hc, ← integral_sub (integrable_const _) ?_]
  · calc |∫ z, (((P ^ n) x).real A - ((P ^ n) z).real A) ∂π|
        ≤ ∫ z, |((P ^ n) x).real A - ((P ^ n) z).real A| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (1 - α) ^ n ∂π := by
          refine integral_mono (Integrable.abs ?_) (integrable_const _) fun z ↦ ?_
          · refine Integrable.of_bound
              (((Kernel.measurable_coe _ hA).ennreal_toReal).const_sub _).aestronglyMeasurable 1
              (ae_of_all _ fun z ↦ ?_)
            rw [Real.norm_eq_abs]
            have b1 : ((P ^ n) x).real A ≤ 1 := by
              rw [← probReal_univ (μ := (P ^ n) x)]; exact measureReal_mono (subset_univ _)
            have b2 : ((P ^ n) z).real A ≤ 1 := by
              rw [← probReal_univ (μ := (P ^ n) z)]; exact measureReal_mono (subset_univ _)
            have b3 : 0 ≤ ((P ^ n) x).real A := measureReal_nonneg
            have b4 : 0 ≤ ((P ^ n) z).real A := measureReal_nonneg
            rw [abs_le]; constructor <;> linarith
          · exact abs_pow_apply_real_sub_le_of_forall_smul_le P hα hα1 hmin hA n x z
      _ = (1 - α) ^ n := by rw [integral_const, probReal_univ, one_smul]
  · exact Integrable.of_bound ((Kernel.measurable_coe _ hA).ennreal_toReal).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := (P ^ n) z)]
        exact measureReal_mono (subset_univ _))

/-- **Doeblin's theorem**, geometric convergence: for every probability measure `μ`, every `n`
and every measurable set `A`, `|(μ Pⁿ) A - π A| ≤ (1 - α)ⁿ`. -/
theorem abs_pow_comp_measureReal_sub_le_of_forall_smul_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hmin : ∀ x, ENNReal.ofReal α • ν ≤ P x) {π : Measure E} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) {A : Set E}
    (hA : MeasurableSet A) :
    |((P ^ n) ∘ₘ μ).real A - π.real A| ≤ (1 - α) ^ n := by
  have hc : ∫ _x, π.real A ∂μ = π.real A := by rw [integral_const, probReal_univ, one_smul]
  rw [bind_apply_real (P ^ n) μ hA, ← hc,
    ← integral_sub ?_ (integrable_const _)]
  · calc |∫ x, (((P ^ n) x).real A - π.real A) ∂μ|
        ≤ ∫ x, |((P ^ n) x).real A - π.real A| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 - α) ^ n ∂μ := by
          refine integral_mono (Integrable.abs ?_) (integrable_const _) fun x ↦ ?_
          · refine Integrable.of_bound
              (((Kernel.measurable_coe _ hA).ennreal_toReal).sub_const _).aestronglyMeasurable 1
              (ae_of_all _ fun x ↦ ?_)
            rw [Real.norm_eq_abs]
            have b1 : ((P ^ n) x).real A ≤ 1 := by
              rw [← probReal_univ (μ := (P ^ n) x)]; exact measureReal_mono (subset_univ _)
            have b2 : 0 ≤ ((P ^ n) x).real A := measureReal_nonneg
            have b3 : π.real A ≤ 1 := by
              rw [← probReal_univ (μ := π)]; exact measureReal_mono (subset_univ _)
            have b4 : 0 ≤ π.real A := measureReal_nonneg
            rw [abs_le]; constructor <;> linarith
          · exact abs_pow_apply_real_sub_invariant_le P hα hα1 hmin hπ hA n x
      _ = (1 - α) ^ n := by rw [integral_const, probReal_univ, one_smul]
  · exact Integrable.of_bound ((Kernel.measurable_coe _ hA).ennreal_toReal).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := (P ^ n) x)]
        exact measureReal_mono (subset_univ _))

end ProbabilityTheory
