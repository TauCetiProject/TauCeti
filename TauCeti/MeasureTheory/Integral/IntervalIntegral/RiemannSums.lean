/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Order.Monotone.Basic

/-!
# Tagged sums for the interval integral

Tagged sums of a continuous Banach-space-valued function converge to its interval integral
along arbitrary vanishing-mesh partitions (`ContinuousOn.tendsto_sum_tagged_sub_smul`). Repeated
dates, empty partitions and either endpoint as tag are allowed. In stochastic change-of-variables
arguments this identifies the ordinary time term after centering the quadratic increments.

More generally, the tagged sums of `f` against the increments of a primitive `g` of an interval
integrable real function `g'` converge to `∫ g' • f`
(`ContinuousOn.tendsto_sum_tagged_sub_smul_of_eq_add_integral`). This specializes
`MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc` to the signed measure with density `g'`.
Summation by parts then gives the limit of the left-point sums of `g` against the increments of `f`,
although `f` may have infinite variation
(`ContinuousOn.tendsto_sum_left_smul_sub_of_eq_add_integral`).

The left Riemann sums `δ ∑_{i < ⌊s/δ⌋} f (i δ)` on the uniform grid of step `δ` are the special
case `ContinuousOn.tendsto_smul_sum_range_floor`; they arise when a lattice approximation with
mesh `δ → 0` is summed along a coordinate direction. Uniformly vanishing errors in the summands
do not change the limit (`TauCeti.tendsto_smul_sum_range_floor_nhds_zero_of_norm_lt`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {g g' : ℝ → ℝ} {a b : ℝ}
  {l : Filter ι} {n : ι → ℕ} {τ : ι → ℕ → ℝ} {δ : ι → ℝ}

/-- **Tagged Riemann–Stieltjes sums against a primitive.** If `f` is continuous on `[a, b]` and
`g x = g a + ∫ u in a..x, g' u` there, with `g'` interval integrable, then along grids of `[a, b]`
with vanishing mesh the tagged sums of `f` against the increments of `g` converge to `∫ g' • f`.
The grids are nondecreasing because each cell contains its tag. -/
theorem ContinuousOn.tendsto_sum_tagged_sub_smul_of_eq_add_integral [CompleteSpace E]
    (hf : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g' volume a b)
    (hg : ∀ x ∈ Icc a b, g x = g a + ∫ u in a..x, g' u)
    {ξ : ι → ℕ → ℝ} (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), (g (τ k (i + 1)) - g (τ k i)) • f (ξ k i)) l
      (𝓝 (∫ x in a..b, g' x • f x)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · exact tendsto_of_isEmpty
  -- The tags force the grids to be nondecreasing.
  have hτ (k : ι) : MonotoneOn (τ k) (Iic (n k)) :=
    monotoneOn_of_le_succ ordConnected_Iic fun i _ _ hi ↦ (hξ k i hi).1.trans (hξ k i hi).2
  have hab : a ≤ b := by
    simpa [h₀ k₀, hn k₀] using hτ k₀ (mem_Iic.2 (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _)
  -- Regard `g'` as the density of a finite signed measure.
  have hi : Integrable g' (volume.restrict (Ioc a b)) := hint.1
  let μ := (volume.restrict (Ioc a b)).withDensityᵥ g'
  have : IsFiniteMeasure μ.variation := by
    rw [Measure.variation_withDensityᵥ hi]
    exact isFiniteMeasure_withDensity hi.2.ne
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have h := VectorMeasure.tendsto_sum_tagged_Ioc (μ := μ) (B := B)
    (n := n) (ξ := ξ) hf (fun k ↦ (hτ k).comp_inf_right) (by simpa using h₀) (by simpa using hn)
    (fun k i hi ↦ by
      simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hξ k i hi)
    (fun k i hi ↦ by
      simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hmesh k i hi) hδ
  have heq : (∫ᵛ x in Ioc a b, f x ∂[B; μ]) = ∫ x in a..b, g' x • f x := by
    have hμ : μ.restrict (Ioc a b) = μ :=
      (VectorMeasure.restrict_eq_self_iff_variation_compl_eq_zero measurableSet_Ioc).2
        (Measure.variation_withDensityᵥ_absolutelyContinuous _ _
          (by simp [Measure.restrict_apply measurableSet_Ioc.compl]))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    rw [hμ, VectorMeasure.integral_withDensityᵥ B hi (VectorMeasure.integrable_withDensityᵥ_of_bound
      ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hC x (Ioc_subset_Icc_self hx))),
      intervalIntegral.integral_of_le hab]
    simp [B]
  rw [heq] at h
  refine h.congr fun k ↦ Finset.sum_congr rfl fun i hi' ↦ ?_
  have hi' := Finset.mem_range.1 hi'
  have hl : a ≤ τ k i := by
    simpa [h₀ k] using hτ k (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hi'.le) (Nat.zero_le _)
  have hr : τ k (i + 1) ≤ b := by simpa [hn k] using hτ k (mem_Iic.2 hi') self_mem_Iic hi'
  have hs := hτ k (mem_Iic.2 hi'.le) (mem_Iic.2 hi') (Nat.le_succ i)
  have hint' {x : ℝ} (hx : x ∈ Icc a b) : IntervalIntegrable g' volume a x :=
    hint.mono_set (by simpa [uIcc_of_le hx.1, uIcc_of_le hab] using Icc_subset_Icc_right hx.2)
  have hli : τ k i ∈ Icc a b := ⟨hl, hs.trans hr⟩
  have hri : τ k (i + 1) ∈ Icc a b := ⟨hl.trans hs, hr⟩
  rw [min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi'),
    withDensityᵥ_apply hi measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc hl hr),
    ← intervalIntegral.integral_of_le hs, hg _ hli, hg _ hri, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint' hri) (hint' hli)]
  simp [B]

/-- **Left-point sums by parts.** Let `f` be continuous on `[a, b]` and let
`g x = g a + ∫ u in a..x, g' u` there, with `g'` interval integrable. Along nondecreasing grids of
`[a, b]` with vanishing mesh, the left-point sums of `g` against the increments of `f` converge to
`g b • f b - g a • f a - ∫ g' • f`. No bound on the variation of `f` is needed. -/
theorem ContinuousOn.tendsto_sum_left_smul_sub_of_eq_add_integral [CompleteSpace E]
    (hf : ContinuousOn f (Icc a b)) (hint : IntervalIntegrable g' volume a b)
    (hg : ∀ x ∈ Icc a b, g x = g a + ∫ u in a..x, g' u)
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), g (τ k i) • (f (τ k (i + 1)) - f (τ k i))) l
      (𝓝 (g b • f b - g a • f a - ∫ x in a..b, g' x • f x)) := by
  refine ((hf.tendsto_sum_tagged_sub_smul_of_eq_add_integral hint hg h₀ hn
    (ξ := fun k i ↦ τ k (i + 1)) (fun k i hi ↦ ⟨hτ k (mem_Iic.2 hi.le) (mem_Iic.2 hi)
      (Nat.le_succ i), le_rfl⟩) hmesh hδ).const_sub (g b • f b - g a • f a)).congr fun k ↦ ?_
  rw [← hn k, ← h₀ k, ← Finset.sum_range_sub (fun i ↦ g (τ k i) • f (τ k i)),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by module

/-- Tagged Riemann sums for a continuous function converge to its interval integral along grids with
vanishing mesh. Each cell of the grid contains its tag, so the grid is ordered through its final
endpoint. -/
theorem ContinuousOn.tendsto_sum_tagged_sub_smul [CompleteSpace E]
    (hf : ContinuousOn f (Icc a b)) {ξ : ι → ℕ → ℝ}
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      (τ k (i + 1) - τ k i) • f (ξ k i)) l (𝓝 (∫ x in a..b, f x)) := by
  simpa using hf.tendsto_sum_tagged_sub_smul_of_eq_add_integral (g := id) (g' := fun _ ↦ 1)
    intervalIntegrable_const (by simp) h₀ hn hξ hmesh hδ

/-- Tagged Riemann sums on nonnegative time converge to the real interval integral along grids with
vanishing mesh, using `Real.toNNReal` to extend the integrand. Only values on the given interval
are used. -/
theorem ContinuousOn.tendsto_sum_tagged_sub_smul_toNNReal [CompleteSpace E]
    {f : ℝ≥0 → E} {a b : ℝ≥0} (hf : ContinuousOn f (Icc a b))
    {τ ξ : ι → ℕ → ℝ≥0}
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    (hmesh : ∀ k i, i < n k → (τ k (i + 1) : ℝ) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      ((τ k (i + 1) : ℝ) - τ k i) • f (ξ k i)) l
      (𝓝 (∫ x in (a : ℝ)..b, f x.toNNReal)) := by
  have hreal : ContinuousOn (fun x : ℝ ↦ f x.toNNReal) (Icc (a : ℝ) b) :=
    hf.comp continuous_real_toNNReal.continuousOn
      (by simpa using Real.toNNReal_monotone.mapsTo_Icc (a := (a : ℝ)) (b := (b : ℝ)))
  simpa only [Real.toNNReal_coe] using hreal.tendsto_sum_tagged_sub_smul
    (τ := fun k i ↦ (τ k i : ℝ)) (ξ := fun k i ↦ (ξ k i : ℝ))
    (fun k ↦ congrArg NNReal.toReal (h₀ k)) (fun k ↦ congrArg NNReal.toReal (hn k))
    (fun k i hi ↦ ⟨NNReal.coe_le_coe.mpr (hξ k i hi).1,
      NNReal.coe_le_coe.mpr (hξ k i hi).2⟩) hmesh hδ

/-- **Left Riemann sums on a uniform grid.** For `f` continuous on `[0, s]`, the sums
`δ ∑_{i < ⌊s/δ⌋} f (i δ)` converge to `∫₀ˢ f` as the step `δ` tends to `0` through positive
values. -/
theorem ContinuousOn.tendsto_smul_sum_range_floor [CompleteSpace E] {s : ℝ} (hs : 0 ≤ s)
    (hf : ContinuousOn f (Icc 0 s)) (hδ : ∀ᶠ k in l, 0 < δ k) (hδ0 : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ δ k • ∑ i ∈ Finset.range ⌊s / δ k⌋₊, f (i * δ k)) l
      (𝓝 (∫ x in 0..s, f x)) := by
  -- Replace `δ` by a step `δ'` that is positive everywhere and eventually equal to `δ`.
  set δ' : ι → ℝ := fun k ↦ if 0 < δ k then δ k else 1
  have hδ' (k : ι) : 0 < δ' k := by
    by_cases h : 0 < δ k <;> simp [δ', h]
  have heq : δ' =ᶠ[l] δ := hδ.mono fun k hk ↦ by simp [δ', hk]
  refine Tendsto.congr' (f₁ := fun k ↦ δ' k • ∑ i ∈ Finset.range ⌊s / δ' k⌋₊, f (i * δ' k))
    (heq.mono fun k hk ↦ by simp only [hk]) ?_
  have hq (k : ι) : (⌊s / δ' k⌋₊ : ℝ) * δ' k ≤ s :=
    (le_div_iff₀ (hδ' k)).1 (Nat.floor_le (div_nonneg hs (hδ' k).le))
  have hq' (k : ι) : s < (⌊s / δ' k⌋₊ + 1 : ℝ) * δ' k :=
    (div_lt_iff₀ (hδ' k)).1 (Nat.lt_floor_add_one _)
  have hτ (k : ι) (i : ℕ) (hi : i ≤ ⌊s / δ' k⌋₊) : min (i * δ' k) s = i * δ' k :=
    min_eq_left ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (hδ' k).le).trans (hq k))
  have htag := hf.tendsto_sum_tagged_sub_smul (l := l) (n := fun k ↦ ⌊s / δ' k⌋₊ + 1)
    (τ := fun k i ↦ min (i * δ' k) s) (ξ := fun k i ↦ i * δ' k)
    (fun k ↦ by simp [hs]) (fun k ↦ min_eq_right (by exact_mod_cast (hq' k).le))
    (fun k i hi ↦ ⟨min_le_left _ _, le_min
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (hδ' k).le)
      (by rw [← hτ k i (Nat.lt_succ_iff.1 hi)]; exact min_le_right _ _)⟩)
    (fun k i hi ↦ by
      rw [hτ k i (Nat.lt_succ_iff.1 hi)]
      have := min_le_left (((i + 1 : ℕ) : ℝ) * δ' k) s
      push_cast at this ⊢
      linarith) (hδ0.congr' heq.symm)
  -- The tagged sum exceeds the left Riemann sum by the last term `(s − ⌊s/δ⌋ δ) • f (⌊s/δ⌋ δ)`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hlast : Tendsto (fun k ↦ (s - ⌊s / δ' k⌋₊ * δ' k) • f (⌊s / δ' k⌋₊ * δ' k)) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ δ' k * M) (fun k ↦ ?_)
      (by simpa using (hδ0.congr' heq.symm).mul_const M)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hq k))]
    have := hq' k
    exact mul_le_mul (by linarith) (hM _ ⟨mul_nonneg (Nat.cast_nonneg _) (hδ' k).le, hq k⟩)
      (norm_nonneg _) (hδ' k).le
  refine (sub_zero (∫ x in 0..s, f x) ▸ htag.sub hlast).congr fun k ↦ ?_
  have he : min (((⌊s / δ' k⌋₊ + 1 : ℕ) : ℝ) * δ' k) s = s :=
    min_eq_right (by push_cast; exact (hq' k).le)
  rw [Finset.sum_range_succ, hτ k _ le_rfl, he, add_sub_cancel_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  rw [hτ k (i + 1) hi, hτ k i hi.le]
  congr 1
  push_cast
  ring

namespace TauCeti

/-- **Vanishing error of a uniform Riemann sum.** If the errors `e k i`, `i < ⌊s/δ⌋₊`, become
uniformly small, then `δ ∑_{i < ⌊s/δ⌋} e k i → 0`, since `|δ| ⌊s/δ⌋₊ ≤ |s|` for every step `δ`.
Together with `ContinuousOn.tendsto_smul_sum_range_floor` this lets a Riemann sum be perturbed by
uniformly vanishing errors. -/
theorem tendsto_smul_sum_range_floor_nhds_zero_of_norm_lt {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {s : ℝ} {e : ι → ℕ → F}
    (he : ∀ ε > 0, ∀ᶠ k in l, ∀ i < ⌊s / δ k⌋₊, ‖e k i‖ < ε) :
    Tendsto (fun k ↦ δ k • ∑ i ∈ Finset.range ⌊s / δ k⌋₊, e k i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ (he (ε / (|s| + 1)) (by positivity)).mono
    fun k hk ↦ ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
  -- The number of summands is at most `|s| / |δ|`.
  have hq : |δ k| * ⌊s / δ k⌋₊ ≤ |s| := by
    rcases le_or_gt (s / δ k) 0 with h | h
    · simp [Nat.floor_of_nonpos h]
    · calc |δ k| * ⌊s / δ k⌋₊ ≤ |δ k| * (s / δ k) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le h.le) (abs_nonneg _)
        _ = |δ k * (s / δ k)| := by rw [abs_mul, abs_of_pos h]
        _ ≤ |s| := by rw [mul_div_cancel₀ s (fun h0 ↦ by simp [h0] at h)]
  have hsum : ‖∑ i ∈ Finset.range ⌊s / δ k⌋₊, e k i‖ ≤ ⌊s / δ k⌋₊ * (ε / (|s| + 1)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi ↦
      (hk i (Finset.mem_range.1 hi)).le).trans_eq (by rw [Finset.card_range, nsmul_eq_mul]))
  calc |δ k| * ‖∑ i ∈ Finset.range ⌊s / δ k⌋₊, e k i‖
      ≤ |δ k| * (⌊s / δ k⌋₊ * (ε / (|s| + 1))) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ |s| * (ε / (|s| + 1)) := by
        rw [← mul_assoc]
        gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg s]

end TauCeti
