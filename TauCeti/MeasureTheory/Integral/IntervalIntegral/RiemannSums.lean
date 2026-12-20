/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/-!
# Tagged sums for the interval integral

Tagged sums of a continuous Banach-space-valued function converge to its interval integral
along arbitrary vanishing-mesh partitions. Repeated dates, empty partitions and either endpoint
as tag are allowed. This specializes
`MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc` to the signed measure associated to
restricted Lebesgue measure. In stochastic change-of-variables arguments it identifies the ordinary
time term after centering the quadratic increments.

The left Riemann sums `δ ∑_{i < ⌊s/δ⌋} f (i δ)` on the uniform grid of step `δ` are the special
case `ContinuousOn.tendsto_smul_sum_range_floor`; they arise when a lattice approximation with
mesh `δ → 0` is summed along a coordinate direction. Uniformly vanishing errors in the summands
do not change the limit (`TauCeti.tendsto_smul_sum_range_floor_of_norm_lt`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal

/-- Tagged Riemann sums for a continuous function converge to its interval integral.
Only the portion of each grid through its final endpoint needs to be ordered. -/
theorem ContinuousOn.tendsto_sum_tagged_sub_smul
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k)))
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      (τ k (i + 1) - τ k i) • f (ξ k i)) l (𝓝 (∫ x in a..b, f x)) := by
  by_cases hab : a ≤ b
  swap
  · have : IsEmpty ι := ⟨fun k ↦ hab (by
      simpa [h₀ k, hn k] using
        hτ k (mem_Iic.mpr (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _))⟩
    have hl : l = ⊥ := Subsingleton.elim _ _
    simp [hl]
  -- Regard finite Lebesgue measure as a real vector measure, then identify its integral.
  let ν := volume.restrict (Ioc a b)
  let μ := ν.toSignedMeasure
  have : IsFiniteMeasure μ.variation := by
    rw [Measure.variation_toSignedMeasure]
    infer_instance
  let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hcap k : Monotone (fun i ↦ τ k (min i (n k))) := fun i j hij ↦
    hτ k (mem_Iic.mpr (min_le_right _ _)) (mem_Iic.mpr (min_le_right _ _))
      (min_le_min_right _ hij)
  have h := VectorMeasure.tendsto_sum_tagged_Ioc (μ := μ) (B := B)
    (n := n) (ξ := ξ) hf hcap (by simpa using h₀) (by simpa using hn)
    (fun k i hi ↦ by
      simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hξ k i hi)
    (fun k i hi ↦ by
      simpa [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hmesh k i hi) hδ
  have hμ (k : ι) (i : ℕ) (hi : i < n k) :
      μ (Ioc (τ k i) (τ k (i + 1))) = τ k (i + 1) - τ k i := by
    have hleft : a ≤ τ k i := by
      simpa [h₀ k] using
        hτ k (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hi.le) (Nat.zero_le _)
    have hright : τ k (i + 1) ≤ b := by simpa [hn k] using hτ k (mem_Iic.mpr hi) self_mem_Iic hi
    have hstep := hτ k (mem_Iic.mpr hi.le) (mem_Iic.mpr hi) (Nat.le_succ i)
    simp only [μ, Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, ν, Measure.real,
      Measure.restrict_apply measurableSet_Ioc]
    rw [inter_eq_left.mpr (Ioc_subset_Ioc hleft hright), Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hstep)]
  have heq : (∫ᵛ x in Ioc a b, f x ∂[B; μ]) = ∫ x in a..b, f x := by
    rw [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc]
    simp only [ν, Measure.restrict_restrict measurableSet_Ioc, inter_self,
      ← intervalIntegral.integral_of_le hab]
  rw [heq] at h
  refine h.congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.mp hi
  simp [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), hμ k i hi, B]

/-- Tagged Riemann sums on nonnegative time converge to the real interval integral,
using `Real.toNNReal` to extend the integrand. Only values on the given interval are used. -/
theorem ContinuousOn.tendsto_sum_tagged_sub_smul_toNNReal
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ≥0 → E} {a b : ℝ≥0} (hf : ContinuousOn f (Icc a b))
    {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ≥0}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k)))
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → (τ k (i + 1) : ℝ) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      ((τ k (i + 1) : ℝ) - τ k i) • f (ξ k i)) l
      (𝓝 (∫ x in (a : ℝ)..b, f x.toNNReal)) := by
  have hreal : ContinuousOn (fun x : ℝ ↦ f x.toNNReal) (Icc (a : ℝ) b) :=
    hf.comp continuous_real_toNNReal.continuousOn
      (by simpa using Real.toNNReal_monotone.mapsTo_Icc (a := (a : ℝ)) (b := (b : ℝ)))
  simpa only [Real.toNNReal_coe] using hreal.tendsto_sum_tagged_sub_smul
    (τ := fun k i ↦ (τ k i : ℝ)) (ξ := fun k i ↦ (ξ k i : ℝ))
    (fun k i hi j hj hij ↦ NNReal.coe_le_coe.mpr (hτ k hi hj hij))
    (fun k ↦ congrArg NNReal.toReal (h₀ k)) (fun k ↦ congrArg NNReal.toReal (hn k))
    (fun k i hi ↦ ⟨NNReal.coe_le_coe.mpr (hξ k i hi).1,
      NNReal.coe_le_coe.mpr (hξ k i hi).2⟩) hmesh hδ

/-- **Left Riemann sums on a uniform grid.** For `f` continuous on `[0, s]`, the sums
`δ ∑_{i < ⌊s/δ⌋} f (i δ)` converge to `∫₀ˢ f` as the step `δ` tends to `0` through positive
values. -/
theorem ContinuousOn.tendsto_smul_sum_range_floor
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {s : ℝ} (hs : 0 ≤ s) (hf : ContinuousOn f (Icc 0 s))
    {l : Filter ι} {δ : ι → ℝ} (hδ : ∀ᶠ k in l, 0 < δ k) (hδ0 : Tendsto δ l (𝓝 0)) :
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
    (fun k ↦ Monotone.monotoneOn (fun (i j : ℕ) hij ↦ min_le_min_right _
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hδ' k).le)) _)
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
theorem tendsto_smul_sum_range_floor_of_norm_lt {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℝ} {l : Filter ι} {δ : ι → ℝ} {e : ι → ℕ → E}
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
