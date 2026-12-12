/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/-!
# Tagged sums for the interval integral

Tagged sums of a continuous Banach-space-valued function converge to its interval integral
along arbitrary vanishing-mesh partitions. Repeated dates, empty partitions and either endpoint
as tag are allowed. This specializes
`MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc` to the signed measure associated to
restricted Lebesgue measure. In stochastic change-of-variables arguments it identifies the ordinary
time term after centering the quadratic increments.

For an operator-valued function `φ` continuous on `[a, b]` and an interval integrable `g`, the
tagged sums `∑ᵢ φ (ξᵢ) (∫_{τᵢ}^{τᵢ₊₁} g)` converge to `∫_a^b φ (g)`
(`ContinuousOn.tendsto_sum_apply_integral`). These are the drift sums in Itô's formula for a
process with an absolutely continuous drift.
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

/-- **Tagged sums against the increments of an indefinite integral.** For an operator-valued
function `φ` continuous on `[a, b]` and an interval integrable `g`, the sums
`∑ᵢ φ (ξᵢ) (∫_{τᵢ}^{τᵢ₊₁} g)` with tags `ξᵢ ∈ [τᵢ, τᵢ₊₁]` converge to `∫_a^b φ (g)` along
vanishing-mesh partitions of `[a, b]`. Only the portion of each grid through its final endpoint
needs to be ordered. -/
theorem ContinuousOn.tendsto_sum_apply_integral
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure ℝ} {φ : ℝ → E →L[ℝ] F} {g : ℝ → E} {a b : ℝ} (hφ : ContinuousOn φ (Icc a b))
    (hg : IntervalIntegrable g μ a b)
    {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k)))
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), φ (ξ k i) (∫ r in τ k i..τ k (i + 1), g r ∂μ)) l
      (𝓝 (∫ r in a..b, φ r (g r) ∂μ)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · exact tendsto_of_isEmpty
  -- Grid points lie in `[a, b]`, so every cell inherits the integrability of `g`.
  have hmem k i (hi : i ≤ n k) : τ k i ∈ Icc a b := by
    simpa only [h₀ k, hn k] using ((hτ k).mono Icc_subset_Iic_self).mapsTo_Icc ⟨i.zero_le, hi⟩
  have hab : a ≤ b := (hmem k₀ 0 (Nat.zero_le _)).1.trans (hmem k₀ 0 (Nat.zero_le _)).2
  have hG := hg.continuousOn_clm_apply (by rwa [uIcc_of_le hab])
  set V := ∫ r in a..b, ‖g r‖ ∂μ
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (V + 1) := by positivity
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) _ hε'
  filter_upwards [(tendsto_order.1 hδ).2 η hη] with k hk
  -- On each cell the tag is within the mesh of every time, so the error is `ε' ∫ ‖g‖`.
  have hstep i (hi : i < n k) :
      ‖φ (ξ k i) (∫ r in τ k i..τ k (i + 1), g r ∂μ) - ∫ r in τ k i..τ k (i + 1), φ r (g r) ∂μ‖ ≤
        ε / (V + 1) * ∫ r in τ k i..τ k (i + 1), ‖g r‖ ∂μ := by
    have hsub : Icc (τ k i) (τ k (i + 1)) ⊆ Icc a b := fun x hx ↦
      ⟨(hmem k i hi.le).1.trans hx.1, hx.2.trans (hmem k (i + 1) hi).2⟩
    refine TauCeti.intervalIntegral.norm_apply_integral_sub_integral_apply_le
      (hτ k (mem_Iic.mpr hi.le) (mem_Iic.mpr hi) (Nat.le_succ i)) (hφ.mono hsub)
      (hg.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (hmem k i hi.le))
        (Icc_subset_uIcc (hmem k (i + 1) hi))))
      fun s hs ↦ ?_
    rw [← dist_eq_norm]
    exact (hosc _ (hsub (hξ k i hi)) _ (hsub hs)
      (((Real.dist_le_of_mem_Icc (hξ k i hi) hs).trans (hmesh k i hi)).trans_lt hk)).le
  rw [dist_eq_norm, ← TauCeti.intervalIntegral.sum_integral_adjacent_intervals_of_monotoneOn hG
    (hτ k) (h₀ k) (hn k), ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range (n k), ε / (V + 1) * ∫ r in τ k i..τ k (i + 1), ‖g r‖ ∂μ :=
      norm_sum_le_of_le _ fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    _ = ε / (V + 1) * V := by
      rw [← Finset.mul_sum, TauCeti.intervalIntegral.sum_integral_adjacent_intervals_of_monotoneOn
        hg.norm (hτ k) (h₀ k) (hn k)]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
