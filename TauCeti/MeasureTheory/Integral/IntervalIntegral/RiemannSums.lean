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

/-- Applying an operator-valued function that is continuous on the closed interval preserves
interval integrability. -/
theorem IntervalIntegrable.continuousOn_clm_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ} {a b : ℝ}
    {φ : ℝ → E →L[ℝ] F} {g : ℝ → E} (hg : IntervalIntegrable g μ a b)
    (hφ : ContinuousOn φ (uIcc a b)) :
    IntervalIntegrable (fun r ↦ φ r (g r)) μ a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hφ
  refine (hg.norm.const_mul C).mono' ?_ ?_
  · exact (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      ((hφ.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) hg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    calc ‖φ r (g r)‖ ≤ ‖φ r‖ * ‖g r‖ := (φ r).le_opNorm _
      _ ≤ C * ‖g r‖ := by gcongr; exact hC r (uIoc_subset_uIcc hr)

/-- The integrals of an interval integrable function over the cells of a grid of `[a, b]` in
nonnegative time, monotone through its final endpoint, add up to its integral over `[a, b]`. -/
theorem TauCeti.sum_integral_adjacent_intervals_of_monotoneOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ≥0} (hf : IntervalIntegrable f volume a b) {n : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Iic n)) (h₀ : τ 0 = a) (hn : τ n = b) :
    ∑ i ∈ Finset.range n, ∫ r in (τ i : ℝ)..τ (i + 1), f r = ∫ r in (a : ℝ)..b, f r := by
  have hmem i (hi : i ≤ n) : (τ i : ℝ) ∈ uIcc (a : ℝ) b := by
    have h1 : a ≤ τ i := h₀ ▸ hτ (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hi) (Nat.zero_le i)
    have h2 : τ i ≤ b := hn ▸ hτ (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi
    rw [uIcc_of_le (by exact_mod_cast h1.trans h2)]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i ↦ (τ i : ℝ)) fun i hi ↦
    hf.mono_set (uIcc_subset_uIcc (hmem i hi.le) (hmem (i + 1) hi)), h₀, hn]

/-- A function of nonnegative time that is continuous on `[c, d]` is continuous on `[c, d]` in real
time, read through `Real.toNNReal`. -/
private theorem continuousOn_toNNReal_uIcc {X : Type*} [TopologicalSpace X] {φ : ℝ≥0 → X}
    {c d : ℝ≥0} (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d)) :
    ContinuousOn (fun r : ℝ ↦ φ r.toNNReal) (uIcc (c : ℝ) d) := by
  refine hφ.comp continuous_real_toNNReal.continuousOn fun r hr ↦ ?_
  rw [uIcc_of_le (by exact_mod_cast hcd)] at hr
  exact ⟨by simpa using Real.toNNReal_le_toNNReal hr.1,
    by simpa using Real.toNNReal_le_toNNReal hr.2⟩

/-- On one cell `[c, d]`, freezing an operator-valued function at `ξ` changes the integral of
its values along `g` by at most `ε ∫_c^d ‖g‖`, where `ε` bounds the distance from `φ ξ` to the
values of `φ` on the cell. -/
private theorem norm_apply_integral_sub_integral_apply_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {φ : ℝ≥0 → E →L[ℝ] F} {g : ℝ≥0 → E} {c d ξ : ℝ≥0} {ε : ℝ} (hcd : c ≤ d)
    (hφ : ContinuousOn φ (Icc c d)) (hg : IntervalIntegrable (fun r : ℝ ↦ g r.toNNReal) volume c d)
    (hε : ∀ s ∈ Icc c d, ‖φ ξ - φ s‖ ≤ ε) :
    ‖φ ξ (∫ r in (c : ℝ)..d, g r.toNNReal) - ∫ r in (c : ℝ)..d, φ r.toNNReal (g r.toNNReal)‖ ≤
      ε * ∫ r in (c : ℝ)..d, ‖g r.toNNReal‖ := by
  rw [← (φ ξ).intervalIntegral_comp_comm hg, ← intervalIntegral.integral_sub
      (hg.continuousOn_clm_apply continuousOn_const)
      (hg.continuousOn_clm_apply (continuousOn_toNNReal_uIcc hcd hφ)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by exact_mod_cast hcd)
    (ae_of_all _ fun r hr ↦ ?_) (hg.norm.const_mul _)
  have hr' : r.toNNReal ∈ Icc c d := ⟨by simpa using Real.toNNReal_le_toNNReal hr.1.le,
    by simpa using Real.toNNReal_le_toNNReal hr.2⟩
  calc ‖φ ξ (g r.toNNReal) - φ r.toNNReal (g r.toNNReal)‖
      = ‖(φ ξ - φ r.toNNReal) (g r.toNNReal)‖ := by rw [sub_apply]
    _ ≤ ‖φ ξ - φ r.toNNReal‖ * ‖g r.toNNReal‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * ‖g r.toNNReal‖ := by gcongr; exact hε _ hr'

/-- **Tagged sums against the increments of an indefinite integral.** For an operator-valued
function `φ` continuous on `[a, b]` and an interval integrable `g`, the sums
`∑ᵢ φ (ξᵢ) (∫_{τᵢ}^{τᵢ₊₁} g)` with tags `ξᵢ ∈ [τᵢ, τᵢ₊₁]` converge to `∫_a^b φ (g)` along
vanishing-mesh partitions of `[a, b]` in nonnegative time. Only the portion of each grid through
its final endpoint needs to be ordered. -/
theorem ContinuousOn.tendsto_sum_apply_integral_toNNReal
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : ℝ≥0 → E →L[ℝ] F} {g : ℝ≥0 → E} {a b : ℝ≥0} (hφ : ContinuousOn φ (Icc a b))
    (hg : IntervalIntegrable (fun r : ℝ ↦ g r.toNNReal) volume a b)
    {l : Filter ι} {n : ι → ℕ} {τ ξ : ι → ℕ → ℝ≥0}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k)))
    (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)))
    {δ : ι → ℝ} (hmesh : ∀ k i, i < n k → (τ k (i + 1) : ℝ) - τ k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      φ (ξ k i) (∫ r in (τ k i : ℝ)..τ k (i + 1), g r.toNNReal)) l
      (𝓝 (∫ r in (a : ℝ)..b, φ r.toNNReal (g r.toNNReal))) := by
  by_cases hab : a ≤ b
  swap
  · have : IsEmpty ι := ⟨fun k ↦ hab (by
      simpa [h₀ k, hn k] using
        hτ k (mem_Iic.mpr (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _))⟩
    have hl : l = ⊥ := Subsingleton.elim _ _
    simp [hl]
  -- Grid points lie in `[a, b]`, so every cell inherits the integrability of `g`.
  have hmemN k i (hi : i ≤ n k) : τ k i ∈ Icc a b :=
    ⟨by simpa [h₀ k] using hτ k (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hi) (Nat.zero_le i),
      by simpa [hn k] using hτ k (mem_Iic.mpr hi) self_mem_Iic hi⟩
  have hmem k i (hi : i ≤ n k) : (τ k i : ℝ) ∈ uIcc (a : ℝ) b := by
    rw [uIcc_of_le (by exact_mod_cast hab)]
    exact ⟨by exact_mod_cast (hmemN k i hi).1, by exact_mod_cast (hmemN k i hi).2⟩
  have hG := hg.continuousOn_clm_apply (continuousOn_toNNReal_uIcc hab hφ)
  set V := ∫ r in (a : ℝ)..b, ‖g r.toNNReal‖
  have hV : 0 ≤ V :=
    intervalIntegral.integral_nonneg (by exact_mod_cast hab) fun _ _ ↦ norm_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (V + 1) := by positivity
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) _ hε'
  filter_upwards [(tendsto_order.1 hδ).2 η hη] with k hk
  -- On each cell the tag is within the mesh of every time, so the error is `ε' ∫ ‖g‖`.
  have hstep i (hi : i < n k) :
      ‖φ (ξ k i) (∫ r in (τ k i : ℝ)..τ k (i + 1), g r.toNNReal) -
        ∫ r in (τ k i : ℝ)..τ k (i + 1), φ r.toNNReal (g r.toNNReal)‖ ≤
        ε / (V + 1) * ∫ r in (τ k i : ℝ)..τ k (i + 1), ‖g r.toNNReal‖ := by
    have hsub : Icc (τ k i) (τ k (i + 1)) ⊆ Icc a b := fun x hx ↦
      ⟨(hmemN k i hi.le).1.trans hx.1, hx.2.trans (hmemN k (i + 1) hi).2⟩
    refine norm_apply_integral_sub_integral_apply_le
      (hτ k (mem_Iic.mpr hi.le) (mem_Iic.mpr hi) (Nat.le_succ i)) (hφ.mono hsub)
      (hg.mono_set (uIcc_subset_uIcc (hmem k i hi.le) (hmem k (i + 1) hi)))
      fun s hs ↦ ?_
    rw [← dist_eq_norm]
    refine (hosc _ (hsub (hξ k i hi)) _ (hsub hs) ?_).le
    rw [NNReal.dist_eq, ← Real.dist_eq]
    exact ((Real.dist_le_of_mem_Icc
      ⟨by exact_mod_cast (hξ k i hi).1, by exact_mod_cast (hξ k i hi).2⟩
      ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩).trans (hmesh k i hi)).trans_lt hk
  rw [dist_eq_norm, ← TauCeti.sum_integral_adjacent_intervals_of_monotoneOn hG (hτ k) (h₀ k) (hn k),
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range (n k),
        ε / (V + 1) * ∫ r in (τ k i : ℝ)..τ k (i + 1), ‖g r.toNNReal‖ :=
      norm_sum_le_of_le _ fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    _ = ε / (V + 1) * V := by
      rw [← Finset.mul_sum,
        TauCeti.sum_integral_adjacent_intervals_of_monotoneOn hg.norm (hτ k) (h₀ k) (hn k)]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

namespace TauCeti

/-- The uniform grids `j / (k + 1) * t`, `j ≤ k + 1`, of `[0, t]` in nonnegative time are
monotone partitions of `[0, t]` whose mesh `t / (k + 1)` tends to zero. -/
theorem exists_uniform_grids (t : ℝ≥0) : ∃ (grid : ℕ → ℕ → ℝ≥0) (δ : ℕ → ℝ),
    (∀ k, MonotoneOn (grid k) (Iic (k + 1))) ∧ (∀ k, grid k 0 = 0) ∧
    (∀ k, grid k (k + 1) = t) ∧ (∀ k j, j < k + 1 → (grid k (j + 1) : ℝ) - grid k j ≤ δ k) ∧
    Tendsto δ atTop (𝓝 0) := by
  refine ⟨fun k j ↦ j / (k + 1) * t, fun k ↦ t * (1 / ((k : ℝ) + 1)), fun k i _ j _ hij ↦ ?_,
    fun k ↦ by simp, fun k ↦ ?_, fun k j _ ↦ ?_, ?_⟩
  · dsimp only
    gcongr
  · simp only [Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity), one_mul]
  · simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp; ring)
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)

end TauCeti
