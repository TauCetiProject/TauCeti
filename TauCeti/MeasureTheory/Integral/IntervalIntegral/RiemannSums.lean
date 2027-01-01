/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Order.Interval.Set.Subdivision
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

Let `φ` be a `C¹` function on a Banach space, `γ` a primitive of `V` and `h` a continuous path. The
sums of the changes of `φ` when `γ` moves over a cell and `h` is kept at its value at the right end
of the cell converge to `∫ Dφ(γ + h) V` (`ContinuousOn.tendsto_sum_comp_add_sub_comp_add`).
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

section Curve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : F → ℝ} {γ V h : ℝ → F}

/-- On one grid, the sum of the changes of `φ` along `γ` differs from `∫ₐᵇ Dφ(γ + h) V` by at most
`ρ ∫ₐᵇ ‖V‖`, if on each cell replacing `h` by its value at the right end changes `Dφ` by at most
`ρ`. -/
private theorem norm_sum_comp_add_sub_integral_le [CompleteSpace F] (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (hφ : ContDiff ℝ 1 φ) (hV : IntervalIntegrable V volume a b)
    (hγ : ∀ x ∈ Icc a b, γ x = γ a + ∫ u in a..x, V u) (hγc : ContinuousOn γ (Icc a b))
    {N : ℕ} {s : ℕ → ℝ} (hs : MonotoneOn s (Iic N)) (h₀ : s 0 = a) (hN : s N = b) {ρ : ℝ}
    (hρ : ∀ i < N, ∀ x ∈ Ioc (s i) (s (i + 1)),
      ‖fderiv ℝ φ (γ x + h (s (i + 1))) - fderiv ℝ φ (γ x + h x)‖ ≤ ρ) :
    ‖∑ i ∈ Finset.range N, (φ (γ (s (i + 1)) + h (s (i + 1))) - φ (γ (s i) + h (s (i + 1)))) -
      ∫ x in a..b, fderiv ℝ φ (γ x + h x) (V x)‖ ≤ ρ * ∫ x in a..b, ‖V x‖ := by
  have hint {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (fun x ↦ fderiv ℝ φ (γ x + g x) (V x)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hV ⊢
    exact hV.continuousOn_clm_apply
      ((hφ.continuous_fderiv one_ne_zero).comp_continuousOn (hγc.add hg)) isCompact_Icc
  have hcell {i : ℕ} (hi : i < N) : a ≤ s i ∧ s i ≤ s (i + 1) ∧ s (i + 1) ≤ b :=
    ⟨(hs.mem_Icc_of_map_zero_of_map_last h₀ hN hi.le).1,
      hs (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ,
      (hs.mem_Icc_of_map_zero_of_map_last h₀ hN hi).2⟩
  have hsub {i : ℕ} (hi : i < N) : uIcc (s i) (s (i + 1)) ⊆ uIcc a b := by
    rw [uIcc_of_le (hcell hi).2.1, uIcc_of_le hab]
    exact Icc_subset_Icc (hcell hi).1 (hcell hi).2.2
  have hsum {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
      ∑ i ∈ Finset.range N, ∫ x in s i..s (i + 1), g x = ∫ x in a..b, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := s)
      fun i hi ↦ hg.mono_set (hsub hi), h₀, hN]
  rw [← hsum (hint hh), ← hsum hV.norm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  have hc := hint (g := fun _ ↦ h (s (i + 1))) continuousOn_const
  -- The curve `γ` shifted by the value of `h` at the right end of the cell is a primitive of `V`.
  have hFTC := hV.integral_fderiv_apply_eq_sub_of_eq_add_integral
    (γ := fun x ↦ γ x + h (s (i + 1))) (fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      rw [hγ x hx, add_right_comm]) hφ (hsub hi left_mem_uIcc) (hsub hi right_mem_uIcc)
  rw [← hFTC,
    ← intervalIntegral.integral_sub (hc.mono_set (hsub hi)) ((hint hh).mono_set (hsub hi)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (hcell hi).2.1 (.of_forall fun x hx ↦ ?_)
    ((hV.norm.mono_set (hsub hi)).const_mul ρ)
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hρ i hi x hx)

/-- **Changes along an absolutely continuous curve with a moving base point.** Let `γ` be a
primitive of `V` on `[a, b]` with values in a Banach space, let `h` be a continuous path and let `φ`
be of class `C¹`. Along grids of `[a, b]` with vanishing mesh, the sums of the changes of `φ` when
`γ` moves over a cell and `h` is kept at its value at the right end of the cell converge to
`∫ₐᵇ Dφ(γ + h) V`. The path `h` need not have bounded variation. -/
theorem ContinuousOn.tendsto_sum_comp_add_sub_comp_add [CompleteSpace F]
    (hh : ContinuousOn h (Icc a b)) (hφ : ContDiff ℝ 1 φ) (hV : IntervalIntegrable V volume a b)
    (hγ : ∀ x ∈ Icc a b, γ x = γ a + ∫ u in a..x, V u)
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
      (φ (γ (τ k (i + 1)) + h (τ k (i + 1))) - φ (γ (τ k i) + h (τ k (i + 1))))) l
      (𝓝 (∫ x in a..b, fderiv ℝ φ (γ x + h x) (V x))) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · simp [filter_eq_bot_of_isEmpty l]
  have hab : a ≤ b := by
    simpa only [h₀, hn] using hτ k₀ (mem_Iic.2 (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _)
  have hγc := TauCeti.intervalIntegral.continuousOn_of_forall_eq_add_integral hab γ hV hγ
  -- `Dφ (γ x + h y)` is uniformly continuous in `(x, y)`.
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ φ (γ p.1 + h p.2)) (Icc a b ×ˢ Icc a b) :=
    (hφ.continuous_fderiv one_ne_zero).comp_continuousOn
      ((hγc.comp continuousOn_fst fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.1).add
        (hh.comp continuousOn_snd fun _ (hp : _ ∈ Icc a b ×ˢ Icc a b) ↦ hp.2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < (∫ x in a..b, ‖V x‖) + 1 := by
    have := intervalIntegral.integral_nonneg (μ := volume) hab fun x _ ↦ norm_nonneg (V x)
    positivity
  obtain ⟨η, hη, hGη⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG)
    (ε / ((∫ x in a..b, ‖V x‖) + 1)) (by positivity)
  filter_upwards [hδ.eventually_le_const hη] with k hk
  rw [dist_eq_norm]
  refine (norm_sum_comp_add_sub_integral_le hab hh hφ hV hγ hγc (hτ k) (h₀ k) (hn k)
    (ρ := ε / ((∫ x in a..b, ‖V x‖) + 1)) fun i hi x hx ↦ ?_).trans_lt ?_
  · have hr := (hτ k).mem_Icc_of_map_zero_of_map_last (h₀ k) (hn k) hi
    have hl := (hτ k).mem_Icc_of_map_zero_of_map_last (h₀ k) (hn k) hi.le
    have hxab : x ∈ Icc a b := ⟨hl.1.trans hx.1.le, hx.2.trans hr.2⟩
    rw [← dist_eq_norm]
    refine hGη (x, τ k (i + 1)) ⟨hxab, hr⟩ (x, x) ⟨hxab, hxab⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 hx.2)]
    exact (sub_le_sub_left hx.1.le _).trans ((hmesh k i hi).trans hk)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε

end Curve
