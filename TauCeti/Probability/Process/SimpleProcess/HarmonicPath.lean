/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.OrthogonalIncrements
public import TauCeti.Probability.Process.SimpleProcess.Basic

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Probability.Process.SimpleProcess.ElementaryPredictableSet
import TauCeti.Probability.Process.SimpleProcess.OrthogonalIncrements
import TauCeti.Topology.Order.Cadlag.MonotoneBound

/-!
# A Hilbert-valued path which only integrates real integrands

The path `harmonicPath t = ∑_{n : 1 / (n + 1) ≤ t} (n + 1)⁻¹ e_n` in `ℓ²`, where `e_n` is the
canonical basis, jumps by `(n + 1)⁻¹ e_n` at the time `1 / (n + 1)`. Seen as a deterministic
process, it separates two classes of integrands.

* Its increments are orthogonal, with `‖x b - x a‖² = ∑_{n : a < 1 / (n + 1) ≤ b} (n + 1)⁻²`. The
  elementary integrals of the real simple processes bounded by `1` are therefore bounded by
  `(π² / 6)^{1/2}`, uniformly in the time, in `ω` and in the integrand.
* The jumps are not absolutely summable. The simple processes with values in the dual of `ℓ²` which
  are bounded by `1` have, paired by evaluation, arbitrarily large elementary integrals at time `1`:
  testing the jump along `e_n` with `⟪e_n, ·⟫` for `n < N` gives the harmonic sum
  `∑_{n < N} 1 / (n + 1)`.

So for a process with values in an infinite-dimensional space, a bound on the elementary integrals
of the real integrands gives no bound on those of the dual integrands. This holds on every filtered
measurable space, since the path is deterministic.

## Main definitions

* `TauCeti.harmonicPath`: the path in `ℓ²`.
* `TauCeti.harmonicPathMeasure`: the measure `∑ n, (n + 1)⁻² δ_{1 / (n + 1)}` on `ℝ≥0`.

## Main statements

* `TauCeti.enorm_harmonicPath_sub_sq`: `‖x b - x a‖² = harmonicPathMeasure (a, b]`.
* `TauCeti.norm_harmonicPath_sub_sq`: `‖x b - x a‖²` is the increment from `a` to `b` of the
  distribution function of `harmonicPathMeasure`.
* `TauCeti.isCadlag_harmonicPath`: the path is càdlàg.
* `TauCeti.norm_integral_harmonicPath_sq_le`: the elementary integrals of real integrands are
  bounded.
* `TauCeti.exists_simpleProcess_integralEval_harmonicPath_eq`,
  `TauCeti.exists_simpleProcess_le_integralEval_harmonicPath`: those of dual integrands are not.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.15.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real TauCeti.SimpleProcess

namespace TauCeti

/-- The path `t ↦ ∑_{n : 1 / (n + 1) ≤ t} (n + 1)⁻¹ e_n` in `ℓ²`. -/
def harmonicPath (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ if ((n : ℝ≥0) + 1)⁻¹ ≤ t then ((n : ℝ) + 1)⁻¹ else 0, memℓp_gen <| by
    refine hasSum_one_div_add_one_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    split_ifs
    · simp
    · simpa using by positivity⟩

/-- The coordinates of the path. -/
theorem harmonicPath_apply (t : ℝ≥0) (n : ℕ) :
    harmonicPath t n = if ((n : ℝ≥0) + 1)⁻¹ ≤ t then ((n : ℝ) + 1)⁻¹ else 0 :=
  (rfl)

/-- The path starts at `0`. -/
@[simp]
theorem harmonicPath_zero : harmonicPath 0 = 0 := by
  ext n
  have h : ¬ ((n : ℝ≥0) + 1)⁻¹ ≤ 0 := not_le.2 (by positivity)
  simp [harmonicPath_apply, h]

/-- The coordinates of the increments of the path. -/
theorem harmonicPath_sub_apply {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    (harmonicPath b - harmonicPath a) n =
      (Ioc a b).indicator (fun _ ↦ ((n : ℝ) + 1)⁻¹) ((n : ℝ≥0) + 1)⁻¹ := by
  rw [FunLike.coe_sub, Pi.sub_apply, harmonicPath_apply, harmonicPath_apply]
  simp only [indicator_apply, mem_Ioc, ite_Ioc_eq_sub_ite_le hab]

/-- The measure `∑ n, (n + 1)⁻² δ_{1 / (n + 1)}` on `ℝ≥0`. -/
def harmonicPathMeasure : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2) • Measure.dirac ((n : ℝ≥0) + 1)⁻¹

/-- The measure of a measurable set is the sum of the `(n + 1)⁻²` for `1 / (n + 1)` in the set. -/
theorem harmonicPathMeasure_apply {s : Set ℝ≥0} (hs : MeasurableSet s) :
    harmonicPathMeasure s =
      ∑' n : ℕ, s.indicator (fun _ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2)) ((n : ℝ≥0) + 1)⁻¹ := by
  rw [harmonicPathMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  by_cases h : ((n : ℝ≥0) + 1)⁻¹ ∈ s <;> simp [Measure.dirac_apply' _ hs, h]

/-- The total mass of the measure is `π² / 6`. -/
@[simp]
theorem harmonicPathMeasure_univ : harmonicPathMeasure univ = ENNReal.ofReal (π ^ 2 / 6) := by
  rw [harmonicPathMeasure_apply .univ, ← hasSum_one_div_add_one_sq.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hasSum_one_div_add_one_sq.summable]
  simp

instance : IsFiniteMeasure harmonicPathMeasure :=
  ⟨by simp⟩

/-- The squared norms of the increments of the path are given by a measure. -/
theorem enorm_harmonicPath_sub_sq (a b : ℝ≥0) (hab : a ≤ b) :
    ‖harmonicPath b - harmonicPath a‖ₑ ^ 2 = harmonicPathMeasure (Ioc a b) := by
  have h := lp.enorm_rpow_eq_tsum (p := 2) (by simp) (harmonicPath b - harmonicPath a)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  rw [h, harmonicPathMeasure_apply measurableSet_Ioc]
  refine tsum_congr fun n ↦ ?_
  rw [harmonicPath_sub_apply hab, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  by_cases hn : ((n : ℝ≥0) + 1)⁻¹ ∈ Ioc a b <;> simp [hn, -mem_Ioc]

/-- The path has orthogonal increments. -/
theorem hasOrthogonalIncrements_harmonicPath : HasOrthogonalIncrements harmonicPath :=
  .of_enorm_sub_sq_eq_measure enorm_harmonicPath_sub_sq

/-- The distribution function of the measure is right-continuous. -/
theorem isRightContinuous_measureReal_harmonicPathMeasure :
    IsRightContinuous fun t ↦ harmonicPathMeasure.real (Iic t) := fun t ↦
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_Iic_nhdsGT ⟨t + 1, lt_add_one t, measure_ne_top _ _⟩)

/-- The squared norms of the increments of the path are the increments of the distribution function
of the measure. -/
theorem norm_harmonicPath_sub_sq {a b : ℝ≥0} (hab : a ≤ b) :
    ‖harmonicPath b - harmonicPath a‖ ^ 2 =
      harmonicPathMeasure.real (Iic b) - harmonicPathMeasure.real (Iic a) := by
  rw [norm_sub_sq_eq_measureReal enorm_harmonicPath_sub_sq hab, ← Iic_union_Ioc_eq_Iic hab,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]

/-- The path is càdlàg. -/
theorem isCadlag_harmonicPath : IsCadlag harmonicPath :=
  isCadlag_of_norm_sub_sq_le isRightContinuous_measureReal_harmonicPathMeasure
    fun _ _ hab ↦ (norm_harmonicPath_sub_sq hab).le

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- **The elementary integrals of the real integrands are bounded**: for a real simple process `V`
bounded by `C`, `‖(V ● x) t ω‖² ≤ C² π² / 6`. -/
theorem norm_integral_harmonicPath_sq_le (V : SimpleProcess ℝ 𝓕) {C : ℝ}
    (hV : ∀ t ω, ‖V t ω‖ ≤ C) (t : ℝ≥0) (ω : Ω) :
    ‖(V ●[ContinuousLinearMap.lsmul ℝ ℝ] fun t _ ↦ harmonicPath t) t ω‖ ^ 2 ≤
      C ^ 2 * (π ^ 2 / 6) := by
  have h := V.norm_integral_lsmul_le (X := fun t _ ↦ harmonicPath t) (ω := ω)
    enorm_harmonicPath_sub_sq (t := t) fun s _ ↦ hV s ω
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, norm_sub_sq_eq_measureReal enorm_harmonicPath_sub_sq bot_le]
  gcongr
  refine (measureReal_mono (subset_univ _)).trans_eq ?_
  rw [measureReal_def, harmonicPathMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- The dual integrand `⟪e_n, ·⟫ 1_{(1 / (n + 2), 1 / (n + 1)]}`. -/
private def dualStep (𝓕 : Filtration ℝ≥0 mΩ) (n : ℕ) :
    SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕 :=
  (ElementaryPredictableSet.IocProd ((n : ℝ≥0) + 2)⁻¹ ((n : ℝ≥0) + 1)⁻¹
    (@MeasurableSet.univ _ (𝓕 _))).indicator (innerSL ℝ (lp.single 2 n (1 : ℝ)))

private theorem dualStep_apply (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    dualStep 𝓕 n t ω = (Ioc ((n : ℝ≥0) + 2)⁻¹ ((n : ℝ≥0) + 1)⁻¹).indicator
      (fun _ ↦ innerSL ℝ (lp.single 2 n (1 : ℝ))) t := by
  rw [dualStep, ElementaryPredictableSet.indicator_apply, ElementaryPredictableSet.coe_IocProd]
  by_cases h : t ∈ Ioc ((n : ℝ≥0) + 2)⁻¹ ((n : ℝ≥0) + 1)⁻¹ <;> simp [h, -mem_Ioc]

/-- The elementary integral at time `1` of the `n`-th dual step is the size of the `n`-th jump. -/
private theorem integralEval_dualStep (n : ℕ) (ω : Ω) :
    (dualStep 𝓕 n ●L fun t _ ↦ harmonicPath t) 1 ω = ((n : ℝ) + 1)⁻¹ := by
  have h₁ : ((n : ℝ≥0) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have h₂ : ((n : ℝ≥0) + 2)⁻¹ < ((n : ℝ≥0) + 1)⁻¹ := by gcongr; norm_num
  rw [SimpleProcess.integralEval, dualStep, ElementaryPredictableSet.integral_indicator_apply,
    ElementaryPredictableSet.I_IocProd, ite_eq_left h₂.le, Finset.sum_singleton]
  simp only [ElementaryPredictableSet.set_IocProd, h₂.le, true_and, ite_true, indicator_univ,
    min_eq_left h₁, min_eq_left (h₂.le.trans h₁), ContinuousLinearMap.id_apply, innerSL_apply_apply,
    lp.inner_single_left, harmonicPath_sub_apply h₂.le]
  simp [h₂]

/-- **The elementary integrals of the dual integrands are harmonic sums**: for every `N` there is a
simple process `V` with values in the dual of `ℓ²`, bounded by `1`, whose elementary integral
against the path at time `1`, paired by evaluation, is `∑_{n < N} 1 / (n + 1)`. -/
theorem exists_simpleProcess_integralEval_harmonicPath_eq (𝓕 : Filtration ℝ≥0 mΩ) (N : ℕ) :
    ∃ V : SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕, (∀ t ω, ‖V t ω‖ ≤ 1) ∧
      ∀ ω, (V ●L fun t _ ↦ harmonicPath t) 1 ω = ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
  -- the process at rank `N` vanishes before the next step, so that the steps do not overlap
  suffices h : ∃ V : SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕, (∀ t ω, ‖V t ω‖ ≤ 1) ∧
      (∀ t ≤ ((N : ℝ≥0) + 1)⁻¹, ∀ ω, V t ω = 0) ∧
      ∀ ω, (V ●L fun t _ ↦ harmonicPath t) 1 ω = ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ by
    obtain ⟨V, hV, -, hV_eq⟩ := h
    exact ⟨V, hV, hV_eq⟩
  induction N with
  | zero => exact ⟨0, by simp, by simp, by simp [SimpleProcess.integralEval]⟩
  | succ N ih =>
    obtain ⟨V, hV, hV_zero, hV_eq⟩ := ih
    have hN : ((N + 1 : ℕ) + 1 : ℝ≥0)⁻¹ = ((N : ℝ≥0) + 2)⁻¹ := by push_cast; ring_nf
    have hlt : ((N : ℝ≥0) + 2)⁻¹ ≤ ((N : ℝ≥0) + 1)⁻¹ := by gcongr; norm_num
    refine ⟨V + dualStep 𝓕 N, fun t ω ↦ ?_, fun t ht ω ↦ ?_, fun ω ↦ ?_⟩
    · rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply]
      rcases le_or_gt t ((N : ℝ≥0) + 1)⁻¹ with ht | ht
      · rw [hV_zero t ht, zero_add, dualStep_apply]
        refine (norm_indicator_le_norm_self _ _).trans ?_
        simp [lp.norm_single]
      · rw [dualStep_apply, indicator_of_notMem fun h ↦ (mem_Ioc.1 h).2.not_gt ht, add_zero]
        exact hV t ω
    · rw [hN] at ht
      rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, hV_zero t (ht.trans hlt),
        dualStep_apply, indicator_of_notMem fun h ↦ (mem_Ioc.1 h).1.not_ge ht, add_zero]
    · rw [SimpleProcess.integralEval, SimpleProcess.integral_add_left, Pi.add_apply, Pi.add_apply,
        Finset.sum_range_succ, ← hV_eq ω, ← integralEval_dualStep (𝓕 := 𝓕) N ω]

/-- **The elementary integrals of the dual integrands are unbounded**: there are simple processes
with values in the dual of `ℓ²`, bounded by `1`, whose elementary integrals against the path at time
`1`, paired by evaluation, are everywhere larger than any given constant. -/
theorem exists_simpleProcess_le_integralEval_harmonicPath (𝓕 : Filtration ℝ≥0 mΩ) (C : ℝ) :
    ∃ V : SimpleProcess (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) 𝓕, (∀ t ω, ‖V t ω‖ ≤ 1) ∧
      ∀ ω, C ≤ (V ●L fun t _ ↦ harmonicPath t) 1 ω := by
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop C).exists
  obtain ⟨V, hV, hV_eq⟩ := exists_simpleProcess_integralEval_harmonicPath_eq 𝓕 N
  exact ⟨V, hV, fun ω ↦ by simpa [hV_eq ω] using hN⟩

end TauCeti
