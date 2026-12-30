/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Exhaustion
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Geometry.Manifold.SmoothApprox.Lp
import TauCeti.Topology.MetricSpace.Pseudo.ClosedBall

/-!
# Smooth approximation in `Lᵖ` with control of the support

Mathlib's `MeasureTheory.MemLp.exist_eLpNorm_sub_le` approximates a function in `Lᵖ`, `p < ∞`, by
smooth compactly supported functions, with no control on where the approximants live. If the
function vanishes off a closed set `s`, the approximants can be taken to be supported in any
neighbourhood `t` of `s`, for example a closed thickening `Metric.cthickening δ s` with `δ > 0`.
This is the case of the model space `𝓘(ℝ, E)` of the manifold statement
`MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le`.

Such support control is what is needed to pass a statement about an operator off the support of
its argument from smooth functions to all of `Lᵖ`.

The approximants can moreover be taken to be smooth *tensors*: finite sums
`x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real functions `ψ j` times vectors `v j` of
the target space. A bounded operator on scalar functions acts on such sums through its action on
each `ψ j`, so these sums are the natural core on which a scalar operator is compared with its
extension to Banach-valued functions. Since all the approximants of a function cut off to a ball
can be supported in one larger ball, where the `Lᵇ` norm controls every smaller `Lᵃ` norm by
Hölder's inequality, a single sequence of smooth tensors approximates a function in `Lᵃ ∩ Lᵇ` in
both norms at once.

## Main results

* `MeasureTheory.MemLp.exist_contDiff_tsupport_subset_eLpNorm_sub_le`: smooth approximation in
  `Lᵖ` with support in a prescribed neighbourhood.
* `MeasureTheory.MemLp.exists_seq_contDiff_tsupport_subset_tendsto_eLpNorm_sub`: the sequential
  form of this approximation.
* `MeasureTheory.MemLp.exists_sum_smul_tsupport_subset_eLpNorm_sub_lt`: approximation by smooth
  tensors with support in a prescribed neighbourhood.
* `MeasureTheory.MemLp.exists_sum_smul_tsupport_subset_eLpNorm_sub_lt_of_le`: for a neighbourhood
  of finite measure and any given `a ≤ b`, the approximants can also be taken small in `Lᵃ`.
* `MeasureTheory.MemLp.exists_sum_smul_eLpNorm_sub_lt_of_memLp` and its sequential form
  `MeasureTheory.MemLp.exists_seq_sum_smul_tendsto_eLpNorm_sub_of_memLp`: simultaneous
  approximation in `Lᵃ` and `Lᵇ`, `a ≤ b`, `1 ≤ b < ∞`, by smooth tensors.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace MeasureTheory.MemLp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- A function in `Lᵖ`, `1 ≤ p < ∞`, vanishing almost everywhere off a closed set `s` is the
`Lᵖ` limit of smooth compactly supported functions supported in `t`, for any neighbourhood `t`
of `s`. -/
theorem exist_contDiff_tsupport_subset_eLpNorm_sub_le {p : ENNReal} (hp : p ≠ ⊤) (hp₁ : 1 ≤ p)
    {f : E → F} (hf : MemLp f p μ) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s)
    (hfs : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ t ∧
      eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hgc, hgt, hfg⟩ := hf.exists_contMDiff_tsupport_subset_eLpNorm_sub_le 𝓘(ℝ, E) hp hp₁
    hs ht hfs (ENNReal.ofReal_pos.2 hε).ne'
  exact ⟨g, hgc, contMDiff_iff_contDiff.1 g.contMDiff, hgt, hfg⟩

/-- A function in `Lᵖ`, `1 ≤ p < ∞`, vanishing almost everywhere off a closed set `s` is the `Lᵖ`
limit of a sequence of smooth compactly supported functions supported in `t`, for any neighbourhood
`t` of `s`. -/
theorem exists_seq_contDiff_tsupport_subset_tendsto_eLpNorm_sub {p : ENNReal} (hp : p ≠ ⊤)
    (hp₁ : 1 ≤ p) {f : E → F} (hf : MemLp f p μ) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s)
    (hfs : ∀ᵐ y ∂μ, y ∉ s → f y = 0) :
    ∃ g : ℕ → E → F, (∀ n, HasCompactSupport (g n)) ∧ (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, tsupport (g n) ⊆ t) ∧ Tendsto (fun n ↦ eLpNorm (g n - f) p μ) atTop (𝓝 0) := by
  choose g hgc hg hgt hgf using fun n : ℕ ↦
    hf.exist_contDiff_tsupport_subset_eLpNorm_sub_le hp hp₁ hs ht hfs
      (Nat.one_div_pos_of_nat (n := n))
  refine ⟨g, hgc, hg, hgt, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) fun n ↦ (eLpNorm_sub_comm _ _ _ _).trans_le (hgf n)⟩
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat

/-- The indicator `x ↦ 1_A(x) c` of a set `A ⊆ s` of finite measure is approximated in `Lᵇ` by a
single tensor `x ↦ ψ x • c`, with `ψ` smooth and supported in a neighbourhood `t` of `s`. -/
private theorem exists_contDiff_smul_eLpNorm_indicator_sub_lt {b : ℝ≥0∞} (hb : 1 ≤ b)
    (hb_top : b ≠ ⊤) {s t A : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s) (hA : MeasurableSet A)
    (hμA : μ A ≠ ⊤) (hAs : A ⊆ s) (c : F) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ t ∧
      eLpNorm (A.indicator (fun _ ↦ c) - fun x ↦ ψ x • c) b μ < ε := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simpa using hε.bot_lt⟩
  obtain ⟨r, -, hr0, hr⟩ :=
    ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.div_pos hε (eNorm_ne_top (x := c)))
  obtain ⟨ψ, hψc, hψd, hψt, hψ⟩ := (memLp_indicator_const b hA.nullMeasurableSet (1 : ℝ)
    (.inr hμA)).exist_contDiff_tsupport_subset_eLpNorm_sub_le hb_top hb hs ht
      (ae_of_all _ fun x hx ↦ indicator_of_notMem (fun h ↦ hx (hAs h)) _)
      (ENNReal.ofReal_pos.1 hr0)
  refine ⟨ψ, hψd, hψc, hψt, ?_⟩
  have heq : (A.indicator fun _ ↦ c) - (fun x ↦ ψ x • c) =
      fun x ↦ ((A.indicator fun _ ↦ (1 : ℝ)) - ψ) x • c := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx, sub_smul]
  rw [heq, ((aestronglyMeasurable_const.indicator hA).sub
    hψd.continuous.aestronglyMeasurable).eLpNorm_smul_const]
  calc eLpNorm ((A.indicator fun _ ↦ (1 : ℝ)) - ψ) b μ * ‖c‖ₑ ≤ ENNReal.ofReal r * ‖c‖ₑ := by
        gcongr
    _ < ε / ‖c‖ₑ * ‖c‖ₑ := ENNReal.mul_lt_mul_left (eNorm_ne_zero.2 hc) eNorm_ne_top hr
    _ = ε := ENNReal.div_mul_cancel (eNorm_ne_zero.2 hc) eNorm_ne_top

/-- The restriction to a closed set `s` of a simple function in `Lᵇ` is approximated in `Lᵇ` by
finite sums of tensors `x ↦ ψ x • v` with `ψ` smooth and supported in a neighbourhood `t` of
`s`. -/
private theorem exists_sum_smul_eLpNorm_indicator_simpleFunc_sub_lt {b : ℝ≥0∞} (hb : 1 ≤ b)
    (hb_top : b ≠ ⊤) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s) (g : SimpleFunc E F)
    (hg : MemLp g b μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → E → ℝ) (v : Fin n → F),
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ t) ∧
      eLpNorm (s.indicator g - fun x ↦ ∑ j, ψ j x • v j) b μ < ε := by
  induction g using SimpleFunc.induction generalizing ε with
  | @const c A hA =>
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, finZeroElim, finZeroElim, finZeroElim, by simpa using hε.bot_lt⟩
    have hμA : μ (s ∩ A) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt
      (SimpleFunc.measure_lt_top_of_memLp_indicator hb_top hc hA
        hg)).ne
    obtain ⟨ψ, hψd, hψc, hψt, hψ⟩ := exists_contDiff_smul_eLpNorm_indicator_sub_lt (μ := μ) hb
      hb_top hs ht (hs.measurableSet.inter hA) hμA inter_subset_left c hε
    refine ⟨1, fun _ ↦ ψ, fun _ ↦ c, fun _ ↦ ⟨hψd, hψc, hψt⟩, ?_⟩
    convert hψ using 3
    · ext x
      by_cases hxs : x ∈ s <;> by_cases hxA : x ∈ A <;> simp [hxs, hxA]
    · simp
  | @add f g hfg hf hg' =>
    rw [FunLike.coe_add, memLp_add_of_disjoint hfg f.aestronglyMeasurable] at hg
    obtain ⟨n, ψ, v, hψ, hf⟩ := hf hg.1 (ENNReal.half_pos hε).ne'
    obtain ⟨m, ψ', v', hψ', hg'⟩ := hg' hg.2 (ENNReal.half_pos hε).ne'
    refine ⟨n + m, Fin.append ψ ψ', Fin.append v v', Fin.addCases (by simpa using hψ)
      (by simpa using hψ'), ?_⟩
    have heq : s.indicator ⇑(f + g) - (fun x ↦ ∑ j, Fin.append ψ ψ' j x • Fin.append v v' j) =
        (s.indicator f - fun x ↦ ∑ j, ψ j x • v j) +
          (s.indicator g - fun x ↦ ∑ j, ψ' j x • v' j) := by
      ext x
      simp only [Pi.sub_apply, Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        FunLike.coe_add, indicator_add']
      abel
    rw [heq]
    calc _ ≤ _ := eLpNorm_add_le hb
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hf hg'
      _ = ε := ENNReal.add_halves ε

/-- A function in `Lᵇ`, `1 ≤ b < ∞`, vanishing almost everywhere off a closed set `s` is
approximated in `Lᵇ` by finite sums `x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real
functions `ψ j` times vectors `v j`, where every `ψ j` is supported in a prescribed neighbourhood
`t` of `s`. -/
theorem exists_sum_smul_tsupport_subset_eLpNorm_sub_lt {b : ℝ≥0∞} (hb : 1 ≤ b) (hb_top : b ≠ ⊤)
    {f : E → F} (hf : MemLp f b μ) {s t : Set E} (hs : IsClosed s) (ht : t ∈ 𝓝ˢ s)
    (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → E → ℝ) (v : Fin n → F),
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ t) ∧
      eLpNorm (f - fun x ↦ ∑ j, ψ j x • v j) b μ < ε := by
  obtain ⟨g, hfg, hg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hb_top (ENNReal.half_pos hε).ne'
  obtain ⟨n, ψ, v, hψ, hgu⟩ := exists_sum_smul_eLpNorm_indicator_simpleFunc_sub_lt hb hb_top hs ht
    g hg (ENNReal.half_pos hε).ne'
  refine ⟨n, ψ, v, hψ, ?_⟩
  have heq : f - (fun x ↦ ∑ j, ψ j x • v j) =ᵐ[μ]
      s.indicator (f - ⇑g) + (s.indicator g - fun x ↦ ∑ j, ψ j x • v j) := by
    filter_upwards [hfs] with x hx
    by_cases hxs : x ∈ s <;> simp [hxs, hx]
  rw [eLpNorm_congr_ae heq]
  calc _ ≤ _ := eLpNorm_add_le hb
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add
      ((MeasureTheory.eLpNorm_indicator_le _ hs.measurableSet.nullMeasurableSet).trans_lt hfg) hgu
    _ = ε := ENNReal.add_halves ε

/-- A function in `Lᵇ`, `1 ≤ b < ∞`, vanishing almost everywhere off a closed set `s` is
approximated simultaneously in `Lᵃ`, for any `a ≤ b`, and in `Lᵇ` by finite sums
`x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real functions `ψ j` times vectors `v j`,
where every `ψ j` is supported in a prescribed neighbourhood `t` of `s` of finite measure. -/
theorem exists_sum_smul_tsupport_subset_eLpNorm_sub_lt_of_le {a b : ℝ≥0∞} (hab : a ≤ b)
    (hb : 1 ≤ b) (hb_top : b ≠ ⊤) {f : E → F} (hf : MemLp f b μ) {s t : Set E} (hs : IsClosed s)
    (ht : t ∈ 𝓝ˢ s) (hμt : μ t ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → E → ℝ) (v : Fin n → F),
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ t) ∧
      eLpNorm (f - fun x ↦ ∑ j, ψ j x • v j) a μ < ε ∧
      eLpNorm (f - fun x ↦ ∑ j, ψ j x • v j) b μ < ε := by
  have hu_meas {n : ℕ} {ψ : Fin n → E → ℝ} (v : Fin n → F) (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
      AEStronglyMeasurable (f - fun x ↦ ∑ j, ψ j x • v j) μ :=
    hf.aestronglyMeasurable.sub (continuous_finsetSum _ fun j _ ↦
      (hψ j).continuous.smul continuous_const).aestronglyMeasurable
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨n, ψ, v, hψ, hu⟩ :=
      exists_sum_smul_tsupport_subset_eLpNorm_sub_lt hb hb_top hf hs ht hfs hε
    refine ⟨n, ψ, v, hψ, ?_, hu⟩
    rw [eLpNorm_exponent_zero (hu_meas v fun j ↦ (hψ j).1)]
    exact hε.bot_lt
  -- By Hölder's inequality on `t`, an `Lᵇ` error below `δ` gives an `Lᵃ` error below `ε`.
  have hexp : 0 ≤ 1 / a.toReal - 1 / b.toReal := sub_nonneg.2 (one_div_le_one_div_of_le
    (ENNReal.toReal_pos ha0 (ne_top_of_le_ne_top hb_top hab)) (ENNReal.toReal_mono hb_top hab))
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_pos_mul_lt (ENNReal.rpow_ne_top_of_nonneg hexp hμt) hε
  obtain ⟨n, ψ, v, hψ, hu⟩ :=
    exists_sum_smul_tsupport_subset_eLpNorm_sub_lt hb hb_top hf hs ht hfs (lt_min hδ hε.bot_lt).ne'
  refine ⟨n, ψ, v, hψ, ?_, hu.trans_le (min_le_right _ _)⟩
  have hut : ∀ᵐ x ∂μ, x ∉ t → (f - fun x ↦ ∑ j, ψ j x • v j) x = 0 := by
    filter_upwards [hfs] with x hx hxt
    simp [hx fun h ↦ hxt (subset_of_mem_nhdsSet ht h),
      fun j ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hxt ((hψ j).2.2 h)]
  calc _ ≤ _ * μ t ^ (1 / a.toReal - 1 / b.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero hab
          (hu_meas v fun j ↦ (hψ j).1) hut
    _ ≤ δ * μ t ^ (1 / a.toReal - 1 / b.toReal) := by
        gcongr
        exact hu.le.trans (min_le_left _ _)
    _ < ε := hδC

/-- **Simultaneous approximation in two `Lᵖ` norms by smooth tensors.** Let `a ≤ b` with
`1 ≤ b < ∞`. A function `f ∈ Lᵃ ∩ Lᵇ` is approximated simultaneously in `Lᵃ` and in `Lᵇ` by finite
sums `x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real functions `ψ j` times vectors
`v j`. -/
theorem exists_sum_smul_eLpNorm_sub_lt_of_memLp {a b : ℝ≥0∞} (hab : a ≤ b) (hb : 1 ≤ b)
    (hb_top : b ≠ ⊤) {f : E → F} (hfa : MemLp f a μ) (hfb : MemLp f b μ) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (n : ℕ) (ψ : Fin n → E → ℝ) (v : Fin n → F),
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      eLpNorm (f - fun x ↦ ∑ j, ψ j x • v j) a μ < ε ∧
      eLpNorm (f - fun x ↦ ∑ j, ψ j x • v j) b μ < ε := by
  -- Two errors of size at most `η` add up to less than `ε`, in `Lᵃ` and in `Lᵇ`.
  obtain ⟨ηa, hηa, hadd_a⟩ := exists_Lp_half F μ a hε
  obtain ⟨ηb, hηb, hadd_b⟩ := exists_Lp_half F μ b hε
  set η := min ηa ηb
  have hη : 0 < η := lt_min hηa hηb
  -- Cut `f` off to a closed ball `B`, with error less than `η` in both norms, and approximate
  -- the cut-off function by tensors supported in a larger closed ball.
  obtain ⟨k, hka, hkb⟩ := (((tendsto_order.1 (TauCeti.tendsto_eLpNorm_indicator_closedBall_sub
    (ne_top_of_le_ne_top hb_top hab) hfa 0)).2 η hη).and ((tendsto_order.1
      (TauCeti.tendsto_eLpNorm_indicator_closedBall_sub hb_top hfb 0)).2 η hη)).exists
  set B := closedBall (0 : E) k
  have hBK : closedBall (0 : E) (k + 1) ∈ 𝓝ˢ B :=
    TauCeti.closedBall_mem_nhdsSet_closedBall 0 (lt_add_one _)
  obtain ⟨n, ψ, v, hψ, hua, hub⟩ := exists_sum_smul_tsupport_subset_eLpNorm_sub_lt_of_le hab hb
    hb_top (hfb.indicator isClosed_closedBall.measurableSet.nullMeasurableSet) isClosed_closedBall
    hBK (isCompact_closedBall _ _).measure_lt_top.ne
    (ae_of_all _ fun x hx ↦ indicator_of_notMem hx f) hη.ne'
  refine ⟨n, ψ, v, fun j ↦ ⟨(hψ j).1, (hψ j).2.1⟩, ?_⟩
  rw [← sub_add_sub_cancel f (B.indicator f)]
  refine ⟨hadd_a _ _ ?_ (hua.le.trans (min_le_left _ _)),
    hadd_b _ _ ?_ (hub.le.trans (min_le_right _ _))⟩
  · rw [eLpNorm_sub_comm]
    exact hka.le.trans (min_le_left _ _)
  · rw [eLpNorm_sub_comm]
    exact hkb.le.trans (min_le_right _ _)

/-- **Simultaneous approximation in two `Lᵖ` norms by smooth tensors, sequential form.** Let
`a ≤ b` with `1 ≤ b < ∞`. A function `f ∈ Lᵃ ∩ Lᵇ` is the limit, both in `Lᵃ` and in `Lᵇ`, of a
sequence of finite sums `x ↦ ∑ j, ψ j x • v j` of smooth compactly supported real functions `ψ j`
times vectors `v j`. -/
theorem exists_seq_sum_smul_tendsto_eLpNorm_sub_of_memLp {a b : ℝ≥0∞} (hab : a ≤ b) (hb : 1 ≤ b)
    (hb_top : b ≠ ⊤) {f : E → F} (hfa : MemLp f a μ) (hfb : MemLp f b μ) :
    ∃ u : ℕ → E → F, (∀ k, ∃ (n : ℕ) (ψ : Fin n → E → ℝ) (v : Fin n → F),
        (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j)) ∧ u k = fun x ↦ ∑ j, ψ j x • v j) ∧
      Tendsto (fun k ↦ eLpNorm (f - u k) a μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (f - u k) b μ) atTop (𝓝 0) := by
  choose n ψ v hψ hua hub using fun k : ℕ ↦ exists_sum_smul_eLpNorm_sub_lt_of_memLp hab hb hb_top
    hfa hfb (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  refine ⟨fun k x ↦ ∑ j, ψ k j x • v k j, fun k ↦ ⟨n k, ψ k, v k, hψ k, rfl⟩, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun k ↦ (hua k).le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun k ↦ (hub k).le

end MeasureTheory.MemLp

namespace MeasureTheory

/-- Smooth compactly supported functions approximate integrable functions in the integral of
the norm of their difference. -/
theorem Integrable.exists_contDiff_hasCompactSupport_integral_norm_sub_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {f : E → F} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∫ x, ‖f x - g x‖ ∂μ < ε := by
  obtain ⟨g, hgc, hgd, hfg⟩ :=
    (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (half_pos hε)
  refine ⟨g, hgd, hgc, ?_⟩
  have hi := hf.sub (hgd.continuous.integrable_of_hasCompactSupport hgc)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi] at hfg
  exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le |>.mp hfg).trans_lt (half_lt_self hε)

end MeasureTheory

namespace MeasureTheory.Lp

private noncomputable def endpointCutoff (a b : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  1 - Real.exp (-(n * ((s - a) * (b - s))))

private theorem contDiff_endpointCutoff (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (endpointCutoff a b n) := by
  unfold endpointCutoff
  fun_prop

/-- Smooth functions vanishing at both endpoints are dense in real-interval `Lᵖ` for `1 ≤ p < ∞`. -/
theorem dense_contDiff_eq_zero_endpoints_Ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (a b : ℝ) :
    Dense {f : Lp F p (volume.restrict (Ioc a b)) |
      ∃ φ : ℝ → F, f =ᵐ[volume.restrict (Ioc a b)] φ ∧ ContDiff ℝ ∞ φ ∧ φ a = 0 ∧ φ b = 0} := by
  refine dense_closure.1 ((Lp.dense_hasCompactSupport_contDiff (F := F)
    (μ := volume.restrict (Ioc a b)) hp).mono ?_)
  rintro f ⟨φ, hφ, _, hφc⟩
  let ψ : ℕ → ℝ → F := fun n s ↦ endpointCutoff a b n s • φ s
  have hc (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (contDiff_endpointCutoff a b n).smul hφc
  have hψLp (n : ℕ) : MemLp (ψ n) p (volume.restrict (Ioc a b)) :=
    (hc n).continuous.memLp_restrict_Ioc p
  have hnorm (n : ℕ) : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖ψ n s‖ ≤ ‖φ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hprod := mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hprod))
    simp only [ψ, norm_smul, endpointCutoff, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    exact mul_le_of_le_one_left (norm_nonneg (φ s)) (sub_le_self _ (Real.exp_pos _).le)
  have hlim : ∀ᵐ s ∂volume.restrict (Ioc a b), Tendsto (fun n ↦ ψ n s) atTop (𝓝 (φ s)) := by
    filter_upwards [ae_restrict_Ioc_mem_Ioo a b] with s hs
    have hprod := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hprod)
    simpa [ψ, endpointCutoff, Function.comp_apply] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hl).smul_const (φ s)
  refine mem_closure_of_tendsto
    (TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp hψLp hφ hnorm hlim) ?_
  exact .of_forall fun n ↦ ⟨ψ n, (hψLp n).coeFn_toLp, hc n,
    by simp [ψ, endpointCutoff], by simp [ψ, endpointCutoff]⟩

end MeasureTheory.Lp
