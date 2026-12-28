/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Approximation by functions lying in every Lebesgue space

Let `f ∈ Lᵖ` with `0 < p < ∞`. The part of `f` where `ε ≤ ‖f‖ ≤ c`, for `ε > 0`, is bounded and
vanishes off a set of finite measure, so it lies in `Lˢ` for every exponent `s`. For
`ε = 1 / (n + 1)` and `c = n → ∞` these truncations converge to `f` in every space `Lʳ` that
contains `f`, including `r = ∞`. One sequence thus approximates `f` in all of its Lebesgue spaces
at once, which is what is needed to compare operators defined on different Lebesgue spaces.

## Main results

* `MeasureTheory.MemLp.memLp_indicator_nnNorm_ge_inter`: the part of `f` where `‖f‖` is bounded
  below and above lies in every `Lˢ`.
* `MeasureTheory.tendsto_indicator_nnNorm_ge_inter`: these parts of `f` converge to `f` pointwise as
  the lower bound tends to `0` and the sets exhaust the space.
* `MeasureTheory.MemLp.exists_memLp_tendsto_eLpNorm_sub`: there are functions lying in every `Lˢ`
  that converge to `f` in every `Lʳ` containing `f`.
* `MeasureTheory.Lp.dense_setOf_memLp_and_memLp`: the functions of `Lᵖ` that lie in
  `L^{p₀} ∩ L^{p₁}` are dense in `Lᵖ` for `1 ≤ p < ∞`, and are all of `Lᵖ` for `p₀ = p₁ = p = ∞`.
-/

public section

namespace MeasureTheory

open Filter
open scoped ENNReal NNReal Topology

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- For `f ∈ Lᵖ`, `0 < p < ∞`, the part of `f` where `‖f‖ ≥ ε > 0`, on a null-measurable set `B`
where `‖f‖` is bounded, lies in `Lˢ` for every exponent `s`: it is bounded and vanishes off
`{‖f‖ ≥ ε}`, which has finite measure by Chebyshev's inequality. -/
theorem MemLp.memLp_indicator_nnNorm_ge_inter {f : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) {ε : ℝ≥0} (hε : ε ≠ 0) {B : Set α} (hB : NullMeasurableSet B μ)
    {c : ℝ} (hc : ∀ x ∈ B, ‖f x‖ ≤ c) (s : ℝ≥0∞) :
    MemLp (({x | ε ≤ ‖f x‖₊} ∩ B).indicator f) s μ := by
  have hfm := hf.aestronglyMeasurable
  refine memLp_of_norm_le_of_measure_support_ne_top (c := max c 0)
    (hfm.indicator₀ ((aestronglyMeasurable_const.nullMeasurableSet_le hfm.nnNorm).inter hB))
    (.of_forall fun x ↦ ?_) (hf.meas_ge_lt_top hp0 hp hε).ne
    (fun x hx ↦ Set.indicator_of_notMem (s := {x | ε ≤ ‖f x‖₊} ∩ B) (fun h ↦ hx h.1) f) s
  by_cases hx : x ∈ {x | ε ≤ ‖f x‖₊} ∩ B
  · rw [Set.indicator_of_mem hx]
    exact (hc x hx.2).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

/-- If the point `x` eventually lies in the sets `B n`, then the values at `x` of the parts of `f`
on `{‖f‖ ≥ 1 / (n + 1)} ∩ B n` converge to `f x`. -/
theorem tendsto_indicator_nnNorm_ge_inter (f : α → E) {B : ℕ → Set α} {x : α}
    (hx : ∀ᶠ n in atTop, x ∈ B n) :
    Tendsto (fun n : ℕ ↦ ({x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊} ∩ B n).indicator f x) atTop
      (𝓝 (f x)) := by
  -- Where `f x ≠ 0`, the point `x` eventually lies in every set; elsewhere all values vanish.
  rcases eq_or_ne (f x) 0 with h0 | h0
  · exact tendsto_const_nhds.congr fun n ↦
      h0.trans (Set.indicator_apply_eq_zero.2 fun _ ↦ h0).symm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (nnNorm_pos.2 h0),
    hx] with n h₁ h₂
  exact (Set.indicator_of_mem (s := {x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊} ∩ B n) ⟨h₁, h₂⟩ f).symm

/-- **Approximation in all Lebesgue spaces at once.** For `f ∈ Lᵖ`, `0 < p < ∞`, there are
functions `gₙ` that lie in `Lˢ` for every exponent `s` and converge to `f` in `Lʳ` for every
exponent `r` with `f ∈ Lʳ`, including `r = ∞`. -/
theorem MemLp.exists_memLp_tendsto_eLpNorm_sub {f : α → E} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ∃ g : ℕ → α → E, (∀ n s, MemLp (g n) s μ) ∧
      ∀ r, MemLp f r μ → Tendsto (fun n ↦ eLpNorm (g n - f) r μ) atTop (𝓝 0) := by
  have hfm := hf.aestronglyMeasurable
  -- Let `gₙ` be `f` where `1 / (n + 1) ≤ ‖f‖ ≤ n`, and `0` elsewhere.
  set A : ℕ → Set α := fun n ↦ {x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊}
  set S : ℕ → Set α := fun n ↦ A n ∩ {x | ‖f x‖ ≤ n}
  have hg (n : ℕ) (s : ℝ≥0∞) : MemLp ((S n).indicator f) s μ :=
    hf.memLp_indicator_nnNorm_ge_inter hp0 hp (by positivity)
      (hfm.norm.nullMeasurableSet_le aestronglyMeasurable_const) (fun _ hx ↦ hx) s
  have hgm (n : ℕ) : AEStronglyMeasurable ((S n).indicator f) μ := (hg n p).aestronglyMeasurable
  refine ⟨fun n ↦ (S n).indicator f, hg, fun r hr ↦ ?_⟩
  rcases eq_or_ne r ∞ with rfl | hr_top
  · -- Once `n ≥ ‖f‖_∞`, the error is `f` where `‖f‖ < 1 / (n + 1)`.
    obtain ⟨N, hN⟩ := exists_nat_ge (lpNorm f ∞ μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)))
      (.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    rw [eLpNorm_exponent_top ((hgm n).sub hfm)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_le_lpNorm_exponent_top hr] with x hx
    have hxn : ‖f x‖ ≤ n := hx.trans (hN.trans (by exact_mod_cast hn))
    by_cases hxA : x ∈ A n
    · simp [Set.indicator_of_mem (show x ∈ S n from ⟨hxA, hxn⟩)]
    · rw [Pi.sub_apply, Set.indicator_of_notMem (s := S n) (fun h ↦ hxA h.1), zero_sub,
        eNorm_neg, eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 (not_le.1 hxA).le
  · refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hr_top (.of_forall hgm) hr
      (.of_forall fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦
        tendsto_indicator_nnNorm_ge_inter f (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖f x‖))
    by_cases hx : x ∈ S n <;> simp [hx]

/-- The `Lᵖ` functions lying in `L^{p₀} ∩ L^{p₁}` are dense in `Lᵖ` when `p < ∞`, and they are all
of `Lᵖ` when `p₀ = p₁ = p = ∞`. -/
theorem Lp.dense_setOf_memLp_and_memLp {E : Type*} [NormedAddCommGroup E] {p p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞ ∨ p₀ = ∞ ∧ p₁ = ∞) :
    Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ} := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨rfl, rfl⟩ := hp.resolve_left (· rfl)
    exact dense_univ.mono fun f _ ↦ ⟨Lp.memLp f, Lp.memLp f⟩
  · -- A simple function in `Lᵖ` lies in every Lebesgue space.
    refine (Lp.simpleFunc.denseRange hp_top).mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨Lp.simpleFunc.memLp_of_ne_top hp_top p₀ g, Lp.simpleFunc.memLp_of_ne_top hp_top p₁ g⟩

end MeasureTheory
