/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Data.Real.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Truncated moments and norm cutoffs

Truncating an almost everywhere measurable real variable at any real level gives a function
in every `Lp` space of a finite measure (`AEMeasurable.memLp_truncate_comp`). For an arbitrary
measure `ν` on `ℝ` with `∫ min (c, |x|) dν < ∞`, the truncation at level `c` is integrable
(`TauCeti.integrable_truncate_of_lintegral_min_abs_lt_top`). Every finite measure `ν` satisfies this
condition (`MeasureTheory.Measure.lintegral_min_abs_lt_top`).

For a real square-integrable function `X` and a level `ε`, the truncated square
`X ^ 2 𝟙{ε ≤ |X|}` is integrable (`MeasureTheory.MemLp.integrable_indicator_sq`), and on a
probability space the second moment splits as `E[X²] ≤ ε² + E[X²; ε ≤ |X|]`
(`MeasureTheory.MemLp.integral_sq_le_sq_add_integral_indicator`). The truncated second moment is
the quantity in the Lindeberg condition of the central limit theorem, and the split is how that
condition controls each individual variance. Only almost-everywhere measurability is used, through
`Integrable.indicator₀`. For a multiple `c X` with `|c| ≤ d`, the truncated second moment is at
most `c² E[X²; ε ≤ d |X|]` (`MeasureTheory.MemLp.integral_indicator_const_mul_sq_le`).

For functions in `Lᵖ`, with finite positive `p` and values in a seminormed group, cutting off
values above increasing real norm levels makes the integral of the `p`-th power of the error
norm tend to zero. This supplies bounded approximations without requiring the underlying measure
to be finite. For `p = 2` this says that the discarded second absolute moment
`E[‖X‖²; R < ‖X‖]` tends to zero as the cutoff `R` tends to infinity
(`MeasureTheory.MemLp.tendsto_integral_indicator_norm_sq`). The cut-off function is bounded by
the level itself (`TauCeti.norm_indicator_setOf_norm_le_le`), and is measurable when the original
function is (`Measurable.indicator_setOf_norm_le`). Every strongly measurable function is the
pointwise limit of its cutoffs at the levels `n : ℕ`, which are strongly measurable, bounded by `n`
and dominated by the function (`MeasureTheory.StronglyMeasurable.exists_seq_tendsto_norm_le`).

Quantitatively, the part above a norm level has its `Lᵖ` seminorm controlled by any higher
moment (`MeasureTheory.rpow_mul_eLpNorm_indicator_norm_gt_le`).

Similarly, for `f ∈ Lᵖ` the part `(‖f‖ - L)⁺` of `‖f‖` above a level `L` has `p`-th power
integral tending to zero as `L → ∞` (`MeasureTheory.MemLp.tendsto_integral_max_norm_sub_rpow`).

The integral of a norm cutoff also tends to the original integral for any integrable function
(`MeasureTheory.Integrable.tendsto_integral_ite_norm_le`). For a function of integral zero with
a finite absolute moment of order `k + 1`, the integral of its cutoff at a level `r > 0` has norm
at most that moment divided by `r ^ k`, for an arbitrary measure
(`MeasureTheory.MemLp.norm_integral_indicator_setOf_norm_le_le_of_integral_eq_zero`). Hence
weights that are small compared with `r ^ k` still send it to zero, with no sign condition on
the weights or cutoffs
(`MeasureTheory.MemLp.tendsto_mul_norm_integral_indicator_setOf_norm_le_nhds_zero`).
-/

public section

open Set Filter
open scoped ENNReal Topology NNReal

namespace TauCeti

/-- Keeping a function only where its norm is at most `R ≥ 0` gives values of norm at most `R`. -/
theorem norm_indicator_setOf_norm_le_le {α E : Type*} [SeminormedAddGroup E] (f : α → E)
    {R : ℝ} (hR : 0 ≤ R) (a : α) : ‖{x | ‖f x‖ ≤ R}.indicator f a‖ ≤ R := by
  by_cases h : ‖f a‖ ≤ R <;> simp [indicator, h, hR]

open MeasureTheory in
/-- A finite measure on `ℝ` integrates `min c |x|`, for every real `c`. -/
theorem _root_.MeasureTheory.Measure.lintegral_min_abs_lt_top (ν : Measure ℝ) [IsFiniteMeasure ν]
    (c : ℝ) : ∫⁻ x, ENNReal.ofReal (min c |x|) ∂ν < ∞ :=
  IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal ν
    ⟨c.toNNReal, fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left c |x|)⟩

open MeasureTheory in
/-- A measure which integrates `min c |x|` integrates the truncation `x 1_{|x| ≤ c}`. No sign
condition on `c` is needed: for `c < 0` the truncation is zero. -/
theorem integrable_truncate_of_lintegral_min_abs_lt_top {ν : Measure ℝ} {c : ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min c |x|) ∂ν < ∞) : Integrable (Real.truncate c) ν := by
  refine ⟨(Real.measurable_truncate c).aestronglyMeasurable,
    (lintegral_mono fun x ↦ ?_).trans_lt hν⟩
  rcases le_or_gt |x| c with hx | hx
  · rw [Real.truncate_of_abs_le hx, min_eq_right hx, Real.eNorm_eq_ofReal_abs]
  · simp [Real.truncate_of_lt_abs hx]

end TauCeti

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}

/-- The truncated square `X ^ 2 𝟙{ε ≤ |X|}` of a square-integrable function is integrable. -/
theorem MemLp.integrable_indicator_sq (hX : MemLp X 2 P) (ε : ℝ) :
    Integrable ({ω | ε ≤ |X ω|}.indicator fun ω ↦ X ω ^ 2) P :=
  hX.integrable_sq.indicator₀
    (nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable))

/-- Splitting the second moment at level `ε`: `E[X²] ≤ ε² + E[X²; ε ≤ |X|]`. -/
theorem MemLp.integral_sq_le_sq_add_integral_indicator [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (ε : ℝ) :
    ∫ ω, X ω ^ 2 ∂P ≤ ε ^ 2 + ∫ ω, ({ω | ε ≤ |X ω|}.indicator fun ω ↦ X ω ^ 2) ω ∂P := by
  have h := hX.integrable_indicator_sq ε
  calc ∫ ω, X ω ^ 2 ∂P
      ≤ ∫ ω, (ε ^ 2 + ({ω | ε ≤ |X ω|}.indicator fun ω ↦ X ω ^ 2) ω) ∂P := by
        refine integral_mono hX.integrable_sq ((integrable_const _).add h) fun ω ↦ ?_
        by_cases hω : ε ≤ |X ω|
        · rw [indicator_of_mem (s := {ω | ε ≤ |X ω|}) hω]
          linarith [sq_nonneg ε]
        · rw [indicator_of_notMem (s := {ω | ε ≤ |X ω|}) hω, add_zero,
            ← sq_abs (X ω)]
          have := abs_nonneg (X ω)
          nlinarith [not_le.mp hω]
    _ = ε ^ 2 + ∫ ω, ({ω | ε ≤ |X ω|}.indicator fun ω ↦ X ω ^ 2) ω ∂P := by
        rw [integral_add (integrable_const _) h]
        simp

/-- For `|c| ≤ d`, the truncated second moment of `c X` satisfies
`E[(c X)²; ε ≤ |c X|] ≤ c² E[X²; ε ≤ d |X|]`. -/
theorem MemLp.integral_indicator_const_mul_sq_le (hX : MemLp X 2 P) {c d : ℝ} (hcd : |c| ≤ d)
    (ε : ℝ) :
    ∫ ω, {ω | ε ≤ |c * X ω|}.indicator (fun ω ↦ (c * X ω) ^ 2) ω ∂P ≤
      c ^ 2 * ∫ ω, {ω | ε ≤ d * |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hint : Integrable ({ω | ε ≤ d * |X ω|}.indicator fun ω ↦ X ω ^ 2) P :=
    hX.integrable_sq.indicator₀ (nullMeasurableSet_le (by fun_prop) (by fun_prop))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
    (hint.const_mul _) (.of_forall fun ω ↦ indicator_apply_le' (fun hω ↦ ?_)
      fun _ ↦ mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω))
  have hω' : ω ∈ {ω | ε ≤ d * |X ω|} := hω.out.trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcd (abs_nonneg _)
  beta_reduce
  rw [indicator_of_mem hω', mul_pow]

/-- Cutting off a strongly measurable function at a real norm level preserves strong
measurability. -/
theorem StronglyMeasurable.ite_norm_le {E : Type*} [SeminormedAddGroup E] {f : Ω → E}
    (hf : StronglyMeasurable f) (R : ℝ) :
    StronglyMeasurable (fun x ↦ if ‖f x‖ ≤ R then f x else 0) :=
  .ite ((continuous_norm.comp_stronglyMeasurable hf).measurableSet_le stronglyMeasurable_const)
    hf stronglyMeasurable_const

/-- A strongly measurable function is the pointwise limit of strongly measurable functions `g n`,
each equal at every point to the function or to zero, and bounded in norm by `n` and by the norm of
the function. -/
theorem StronglyMeasurable.exists_seq_tendsto_norm_le {E : Type*} [SeminormedAddGroup E]
    {f : Ω → E} (hf : StronglyMeasurable f) :
    ∃ g : ℕ → Ω → E, (∀ n, StronglyMeasurable (g n)) ∧ (∀ n x, g n x = f x ∨ g n x = 0) ∧
      (∀ n x, ‖g n x‖ ≤ n) ∧ (∀ n x, ‖g n x‖ ≤ ‖f x‖) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  refine ⟨fun n x ↦ if ‖f x‖ ≤ n then f x else 0, fun n ↦ hf.ite_norm_le n,
    fun n x ↦ ite_eq_or_eq _ _ _, fun n x ↦ ?_, fun n x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [indicator_apply, mem_ofPred_eq] using
      TauCeti.norm_indicator_setOf_norm_le_le f n.cast_nonneg x
  · simpa only [indicator_apply, mem_ofPred_eq] using
      norm_indicator_le_norm_self (s := {x | ‖f x‖ ≤ n}) f x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖f x‖] with n hn
    exact (ite_eq_left hn).symm

/-- Cutting off an almost-everywhere strongly measurable function at a real norm level
preserves almost-everywhere strong measurability. -/
theorem AEStronglyMeasurable.ite_norm_le
    {E : Type*} [SeminormedAddCommGroup E] {f : Ω → E}
    (hf : AEStronglyMeasurable f P) (R : ℝ) :
    AEStronglyMeasurable (fun x ↦ if ‖f x‖ ≤ R then f x else 0) P := by
  exact (hf.indicator₀ (hf.norm.nullMeasurableSet_le aestronglyMeasurable_const)).congr
    (Filter.Eventually.of_forall fun x ↦ Set.indicator_apply _ _ x)

/-- Keeping a measurable function only where its norm is at most a real level `R` gives a
measurable function. -/
theorem _root_.Measurable.indicator_setOf_norm_le
    {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : Ω → E}
    (hf : Measurable f) (R : ℝ) :
    Measurable ({x | ‖f x‖ ≤ R}.indicator f) :=
  hf.indicator (measurableSet_le (continuous_norm.measurable.comp hf) measurable_const)

/-- The part of `f` above level `t` satisfies
`t ^ (b - 1) ‖f 𝟙{‖f‖ > t}‖_p ≤ ‖f‖_{pb} ^ b` for `b ≥ 1`. -/
theorem rpow_mul_eLpNorm_indicator_norm_gt_le {E : Type*} [SeminormedAddGroup E]
    (f : Ω → E) (p : ℝ≥0∞) (t : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    ENNReal.ofReal t ^ (b - 1) * eLpNorm ({x | ‖f x‖ ≤ t}ᶜ.indicator f) p P ≤
      eLpNorm f (p * ENNReal.ofReal b) P ^ b := by
  by_cases! hf : ¬ AEStronglyMeasurable f P
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hb)]
    exact le_top
  have hg := hf.indicator₀ ((continuous_norm.comp_aestronglyMeasurable hf).nullMeasurableSet_le
    (aestronglyMeasurable_const (b := t))).compl
  rw [← eLpNorm_eNorm_rpow _ hf (zero_lt_one.trans_le hb), ← eLpNorm_eNorm _ hg,
    ← eLpNorm_const_mul_ennreal hg.eNorm.aestronglyMeasurable]
  refine eLpNorm_mono_eNorm
    (aemeasurable_const.mul hg.eNorm).aestronglyMeasurable fun x ↦ ?_
  simp only [eNorm_eq_self]
  by_cases hx : ‖f x‖ ≤ t
  · simp [hx]
  rw [indicator_of_mem (mem_compl (s := {x | ‖f x‖ ≤ t}) hx)]
  calc
    _ ≤ ‖f x‖ₑ ^ (b - 1) * ‖f x‖ₑ := by
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hx)
    _ = _ := by rw [mul_comm, ← ENNReal.rpow_eq_mul_rpow_sub_one _ hb]

/-- The integrals of the norm cutoffs of an integrable function converge to its integral
as the cutoff radius tends to infinity. -/
theorem Integrable.tendsto_integral_ite_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} (hf : Integrable f P) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x, (if ‖f x‖ ≤ R then f x else 0) ∂P) Filter.atTop
      (𝓝 (∫ x, f x ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (.of_forall fun R ↦ hf.aestronglyMeasurable.ite_norm_le R)
    (.of_forall fun R ↦ .of_forall fun x ↦ ?_) hf.norm (.of_forall fun x ↦ ?_)
  · split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ‖f x‖] with R hR
    simp [hR]

/-- Cutting off an `Lᵖ` function at a real norm level preserves `Lᵖ` membership,
including for infinite measures and arbitrary exponents. -/
theorem MemLp.ite_norm_le
    {E : Type*} [SeminormedAddCommGroup E] {p : ℝ≥0∞} {f : Ω → E}
    (hf : MemLp f p P) (R : ℝ) :
    MemLp (fun x ↦ if ‖f x‖ ≤ R then f x else 0) p P := by
  apply hf.of_le_eNorm (hf.aestronglyMeasurable.ite_norm_le R)
  exact Filter.Eventually.of_forall fun x ↦ by split_ifs <;> simp

/-- Cutting off an `Lᵖ` function above increasing real norm levels gives errors whose
`p`-th norm-power integrals tend to zero, for finite positive `p`. No finiteness assumption
on the measure is needed. -/
theorem MemLp.tendsto_lintegral_eNorm_ite_sub_rpow
    {E : Type*} [SeminormedAddCommGroup E] {p : ℝ≥0∞} {f : Ω → E}
    (hf : MemLp f p P) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Filter.Tendsto (fun R : ℝ ↦ ∫⁻ x,
      ‖(if ‖f x‖ ≤ R then f x else 0) - f x‖ₑ ^ p.toReal ∂P) Filter.atTop (nhds 0) := by
  have hp_pos := ENNReal.toReal_pos hp0 hp
  have hmeas (R : ℝ) : AEStronglyMeasurable
      (fun x ↦ (if ‖f x‖ ≤ R then f x else 0) - f x) P :=
    (hf.aestronglyMeasurable.ite_norm_le R).sub hf.aestronglyMeasurable
  have hdom (R : ℝ) (x : Ω) :
      ‖(if ‖f x‖ ≤ R then f x else 0) - f x‖ₑ ^ p.toReal ≤ ‖f x‖ₑ ^ p.toReal := by
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos hp_pos]
  have hfinite : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂P < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hf.eLpNorm_lt_top
  have hlim (x : Ω) : Filter.Tendsto
      (fun R : ℝ ↦ ‖(if ‖f x‖ ≤ R then f x else 0) - f x‖ₑ ^ p.toReal)
        Filter.atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop ‖f x‖] with R hR
    simp [hR, ENNReal.zero_rpow_of_pos hp_pos]
  simpa using tendsto_lintegral_filter_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ p.toReal)
    (Filter.Eventually.of_forall fun R ↦ (hmeas R).eNorm.pow_const p.toReal)
    (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall (hdom R))
    hfinite.ne (Filter.Eventually.of_forall hlim)

/-- The Bochner integral of the `p`-th power of the norm error from a norm cutoff
converges to zero for finite positive `p`, on an arbitrary measure space. -/
theorem MemLp.tendsto_integral_norm_ite_sub_rpow
    {E : Type*} [SeminormedAddCommGroup E] {p : ℝ≥0∞} {f : Ω → E}
    (hf : MemLp f p P) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x,
      ‖(if ‖f x‖ ≤ R then f x else 0) - f x‖ ^ p.toReal ∂P) Filter.atTop (nhds 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hf.tendsto_lintegral_eNorm_ite_sub_rpow hp0 hp)
  simp only [Function.comp_def, ENNReal.toReal_zero] at h
  convert h using 1
  ext R
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_]
  · congr 1
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  · exact (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.ite_norm_le R).sub hf.aestronglyMeasurable).norm

/-- **Small tails in `Lᵖ`.** For `f ∈ Lᵖ` with finite positive `p`, the `p`-th power integral
of the part `(‖f‖ - L)⁺` of `‖f‖` above the level `L` tends to zero as `L → ∞`, on an arbitrary
measure space. This is the `Lᵖ` analogue of `MeasureTheory.Integrable.tendsto_integral_max_abs_sub`.
-/
theorem MemLp.tendsto_integral_max_norm_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ≥0∞} {f : Ω → E} (hf : MemLp f p P) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    Filter.Tendsto (fun L : ℝ ↦ ∫ x, max (‖f x‖ - L) 0 ^ p.toReal ∂P) Filter.atTop (nhds 0) := by
  have hp_pos := ENNReal.toReal_pos hp0 hp
  have hmeas (L : ℝ) : AEStronglyMeasurable (fun x ↦ max (‖f x‖ - L) 0) P :=
    ((continuous_norm.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  simpa using tendsto_integral_filter_of_dominated_convergence
    (F := fun (L : ℝ) x ↦ max (‖f x‖ - L) 0 ^ p.toReal) (f := fun _ ↦ 0)
    (fun x ↦ ‖f x‖ ^ p.toReal)
    (.of_forall fun L ↦ ((hmeas L).aemeasurable.pow_const _).aestronglyMeasurable)
    ((Filter.eventually_ge_atTop 0).mono fun L hL ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (norm_nonneg _))
        hp_pos.le)
    (by simpa only [norm_norm] using (hf.of_le_eNorm (f := fun x ↦ ‖f x‖)
      hf.aestronglyMeasurable.norm (.of_forall fun x ↦ by simp)).integrable_norm_rpow hp0 hp)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop ‖f x‖] with L hL
      rw [max_eq_right (by linarith), Real.zero_rpow hp_pos.ne'])

/-- The discarded second moment tends to zero for a square-integrable variable. -/
theorem MemLp.tendsto_integral_indicator_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    {X : Ω → E} (hX : MemLp X 2 P) :
    Tendsto (fun R : ℝ≥0 ↦
      ∫ ω, {ω | (R : ℝ) < ‖X ω‖}.indicator (fun ω ↦ ‖X ω‖ ^ 2) ω ∂P)
      atTop (𝓝 0) := by
  refine ((hX.tendsto_integral_norm_ite_sub_rpow two_ne_zero ENNReal.ofNat_ne_top).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun R ↦
      integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases h : ‖X ω‖ ≤ R <;> simp [h, not_lt.mpr, not_le.mp]

/-- For a centered variable, the norm of its truncated mean is bounded by the absolute
moment of order `k+1` divided by the `k`-th power of the cutoff. The measure may be infinite.
If the original variable is nonintegrable, the retained part is nonintegrable as well,
and its Bochner integral is zero by convention. -/
theorem MemLp.norm_integral_indicator_setOf_norm_le_le_of_integral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    {k : ℕ} (hf : MemLp f (↑(k + 1 : ℕ)) P)
    (hmean : ∫ ω, f ω ∂P = 0) {r : ℝ} (hr : 0 < r) :
    ‖∫ ω, {ω' | ‖f ω'‖ ≤ r}.indicator f ω ∂P‖ ≤
      (∫ ω, ‖f ω‖ ^ (k + 1) ∂P) / r ^ k := by
  let S := {ω | r < ‖f ω‖}
  have hS : NullMeasurableSet S P :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  have hdom := (hf.integrable_norm_pow (Nat.succ_ne_zero k)).div_const (r ^ k)
  have hbound : ∀ᵐ ω ∂P, ‖S.indicator f ω‖ ≤ ‖f ω‖ ^ (k + 1) / r ^ k := by
    refine .of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, le_div_iff₀ (pow_pos hr _), pow_succ, mul_comm]
      simp only [S, Set.mem_ofPred_eq] at hω
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hω.le _) (norm_nonneg _)
    · rw [indicator_of_notMem hω, norm_zero]
      positivity
  have hcomp : Sᶜ = {ω | ‖f ω‖ ≤ r} := by ext ω; simp [S]
  rw [← hcomp]
  by_cases hint : Integrable f P
  · have hsplit : (∫ ω, Sᶜ.indicator f ω ∂P) = -(∫ ω, S.indicator f ω ∂P) := by
      rw [integral_indicator₀ hS.compl, integral_indicator₀ hS,
        setIntegral_compl₀ hS hint, hmean, zero_sub]
    rw [hsplit, norm_neg, ← integral_div]
    exact norm_integral_le_of_norm_le hdom hbound
  · have htail := hdom.mono' (hf.aestronglyMeasurable.indicator₀ hS) hbound
    have hretained : ¬ Integrable (Sᶜ.indicator f) P := by
      intro h
      exact hint (by simpa only [indicator_self_add_compl] using htail.add h)
    rw [integral_undef hretained, norm_zero]
    exact div_nonneg (integral_nonneg fun _ ↦ by positivity) (pow_nonneg hr.le _)

/-- The weighted truncated mean tends to zero when the weight divided by the
cutoff to the power `k` tends to zero and the centered variable has moment `k + 1`. The cutoffs
and weights are arbitrary real families: a nonpositive cutoff keeps only zero values. -/
theorem MemLp.tendsto_mul_norm_integral_indicator_setOf_norm_le_nhds_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    {k : ℕ} (hf : MemLp f (↑(k + 1 : ℕ)) P)
    (hmean : ∫ ω, f ω ∂P = 0)
    {ι : Type*} {l : Filter ι} {R w : ι → ℝ}
    (hlim : Tendsto (fun i ↦ w i / R i ^ k) l (𝓝 0)) :
    Tendsto (fun i ↦ w i * ‖∫ ω, {ω' | ‖f ω'‖ ≤ R i}.indicator f ω ∂P‖) l (𝓝 0) := by
  let C := ∫ ω, ‖f ω‖ ^ (k + 1) ∂P
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
  refine squeeze_zero_norm (fun i ↦ ?_)
    (by simpa only [abs_zero, mul_zero] using hlim.abs.const_mul C)
  rw [norm_mul, Real.norm_eq_abs, norm_norm]
  rcases le_or_gt (R i) 0 with hR | hR
  · -- At a nonpositive cutoff only zero values are kept, so the truncated mean vanishes.
    have h0 : {ω' | ‖f ω'‖ ≤ R i}.indicator f = 0 := by
      ext ω
      by_cases hω : ‖f ω‖ ≤ R i
      · rw [indicator_of_mem hω, Pi.zero_apply, ← norm_le_zero_iff]
        exact hω.trans hR
      · rw [indicator_of_notMem hω, Pi.zero_apply]
    rw [h0, Pi.zero_def, integral_zero, norm_zero, mul_zero]
    exact mul_nonneg hC (abs_nonneg _)
  · calc
      _ ≤ |w i| * (C / R i ^ k) := mul_le_mul_of_nonneg_left
          (hf.norm_integral_indicator_setOf_norm_le_le_of_integral_eq_zero hmean hR)
          (abs_nonneg _)
      _ = C * |w i / R i ^ k| := by rw [abs_div, abs_of_pos (pow_pos hR k)]; ring

end MeasureTheory

open MeasureTheory

/-- The truncation `Real.truncate c ∘ X` of an almost everywhere measurable variable is in every
`Lp` space of a finite measure, in particular it is integrable and square-integrable. -/
theorem AEMeasurable.memLp_truncate_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (c : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ Real.truncate c (X ω)) p μ := by
  refine MemLp.of_bound ((Real.measurable_truncate c).comp_aemeasurable hX).aestronglyMeasurable
    |c| (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.truncate_apply]
  split_ifs with h
  · exact h.trans (le_abs_self c)
  · simp
