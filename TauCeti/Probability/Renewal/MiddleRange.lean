/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Stable.Positive
public import TauCeti.Probability.Renewal.Lattice.Window
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.MeasureTheory.Function.IntervalStep.CellAverage
import TauCeti.Probability.Distributions.Binomial.Chernoff
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Binomial.HalfSum
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.Probability.Renewal.LargeDeviation
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.Probability.Renewal.StableLimit

/-!
# The middle range of a renewal sum with infinite mean

Let `F` be a probability law on `[0, ∞)` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `α ∈ (0, 1)`, and let `h > 0` be the greatest lattice span of `F`, or arbitrary if `F` is
nonlattice. The renewal mass of the window `(x - h, x]` is the sum of `F^{∗n}((x - h, x])` over all
`n`. This file finds the contribution of the indices `n` of the order of `1 / F((x, ∞))`, those for
which the normed sum has a nondegenerate limit at `x`: the sum over

`1 / F((δx, ∞)) < n ≤ 1 / F((x / δ, ∞))`

is asymptotic to `h C(δ) / (x F((x, ∞)))`, with

`C(δ) = α ∫_{(δ, 1/δ]} z ^ (-α) dν(z)`,

where `ν` is the one-sided stable law of index `α` that is the limit of the normed sums. The
constant `C(δ)` depends on `F` only through `α`, and `C(δ) → sin(πα) / π` as `δ → 0`, which is the
constant of the strong renewal theorem. There is no restriction on `α ∈ (0, 1)`: for `α ≤ 1/2` the
strong renewal theorem can fail, but only because of the indices below the middle range.

## Main results

* `MeasureTheory.Measure.tendsto_mul_tailFn_mul_sum_Ioc_convolutionPower`: the limit of the sum
  between any two cutoffs that are asymptotic to positive multiples of `1 / F((x, ∞))`.
* `MeasureTheory.Measure.tendsto_mul_tailFn_mul_sum_middle_convolutionPower`: the limit of the sum
  over the range displayed above. The limit of `C(δ)` is
  `TauCeti.Probability.tendsto_mul_setIntegral_Ioc_rpow_neg_positiveStableMeasure_Gamma`.

## Proof

By the local limit theorem, `x F^{∗n}((x - h, x])` is close to `h (x / aₙ) g(x / aₙ)`, with `g` the
density of `ν` and `aₙ` the norming constants, and the sum over `n` is a Riemann sum for an integral
of `z ^ (-α) g(z)`. For a lattice law this can fail for single `n`, since `F^{∗n}` may be carried by
a translate of a sparser lattice. We therefore first treat the lazy law `F' = (F + δ₀) / 2`. It has
an atom at `0`, so that the local limit theorem holds with the span `h` for all large `n`. The
powers of `F'` are the averages of those of `F` over binomial indices with `n` trials and success
probability `1/2`. Each index `k` therefore receives total weight `2` from all `n`, and the sum for
`F` over `(N₁, N₂]` differs from half the sum for `F'` over `(2N₁, 2N₂]` only by the binomial
fluctuations at the end points.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Remark 4.1.
* Z. Chi, *Strong renewal theorems with infinite mean beyond local large deviations*, Ann. Appl.
  Probab. 25 (2015), 1513–1539, Lemma 3.4.
-/

public section

noncomputable section

open Filter Set Topology ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {F : Measure ℝ≥0} {α : ℝ}

/-- The window `(x - h, x]` as a set of nonnegative reals. -/
private abbrev window (h x : ℝ) : Set ℝ≥0 := (↑) ⁻¹' Ioc (x - h) x

private theorem measurableSet_window (h x : ℝ) : MeasurableSet (window h x) :=
  measurable_coe_nnreal_real measurableSet_Ioc

/-- The density of the limit law of the normed sums. -/
private abbrev limitDensity (α : ℝ) : ℝ → ℝ :=
  (positiveStableMeasure α (Real.Gamma (1 - α))).charFunDensity

private theorem limit_scale_pos (hα : α ∈ Ioo 0 1) :
    0 < positiveStableScale α (Real.Gamma (1 - α)) :=
  positiveStableScale_pos hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))

/-! ### Local limit theorems for convolution powers -/

/-- The coordinates of the product space over the gap law, as real random variables. -/
private abbrev coord (i : ℕ) (ω : ℕ → ℝ≥0) : ℝ := ω i

private theorem iIndepFun_coord (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    iIndepFun coord (infinitePi fun _ : ℕ ↦ F) :=
  (iIndepFun_eval_infinitePi fun _ : ℕ ↦ F).comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ))
    fun _ ↦ measurable_coe_nnreal_real

private theorem identDistrib_coord (F : Measure ℝ≥0) [IsProbabilityMeasure F] (i : ℕ) :
    IdentDistrib (coord i) (coord 0) (infinitePi fun _ : ℕ ↦ F) (infinitePi fun _ : ℕ ↦ F) :=
  (F.identDistrib_eval_infinitePi i 0).comp measurable_coe_nnreal_real

private theorem map_coord (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    (infinitePi fun _ : ℕ ↦ F).map (coord 0) = F.map (↑) := by
  conv_rhs => rw [← infinitePi_map_eval (fun _ : ℕ ↦ F) 0]
  rw [map_map measurable_coe_nnreal_real (measurable_pi_apply 0), Function.comp_def]

/-- The sum of `n` coordinates has the law `F^{∗n}`. -/
private theorem measureReal_sum_coord_mem (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ)
    {t : Set ℝ} (ht : MeasurableSet t) :
    (infinitePi fun _ : ℕ ↦ F).real {ω | ∑ i ∈ Finset.range n, coord i ω ∈ t} =
      (F.convolutionPower n).real ((↑) ⁻¹' t) := by
  have hlaw := (hasLaw_arrival (iIndepFun_eval_infinitePi fun _ : ℕ ↦ F)
    (fun n ↦ F.identDistrib_eval_infinitePi n 0) n).map_eq
  rw [infinitePi_map_eval] at hlaw
  rw [← hlaw, map_measureReal_apply_of_aemeasurable
    (aemeasurable_arrival (fun i ↦ (measurable_pi_apply i).aemeasurable) n)
    (measurable_coe_nnreal_real ht)]
  congr 1
  ext ω
  simp [arrival_def]

/-- The normed sums of the coordinates converge in distribution to the positive stable law. -/
private theorem tendstoInDistribution_coord [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    haveI := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, coord i ω - 0) / a n) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ F) (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  have hmap := infinitePi_map_eval (fun _ : ℕ ↦ F) 0
  simpa [arrival_def] using tendstoInDistribution_arrival_div
    (iIndepFun_eval_infinitePi fun _ : ℕ ↦ F) (fun n ↦ F.identDistrib_eval_infinitePi n 0) hα
    (hmap.symm ▸ hF) (hmap.symm ▸ han)

private theorem not_isDegenerate_limit (hα : α ∈ Ioo 0 1) :
    ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  rw [positiveStableMeasure_def]
  exact not_isDegenerate_stableMeasure (limit_scale_pos hα) _

/-- **The local limit theorem for windows, nonlattice case.** If the gap law is carried by no
translated lattice, then `a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0` uniformly in `x`. -/
private theorem eventually_abs_window_sub_le_of_not_isLatticeLaw [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (hL : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsLatticeLaw) (h : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |a n * (F.convolutionPower n).real (window h x) -
      h * limitDensity α ((x - h) / a n)| ≤ ε := by
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  filter_upwards [(iIndepFun_coord F).localLimit_stable_nonlattice (identDistrib_coord F)
    (map_coord F ▸ hL) (.of_forall ha) (not_isDegenerate_limit hα)
    (tendstoInDistribution_coord hα hF han) h (ε / 2) (half_pos hε)] with n hn x
  have h1 := hn (x - h) h ⟨h.coe_nonneg, le_rfl⟩
  have h0 := hn (x - h) 0 ⟨le_rfl, h.coe_nonneg⟩
  rw [measureReal_sum_coord_mem F n measurableSet_Icc, sub_add_cancel, sub_zero] at h1
  rw [measureReal_sum_coord_mem F n measurableSet_Icc, add_zero, Icc_self, zero_mul, sub_zero] at h0
  -- The window is the closed interval without its left end point.
  have hdiff : (F.convolutionPower n).real (window h x) =
      (F.convolutionPower n).real ((↑) ⁻¹' Icc (x - h) x) -
        (F.convolutionPower n).real ((↑) ⁻¹' {x - (h : ℝ)}) := by
    rw [← measureReal_sdiff (preimage_mono (singleton_subset_iff.2
      (left_mem_Icc.2 (sub_le_self _ h.coe_nonneg))))
      (measurable_coe_nnreal_real (measurableSet_singleton _)), ← preimage_sdiff, Icc_sdiff_left]
  rw [hdiff]
  rw [abs_le] at *
  constructor <;> linarith

/-- **The local limit theorem for windows, lattice case.** If the gap law is carried by `hℤ` and by
no `x' + h'ℤ` with `h' > h`, then `a n F^{∗n}((x - h, x]) - h g(h ⌊x / h⌋ / a n) → 0` uniformly in
`x`. -/
private theorem eventually_abs_window_sub_le_of_lattice [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {h : ℝ≥0} (hh : F.IsLatticeSpan h)
    (hspan : ∀ x' h' : ℝ, (h : ℝ) < h' →
      F.map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = x' + h' * j} ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |a n * (F.convolutionPower n).real (window h x) -
      h * limitDensity α (h * ⌊x / h⌋ / a n)| ≤ ε := by
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hpos : (0 : ℝ) < h := NNReal.coe_pos.2 hh.pos
  have hcar : F.map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = 0 + h * j} = 0 := by
    have hm : MeasurableSet {x : ℝ | ∃ j : ℤ, x = 0 + h * j} := by
      simpa [Set.range, eq_comm] using
        (countable_range fun j : ℤ ↦ (0 + h * j : ℝ)).measurableSet
    rw [← compl_ofPred, map_apply measurable_coe_nnreal_real hm.compl]
    refine measure_mono_null (t := (range fun n : ℕ ↦ (n : ℝ≥0) * h)ᶜ) ?_ hh.measure_compl_range
    rintro _ hp ⟨k, rfl⟩
    exact hp ⟨k, by push_cast; ring⟩
  filter_upwards [(iIndepFun_coord F).localLimit_stable_lattice_real (identDistrib_coord F)
    (map_coord F ▸ hcar) (map_coord F ▸ hspan) (.of_forall ha) (not_isDegenerate_limit hα)
    (tendstoInDistribution_coord hα hF han) (ε / h) (div_pos hε hpos)] with n hn x
  have h1 := hn ⌊x / h⌋
  simp only [mul_zero, zero_add, sub_zero] at h1
  -- The window holds exactly one lattice point.
  have hset : (F.convolutionPower n).real (window h x) =
      (infinitePi fun _ : ℕ ↦ F).real {ω | ∑ i ∈ Finset.range n, coord i ω = h * ⌊x / h⌋} := by
    refine Eq.trans ?_ (measureReal_sum_coord_mem F n (measurableSet_singleton _)).symm
    refine measureReal_congr ?_
    filter_upwards [(hh.convolutionPower n).ae_mem_range] with p ⟨k, hk⟩
    have hp : (p : ℝ) = h * k := by rw [← hk]; push_cast; ring
    have hiff : ⌊x / h⌋ = (k : ℤ) ↔ x - h < h * k ∧ h * k ≤ x := by
      rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos]
      push_cast
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    change (p : ℝ) ∈ Ioc (x - h) x ↔ (p : ℝ) ∈ ({(h * ⌊x / h⌋ : ℝ)} : Set ℝ)
    rw [mem_Ioc, mem_singleton_iff, hp, ← hiff, mul_right_inj' hpos.ne']
    exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by exact_mod_cast h.symm⟩
  rw [hset]
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne'] at h2
  convert h2 using 3
  field_simp

/-! ### The lazy gap law -/

/-- The lazy version of the gap law `F`: a gap is `0` with probability `1/2` and has law `F`
otherwise. -/
private def lazy (F : Measure ℝ≥0) : Measure ℝ≥0 :=
  Ber((1 : ℕ), 0, unitInterval.half).bind F.convolutionPower

private theorem lazy_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    lazy F = (2⁻¹ : ℝ≥0∞) • F + (2⁻¹ : ℝ≥0∞) • dirac 0 := by
  have h1 : unitInterval.toNNReal unitInterval.half = 2⁻¹ := by
    ext
    simp
  rw [lazy, bernoulliMeasure_def, unitInterval.symm_half, h1]
  ext t ht
  rw [bind_apply ht (measurable_of_countable _).aemeasurable]
  simp [lintegral_add_measure, ENNReal.smul_def]

private theorem isProbabilityMeasure_lazy (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (lazy F) :=
  ⟨by simp [lazy_eq, ENNReal.inv_two_add_inv_two]⟩

/-- The convolution powers of the lazy law are binomial averages of those of `F`. -/
private theorem measureReal_convolutionPower_lazy (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (n : ℕ) {t : Set ℝ≥0} (ht : MeasurableSet t) :
    ((lazy F).convolutionPower n).real t =
      ∫ k, (F.convolutionPower k).real t ∂Bin(n, unitInterval.half) := by
  simp only [lazy, convolutionPower_bind_convolutionPower, bernoulliMeasure_convolutionPower,
    measureReal_def]
  rw [bind_apply ht (measurable_of_countable _).aemeasurable, integral_toReal
    (measurable_of_countable _).aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]

private theorem tailFn_lazy (F : Measure ℝ≥0) [IsProbabilityMeasure F] {x : ℝ} (hx : 0 ≤ x) :
    tailFn (lazy F) x = tailFn F x / 2 := by
  have h0 : (0 : ℝ≥0) ∉ {p : ℝ≥0 | x < p} := by simpa using hx
  rw [tailFn_def, tailFn_def, lazy_eq, measureReal_def, add_apply, smul_apply, smul_apply,
    dirac_apply, indicator_of_notMem h0, smul_zero, add_zero, smul_eq_mul, ENNReal.toReal_mul,
    ← measureReal_def]
  simp [div_eq_inv_mul]

private theorem isRegularlyVarying_tailFn_lazy [IsProbabilityMeasure F]
    (hF : IsRegularlyVarying (-α) (tailFn F)) : IsRegularlyVarying (-α) (tailFn (lazy F)) := by
  refine (hF.const_mul (c := 2⁻¹) (by norm_num)).congr ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [tailFn_lazy F hx, div_eq_inv_mul]

/-- If a translated lattice `x' + h'ℤ` carries the lazy law, then `h'ℕ` carries `F`: the translated
lattice contains the atom `0`. -/
private theorem isLatticeSpan_of_map_lazy_eq_zero [IsProbabilityMeasure F] {x' h' : ℝ}
    (hh' : 0 < h') (h0 : (lazy F).map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = x' + h' * j} = 0) :
    F.IsLatticeSpan h'.toNNReal := by
  have hae : ∀ᵐ p : ℝ≥0 ∂lazy F, ∃ j : ℤ, (p : ℝ) = x' + h' * j :=
    ae_of_ae_map measurable_coe_nnreal_real.aemeasurable (ae_iff.2 h0)
  rw [lazy_eq, ae_add_measure_iff, ae_ennreal_smul_measure_iff (by simp),
    ae_ennreal_smul_measure_iff (by simp), ae_dirac_eq] at hae
  obtain ⟨hae, i, hi⟩ := hae
  refine ⟨Real.toNNReal_pos.2 hh', ?_⟩
  filter_upwards [hae] with p ⟨j, hj⟩
  have hp : (p : ℝ) = h' * (j - i : ℤ) := by
    push_cast at hi ⊢
    linear_combination hj - hi
  have hji : (0 : ℝ) ≤ (j - i : ℤ) := nonneg_of_mul_nonneg_right (hp ▸ p.coe_nonneg) hh'
  lift j - i to ℕ using by exact_mod_cast hji with k
  refine ⟨k, NNReal.coe_injective ?_⟩
  rw [hp, NNReal.coe_mul, Real.coe_toNNReal _ hh'.le]
  push_cast
  ring

/-! ### Indices of the order of `1 / F((x, ∞))` -/

/-- **A uniform bound.** For large `x`, the window `(x - h, x]` has `F^{∗n}`-mass at most `K / x`
for every index `n ≥ c / F((x, ∞))`. -/
private theorem exists_eventually_mul_window_le [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) (h : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, c ≤ n * tailFn F x →
      x * (F.convolutionPower n).real (window h x) ≤ K := by
  obtain ⟨a, ha, han⟩ := hF.exists_tendsto_mul_comp (antitone_tailFn F) (neg_lt_zero.2 hα.1)
  replace han := han.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han h
  have hC0 : 0 ≤ C := (mul_nonneg (ha _).le measureReal_nonneg).trans (hC 0 0)
  -- The norming constants of these indices are at least `b x`.
  set b : ℝ := (8 / c) ^ (-α)⁻¹
  have hb : 0 < b := by positivity
  have hbα : b ^ (-α) = 8 / c := Real.rpow_inv_rpow (by positivity) (neg_ne_zero.2 hα.1.ne')
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (han.eventually_lt_const one_lt_two)
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  refine ⟨C / b, by positivity, ?_⟩
  filter_upwards [(hF.tendsto_div b hb).eventually_const_lt
      (show 4 / c < b ^ (-α) by rw [hbα]; gcongr; norm_num),
    (tendsto_tailFn_atTop F).eventually_lt_const (show 0 < c / (n₀ + 1) by positivity),
    eventually_ge_atTop (h : ℝ), eventually_gt_atTop 0] with x hx1 hx2 hxh hx0 n hn
  have hn₀n : n₀ ≤ n := by
    by_contra! hlt
    have : (n : ℝ) ≤ n₀ + 1 := by
      have : (n : ℝ) ≤ n₀ := Nat.cast_le.2 hlt.le
      linarith
    rw [lt_div_iff₀ (by positivity)] at hx2
    nlinarith [hpos x]
  have hbx : b * x ≤ a n := by
    by_contra! hlt
    have h1 : 4 / c * tailFn F x < tailFn F (a n) :=
      ((lt_div_iff₀ (hpos x)).1 hx1).trans_le (antitone_tailFn F (by rw [mul_comm]; exact hlt.le))
    have h2 : (n : ℝ) * tailFn F (a n) < 2 := hn₀ n hn₀n
    have h3 : 4 ≤ n * (4 / c * tailFn F x) := by
      calc (4 : ℝ) = 4 / c * c := by field_simp
        _ ≤ 4 / c * (n * tailFn F x) := by gcongr
        _ = n * (4 / c * tailFn F x) := by ring
    have h4 := mul_le_mul_of_nonneg_left h1.le n.cast_nonneg
    linarith
  have hsub : window h x ⊆ Icc (x - h).toNNReal ((x - h).toNNReal + h) := fun p hp ↦ by
    rw [mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (sub_nonneg.2 hxh)]
    exact ⟨hp.1.le, by simpa using hp.2⟩
  rw [le_div_iff₀ hb]
  calc x * (F.convolutionPower n).real (window h x) * b
      = b * x * (F.convolutionPower n).real (window h x) := by ring
    _ ≤ a n * (F.convolutionPower n).real (Icc (x - h).toNNReal ((x - h).toNNReal + h)) := by
        gcongr
        · exact (ha _).le
        · exact measure_ne_top _ _
    _ ≤ C := hC n _

/-- The limit of `x F^{∗n}((x - h, x]) / h` along indices with `n F((x, ∞)) → θ`. -/
private def limitProfile (α θ : ℝ) : ℝ := θ ^ (-α⁻¹) * limitDensity α (θ ^ (-α⁻¹))

/-- From the local limit theorem to the limit along indices with `n F((x, ∞)) → θ`: it is enough
that the masses of the windows are described by the limit density at points `y x ∼ x`. -/
private theorem tendsto_mul_window_of_tendsto_sub [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {h : ℝ≥0} {y : ℝ → ℝ}
    (hy : Tendsto (fun x ↦ y x / x) atTop (𝓝 1))
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x,
      |a n * (F.convolutionPower n).real (window h x) - h * limitDensity α (y x / a n)| ≤ ε)
    {n : ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ) (hn : Tendsto (fun x ↦ n x * tailFn F x) atTop (𝓝 θ)) :
    Tendsto (fun x ↦ x * (F.convolutionPower (n x)).real (window h x)) atTop
      (𝓝 (h * limitProfile α θ)) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  have hntop : Tendsto n atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 ((hn.pos_mul_atTop hθ
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_tailFn_atTop F, .of_forall hpos⟩))).congr fun x ↦ ?_)
    simp [mul_inv_cancel_right₀ (hpos x).ne']
  -- The norming constants satisfy `x / a (n x) → θ ^ (-1/α)`.
  have hratio : Tendsto (fun x ↦ x / a (n x)) atTop (𝓝 (θ ^ (-α⁻¹))) := by
    have h1 : Tendsto (fun x ↦ tailFn F (a (n x)) / tailFn F x) atTop (𝓝 θ⁻¹) := by
      have := (han.comp hntop).div hn hθ.ne'
      rw [one_div] at this
      refine this.congr' ?_
      filter_upwards [hntop.eventually_gt_atTop 0] with x hx
      have hx' : (n x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
      simp only [Pi.div_apply, Function.comp_apply]
      field_simp
    have h2 := (hF.tendsto_div_of_tendsto_comp_div (antitone_tailFn F) (neg_lt_zero.2 hα.1)
      (inv_pos.2 hθ) tendsto_id h1).inv₀ (by positivity)
    have h3 : ((θ⁻¹) ^ (-α)⁻¹)⁻¹ = θ ^ (-α⁻¹) := by
      rw [Real.inv_rpow hθ.le, inv_inv, inv_neg]
    rw [h3] at h2
    exact h2.congr fun x ↦ by simp
  have hyratio : Tendsto (fun x ↦ y x / a (n x)) atTop (𝓝 (θ ^ (-α⁻¹))) := by
    have := hy.mul hratio
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with x hx
    field_simp
  have hsub : Tendsto (fun x ↦ a (n x) * (F.convolutionPower (n x)).real (window h x) -
      h * limitDensity α (y x / a (n x))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hntop.eventually (hloc (ε / 2) (half_pos hε))] with x hx
    rw [Real.dist_0_eq_abs]
    linarith [hx x]
  have hmain := hratio.mul (hsub.add
    ((((continuous_charFunDensity (μ := positiveStableMeasure α (Real.Gamma (1 - α)))).tendsto
      _).comp hyratio).const_mul (h : ℝ)))
  rw [zero_add] at hmain
  convert hmain using 2 with x
  · have := (ha (n x)).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  · rw [limitProfile]
    ring

/-- **The limit along proportional indices for the lazy law.** If `n F'((x, ∞)) → θ > 0`, where `F'`
is the lazy law, then `x F'^{∗n}((x - h, x])` converges to `h` times the limit profile. -/
private theorem tendsto_mul_window_lazy [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {h : ℝ≥0} (hh : F.IsRenewalWindow h)
    {n : ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hn : Tendsto (fun x ↦ n x * tailFn (lazy F) x) atTop (𝓝 θ)) :
    Tendsto (fun x ↦ x * ((lazy F).convolutionPower (n x)).real (window h x)) atTop
      (𝓝 (h * limitProfile α θ)) := by
  have := isProbabilityMeasure_lazy F
  have hF' := isRegularlyVarying_tailFn_lazy hF
  obtain ⟨a, ha, han⟩ := hF'.exists_tendsto_mul_comp (antitone_tailFn _) (neg_lt_zero.2 hα.1)
  replace han := han.comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < h := NNReal.coe_pos.2 hh.pos
  rcases isRenewalWindow_def.1 hh with hg | ⟨hL, -⟩
  · -- The window holds the lattice point `h ⌊x / h⌋`.
    have hspan : (lazy F).IsLatticeSpan h := by
      refine ⟨hg.1.pos, ?_⟩
      rw [lazy_eq, ae_add_measure_iff, ae_ennreal_smul_measure_iff (by simp),
        ae_ennreal_smul_measure_iff (by simp), ae_dirac_eq]
      exact ⟨hg.1.ae_mem_range, 0, by simp⟩
    refine tendsto_mul_window_of_tendsto_sub hα hF' (fun n ↦ ha n) han
      (y := fun x ↦ h * ⌊x / h⌋) ?_ (fun ε hε ↦ eventually_abs_window_sub_le_of_lattice hα hF'
        (fun n ↦ ha n) han hspan (fun x' h' hh' h0 ↦ ?_) hε) hθ hn
    · have := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hpos)
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Function.comp_apply, id, natCast_floor_eq_intCast_floor (by positivity)]
      field_simp
    · have := hg.2 (isLatticeSpan_of_map_lazy_eq_zero (hpos.trans hh') h0)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hpos.trans hh').le] at this
      exact hh'.not_ge this
  · refine tendsto_mul_window_of_tendsto_sub hα hF' (fun n ↦ ha n) han (y := fun x ↦ x - h) ?_
      (fun ε hε ↦ eventually_abs_window_sub_le_of_not_isLatticeLaw hα hF' (fun n ↦ ha n) han
        (fun hlat ↦ hL ?_) h hε) hθ hn
    · have := (tendsto_const_nhds (x := (h : ℝ))).div_atTop tendsto_id
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub this
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with x hx
      simp only [id]
      field_simp
    · obtain ⟨x', h', hh', h0⟩ := (isLatticeLaw_def _).1 hlat
      refine (isLatticeSpan_of_map_lazy_eq_zero hh' (x' := x') ?_).isLattice
      rw [← h0]
      congr 1
      ext x
      simp [eq_comm]

/-! ### Sums over the middle range -/

/-- Dominated convergence for uniformly bounded integrands and converging end points. -/
private theorem tendsto_intervalIntegral_of_bounded {Φ : ℝ → ℝ → ℝ} {φ a b : ℝ → ℝ} {θ₁ θ₂ K : ℝ}
    (hθ : θ₁ ≤ θ₂) (hm : ∀ x, Measurable (Φ x)) (hK : ∀ᶠ x in atTop, ∀ θ, ‖Φ x θ‖ ≤ K)
    (ha : Tendsto a atTop (𝓝 θ₁)) (hb : Tendsto b atTop (𝓝 θ₂))
    (hΦ : ∀ θ > θ₁, Tendsto (fun x ↦ Φ x θ) atTop (𝓝 (φ θ))) :
    Tendsto (fun x ↦ ∫ θ in a x..b x, Φ x θ) atTop (𝓝 (∫ θ in θ₁..θ₂, φ θ)) := by
  have h1 : Tendsto (fun x ↦ ∫ θ in θ₁..θ₂, Φ x θ) atTop (𝓝 (∫ θ in θ₁..θ₂, φ θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (.of_forall fun x ↦ (hm x).aestronglyMeasurable)
      (hK.mono fun x hx ↦ .of_forall fun θ _ ↦ hx θ) intervalIntegrable_const
      (.of_forall fun θ hθ' ↦ hΦ θ ?_)
    rw [uIoc_of_le hθ] at hθ'
    exact hθ'.1
  have h2 : Tendsto (fun x ↦ K * |θ₁ - a x| + K * |θ₂ - b x|) atTop (𝓝 0) := by
    simpa using ((ha.const_sub θ₁).abs.const_mul K).add ((hb.const_sub θ₂).abs.const_mul K)
  have h3 : Tendsto (fun x ↦ (∫ θ in a x..b x, Φ x θ) - ∫ θ in θ₁..θ₂, Φ x θ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hK] with x hx
    have hint (u v : ℝ) : IntervalIntegrable (Φ x) volume u v :=
      (intervalIntegrable_const (c := K)).mono_fun (hm x).aestronglyMeasurable
        (.of_forall fun θ ↦ (hx θ).trans (le_abs_self K))
    rw [intervalIntegral.integral_interval_sub_interval_comm (hint _ _) (hint _ _) (hint _ _)]
    exact (norm_sub_le _ _).trans (add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ hx θ)
      (intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ hx θ))
  simpa using h3.add h1

/-- **The middle range for the lazy law**, as a Riemann sum with cells of length `F'((x, ∞))`. -/
private theorem tendsto_mul_sum_lazy [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {h : ℝ≥0} (hh : F.IsRenewalWindow h)
    {N₁ N₂ : ℝ → ℕ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hN : ∀ᶠ x in atTop, N₁ x ≤ N₂ x)
    (hN₁ : Tendsto (fun x ↦ N₁ x * tailFn (lazy F) x) atTop (𝓝 θ₁))
    (hN₂ : Tendsto (fun x ↦ N₂ x * tailFn (lazy F) x) atTop (𝓝 θ₂)) :
    Tendsto (fun x ↦ x * tailFn (lazy F) x *
      ∑ n ∈ Finset.Ioc (N₁ x) (N₂ x), ((lazy F).convolutionPower n).real (window h x)) atTop
      (𝓝 (h * ∫ θ in θ₁..θ₂, limitProfile α θ)) := by
  have := isProbabilityMeasure_lazy F
  have hF' := isRegularlyVarying_tailFn_lazy hF
  have hpos := hF'.pos_of_antitone (antitone_tailFn _)
  set t := tailFn (lazy F)
  have hθ : θ₁ ≤ θ₂ := le_of_tendsto_of_tendsto hN₁ hN₂
    (hN.mono fun x hx ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hx) (hpos x).le)
  set ι : ℝ → ℝ → ℕ := fun x θ ↦ N₁ x + intervalCellIndex (N₁ x * t x) (t x) θ
  set Φ : ℝ → ℝ → ℝ := fun x θ ↦ x * ((lazy F).convolutionPower (ι x θ)).real (window h x)
  obtain ⟨K, -, hK⟩ := exists_eventually_mul_window_le hα hF' h (half_pos hθ₁)
  have hbound : ∀ᶠ x in atTop, ∀ θ, ‖Φ x θ‖ ≤ K := by
    filter_upwards [hK, hN₁.eventually_const_lt (half_lt_self hθ₁), eventually_ge_atTop 0]
      with x hx hx1 hx0 θ
    rw [Real.norm_of_nonneg (mul_nonneg hx0 measureReal_nonneg)]
    refine hx _ (hx1.le.trans (mul_le_mul_of_nonneg_right ?_ (hpos x).le))
    exact Nat.cast_le.2 (Nat.le_add_right _ _)
  have hlim (θ : ℝ) (hθ' : θ > θ₁) :
      Tendsto (fun x ↦ Φ x θ) atTop (𝓝 (h * limitProfile α θ)) := by
    refine tendsto_mul_window_lazy hα hF hh (hθ₁.trans hθ') ?_
    have ht : Tendsto (fun x ↦ θ + t x) atTop (𝓝 θ) := by
      simpa using (tendsto_tailFn_atTop (lazy F)).const_add θ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_ <;>
      filter_upwards [hN₁.eventually_lt_const hθ'] with x hx
    all_goals
      have hq : 0 ≤ (θ - N₁ x * t x) / t x := div_nonneg (sub_nonneg.2 hx.le) (hpos x).le
      have hq' : (θ - N₁ x * t x) / t x * t x = θ - N₁ x * t x :=
        div_mul_cancel₀ _ (hpos x).ne'
      simp only [ι, intervalCellIndex_def, Nat.cast_add, add_mul]
    · linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil ((θ - N₁ x * t x) / t x)) (hpos x).le]
    · linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hq).le (hpos x).le]
  have hmain := tendsto_intervalIntegral_of_bounded hθ (fun x ↦ (measurable_from_nat
    (f := fun k ↦ x * ((lazy F).convolutionPower (N₁ x + k)).real (window h x))).comp
      (measurable_intervalCellIndex _ _)) hbound hN₁ hN₂ hlim
  rw [intervalIntegral.integral_const_mul] at hmain
  refine hmain.congr' ?_
  filter_upwards [hN] with x hx
  have hend : (N₂ x : ℝ) * t x = N₁ x * t x + (N₂ x - N₁ x : ℕ) * t x := by
    rw [Nat.cast_sub hx]
    ring
  rw [hend]
  refine (intervalIntegral_comp_intervalCellIndex
    (fun k ↦ x * ((lazy F).convolutionPower (N₁ x + k)).real (window h x)) _ _ _).trans ?_
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
    Nat.add_sub_add_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, add_right_comm, add_assoc]
  ring

/-- The substitution `θ = z ^ (-α)` turns the limit profile into the limit density. -/
private theorem intervalIntegral_limitProfile (hα : α ∈ Ioo 0 1) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ : θ₁ ≤ θ₂) : ∫ θ in θ₁..θ₂, limitProfile α θ =
      α * ∫ z in Ioc (θ₂ ^ (-α⁻¹)) (θ₁ ^ (-α⁻¹)), z ^ (-α)
        ∂positiveStableMeasure α (Real.Gamma (1 - α)) := by
  have hθ₂ := hθ₁.trans_le hθ
  have hα0 := hα.1.ne'
  set b := θ₂ ^ (-α⁻¹)
  set c := θ₁ ^ (-α⁻¹)
  have hb : 0 < b := by positivity
  have hbc : b ≤ c := Real.rpow_le_rpow_of_nonpos hθ₁ hθ (by simpa using hα.1.le)
  have hinv {θ : ℝ} (hθ : 0 < θ) : (θ ^ (-α⁻¹)) ^ (-α) = θ := by
    rw [← Real.rpow_mul hθ.le, neg_mul_neg, inv_mul_cancel₀ hα0, Real.rpow_one]
  have hmem {z : ℝ} (hz : z ∈ uIcc b c) : 0 < z := hb.trans_le (uIcc_of_le hbc ▸ hz).1
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := b) (b := c)
    (f := fun z ↦ z ^ (-α)) (f' := fun z ↦ -α * z ^ (-α - 1)) (g := limitProfile α)
    (fun z hz ↦ Real.hasDerivAt_rpow_const (.inl (hmem hz).ne'))
    (fun z hz ↦ (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (.inl (hmem hz).ne'))).continuousWithinAt) ?_
  · rw [hinv hθ₁, hinv hθ₂] at hsub
    rw [intervalIntegral.integral_symm, ← hsub, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hbc, ← integral_const_mul, positiveStableMeasure_def,
      eq_withDensity_charFunDensity (integrable_charFun_stableMeasure α 1 (limit_scale_pos hα) _),
      setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _
        measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have hz0 := hb.trans hz.1
    simp only [Function.comp_apply, limitProfile]
    rw [← Real.rpow_mul hz0.le, neg_mul_neg, mul_inv_cancel₀ hα0, Real.rpow_one, limitDensity,
      positiveStableMeasure_def, ENNReal.toReal_ofReal (charFunDensity_nonneg _), smul_eq_mul,
      Real.rpow_sub_one hz0.ne']
    field_simp
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (hmem hz) _).ne'
    have hcont := Real.continuousAt_rpow_const (z ^ (-α)) (-α⁻¹) (.inl hz0)
    exact (hcont.mul (continuous_charFunDensity.continuousAt.comp hcont)).continuousWithinAt

/-! ### From the lazy law to the gap law -/

/-- The binomial fluctuations around the end points of the middle range are negligible. -/
private theorem tendsto_tailFn_mul_rpow {N : ℝ → ℕ} {θ : ℝ}
    (hN : Tendsto (fun x ↦ N x * tailFn F x) atTop (𝓝 θ)) :
    Tendsto (fun x ↦ tailFn F x * (5 * (N x : ℝ) ^ (2 / 3 : ℝ) + 4)) atTop (𝓝 0) := by
  have ht := tendsto_tailFn_atTop F
  have h1 := (hN.rpow_const (p := (2 / 3 : ℝ)) (.inr (by norm_num))).mul
    (ht.rpow_const (p := (1 / 3 : ℝ)) (.inr (by norm_num)))
  have h2 := (h1.const_mul 5).add (ht.const_mul 4)
  rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero, mul_zero, add_zero] at h2
  refine h2.congr fun x ↦ ?_
  have h0 := tailFn_nonneg F x
  have h3 : tailFn F x ^ (2 / 3 : ℝ) * tailFn F x ^ (1 / 3 : ℝ) = tailFn F x := by
    rw [← Real.rpow_add' h0 (by norm_num)]
    norm_num
  rw [Real.mul_rpow (Nat.cast_nonneg _) h0]
  linear_combination 5 * (N x : ℝ) ^ (2 / 3 : ℝ) * h3

/-- The indices below half of the middle range are exponentially unlikely. -/
private theorem tendsto_mul_exp_neg [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {N : ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hN : Tendsto (fun x ↦ N x * tailFn F x) atTop (𝓝 θ)) :
    Tendsto (fun x ↦ x * Real.exp (-(N x / 8))) atTop (𝓝 0) := by
  have hα0 := hα.1
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α / 2)⁻¹ (θ / 16)
    (by positivity)).comp (tendsto_rpow_atTop (half_pos hα0))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 0] with x hx
    positivity
  filter_upwards [eventually_gt_atTop 0, hN.eventually_const_lt (half_lt_self hθ),
    hF.eventually_rpow_le_and_le_rpow (antitone_tailFn F).measurable (half_pos hα0)]
    with x hx h1 h2
  have h3 : θ / 2 * x ^ (α / 2) ≤ N x := by
    have h4 : tailFn F x ≤ (x ^ (α / 2))⁻¹ := by
      rw [← Real.rpow_neg hx.le]
      exact h2.2.trans_eq (by ring_nf)
    have h5 := h1.le.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
    rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h5
  rw [Function.comp_apply, Real.rpow_rpow_inv hx.le (by positivity)]
  gcongr
  linarith

/-- The error in replacing the convolution powers of `F` over a range of indices by those of the
lazy law over the doubled range, for a fixed window. -/
private theorem mul_abs_sum_sub_half_sum_lazy_le [IsProbabilityMeasure F] {h x K : ℝ} (hx : 0 < x)
    (hK0 : 0 ≤ K) {N₁ N₂ : ℕ}
    (hK : ∀ k, N₁ / 2 < k → x * (F.convolutionPower k).real (window h x) ≤ K) :
    x * |∑ n ∈ Finset.Ioc N₁ N₂, (F.convolutionPower n).real (window h x) -
      (∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), ((lazy F).convolutionPower n).real (window h x)) / 2| ≤
      K * (5 * (N₂ : ℝ) ^ (2 / 3 : ℝ) + 4) + N₂ * (x * Real.exp (-(N₁ / 8))) := by
  have hlow : ∑ n ∈ Finset.Ioc (2 * N₁) (2 * N₂), Bin(n, unitInterval.half).real (Iic (N₁ / 2)) ≤
      2 * N₂ * Real.exp (-(N₁ / 8)) := by
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(N₁ / 8))) fun n hn ↦ ?_).trans ?_
    · refine (measureReal_mono (s₂ := {j : ℕ | (j : ℝ) ≤ N₁ / 2}) ?_).trans
        (binomial_real_le_half_le_exp_neg (Nat.cast_nonneg N₁) ?_)
      · exact fun j hj ↦ (Nat.cast_le.2 (mem_Iic.1 hj)).trans <| by
          exact_mod_cast Nat.cast_div_le (α := ℝ) (m := N₁) (n := 2)
      · have : ((2 * N₁ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Finset.mem_Ioc.1 hn).1.le
        push_cast at this
        rw [unitInterval.coe_half]
        linarith
    · rw [nsmul_eq_mul, Nat.card_Ioc]
      gcongr
      exact_mod_cast Nat.sub_le _ _
  have hmain := abs_sum_Ioc_sub_half_sum_integral_binomial_half_le (N₂ := N₂)
    (s := fun k ↦ (F.convolutionPower k).real (window h x)) (A := 1) (B := K / x)
    (Nat.div_le_self N₁ 2) (by positivity) (fun _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_le_one) (fun k hk _ ↦ (le_div_iff₀' hx).2 (hK k hk))
  simp_rw [← measureReal_convolutionPower_lazy F _ (measurableSet_window h x), one_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at hmain
  calc _ ≤ x * ((K / x * (5 * (N₂ : ℝ) ^ (2 / 3 : ℝ) + 4) +
          2 * N₂ * Real.exp (-(N₁ / 8))) / 2) := by
        refine mul_le_mul_of_nonneg_left (hmain.trans ?_) hx.le
        gcongr
        exact sum_binomial_half_real_compl_Ioc_le N₁ N₂
    _ = K * (5 * (N₂ : ℝ) ^ (2 / 3 : ℝ) + 4) / 2 + N₂ * (x * Real.exp (-(N₁ / 8))) := by
        field_simp
    _ ≤ _ := by
        gcongr
        exact half_le_self (by positivity)

/-- The middle range for the gap law, with ordered cutoffs. -/
private theorem tendsto_mul_sum_Ioc_of_le [IsProbabilityMeasure F] (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn F)) {h : ℝ≥0} (hh : F.IsRenewalWindow h)
    {N₁ N₂ : ℝ → ℕ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hN : ∀ x, N₁ x ≤ N₂ x)
    (hN₁ : Tendsto (fun x ↦ N₁ x * tailFn F x) atTop (𝓝 θ₁))
    (hN₂ : Tendsto (fun x ↦ N₂ x * tailFn F x) atTop (𝓝 θ₂)) :
    Tendsto (fun x ↦ x * tailFn F x *
      ∑ n ∈ Finset.Ioc (N₁ x) (N₂ x), (F.convolutionPower n).real (window h x)) atTop
      (𝓝 (h * ∫ θ in θ₁..θ₂, limitProfile α θ)) := by
  have hdouble {N : ℝ → ℕ} {θ : ℝ} (hN : Tendsto (fun x ↦ N x * tailFn F x) atTop (𝓝 θ)) :
      Tendsto (fun x ↦ (2 * N x : ℕ) * tailFn (lazy F) x) atTop (𝓝 θ) := by
    refine hN.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [tailFn_lazy F hx, Nat.cast_mul]
    push_cast
    ring
  have hlazy := tendsto_mul_sum_lazy hα hF hh hθ₁ (.of_forall fun x ↦ Nat.mul_le_mul_left 2 (hN x))
    (hdouble hN₁) (hdouble hN₂)
  obtain ⟨K, hK0, hK⟩ := exists_eventually_mul_window_le hα hF h (c := θ₁ / 4) (by positivity)
  have herr := ((tendsto_tailFn_mul_rpow hN₂).const_mul K).add
    (hN₂.mul (tendsto_mul_exp_neg hα hF hθ₁ hN₁))
  rw [mul_zero, mul_zero, add_zero] at herr
  rw [← sub_zero (_ * _)] at hlazy ⊢
  suffices hdiff : Tendsto (fun x ↦ x * tailFn (lazy F) x * ∑ n ∈ Finset.Ioc (2 * N₁ x) (2 * N₂ x),
      ((lazy F).convolutionPower n).real (window h x) - x * tailFn F x *
      ∑ n ∈ Finset.Ioc (N₁ x) (N₂ x), (F.convolutionPower n).real (window h x)) atTop (𝓝 0) by
    simpa using hlazy.sub hdiff
  refine squeeze_zero_norm' ?_ herr
  filter_upwards [hK, eventually_gt_atTop 0, hN₁.eventually_const_lt (half_lt_self hθ₁)]
    with x hKx hx hx1
  have ht := tailFn_nonneg F x
  have hstep := mul_abs_sum_sub_half_sum_lazy_le (F := F) (h := h) hx hK0 (N₁ := N₁ x) (N₂ := N₂ x)
    fun k hk ↦ hKx k <| by
      have h1 : (N₁ x : ℝ) ≤ 2 * k := by exact_mod_cast (by lia : N₁ x ≤ 2 * k)
      linarith [mul_le_mul_of_nonneg_right h1 ht]
  have hfactor (A B : ℝ) : |x * tailFn F x * A - x * (tailFn F x / 2) * B| =
      tailFn F x * (x * |A - B / 2|) := by
    rw [show x * tailFn F x * A - x * (tailFn F x / 2) * B = tailFn F x * x * (A - B / 2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg ht hx.le), mul_assoc]
  rw [tailFn_lazy F hx.le, norm_sub_rev, Real.norm_eq_abs, hfactor]
  exact (mul_le_mul_of_nonneg_left hstep ht).trans_eq (by ring)

/-! ### The middle range -/

/-- **The middle range of a renewal sum.** Let the gap law `F` have a tail `F((x, ∞))` that is
regularly varying with index `-α`, `α ∈ (0, 1)`, and let `h` be the greatest lattice span of `F`, or
any positive number if `F` is nonlattice. If `N₁ F((x, ∞)) → θ₁ > 0` and `N₂ F((x, ∞)) → θ₂ > 0`,
then

`x F((x, ∞)) ∑_{N₁ < n ≤ N₂} F^{∗n}((x - h, x]) → h α ∫ z ^ (-α) dν(z)`,

where the integral is over `θ₂ ^ (-1 / α) < z ≤ θ₁ ^ (-1 / α)` and `ν` is the positive stable law
with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem tendsto_mul_tailFn_mul_sum_Ioc_convolutionPower [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {h : ℝ≥0}
    (hh : F.IsRenewalWindow h) {N₁ N₂ : ℝ → ℕ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hN₁ : Tendsto (fun x ↦ N₁ x * tailFn F x) atTop (𝓝 θ₁))
    (hN₂ : Tendsto (fun x ↦ N₂ x * tailFn F x) atTop (𝓝 θ₂)) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x * ∑ n ∈ Finset.Ioc (N₁ x) (N₂ x),
      (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x)) atTop
      (𝓝 (h * (α * ∫ z in Ioc (θ₂ ^ (-α⁻¹)) (θ₁ ^ (-α⁻¹)), z ^ (-α)
        ∂positiveStableMeasure α (Real.Gamma (1 - α))))) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  have hmax : Tendsto (fun x ↦ (max (N₁ x) (N₂ x) : ℕ) * tailFn F x) atTop (𝓝 (max θ₁ θ₂)) :=
    (hN₁.max hN₂).congr fun x ↦ by rw [Nat.cast_max, max_mul_of_nonneg _ _ (hpos x).le]
  have hset : Ioc (max θ₁ θ₂ ^ (-α⁻¹)) (θ₁ ^ (-α⁻¹)) = Ioc (θ₂ ^ (-α⁻¹)) (θ₁ ^ (-α⁻¹)) := by
    rcases le_total θ₁ θ₂ with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Ioc_self,
        Ioc_eq_empty (Real.rpow_le_rpow_of_nonpos hθ₂ h (by simpa using hα.1.le)).not_gt]
  have := tendsto_mul_sum_Ioc_of_le hα hF hh hθ₁ (fun x ↦ le_max_left (N₁ x) (N₂ x)) hN₁ hmax
  rw [intervalIntegral_limitProfile hα hθ₁ (le_max_left _ _), hset] at this
  refine this.congr fun x ↦ ?_
  congr 2
  ext n
  simp only [Finset.mem_Ioc, le_max_iff]
  lia

/-- The number of indices up to `1 / F((c x, ∞))` is asymptotic to `c ^ α / F((x, ∞))`. -/
private theorem tendsto_floor_inv_tailFn_mul [IsProbabilityMeasure F]
    (hF : IsRegularlyVarying (-α) (tailFn F)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ (⌊(tailFn F (c * x))⁻¹⌋₊ : ℝ) * tailFn F x) atTop (𝓝 (c ^ α)) := by
  have hpos := hF.pos_of_antitone (antitone_tailFn F)
  have h1 : Tendsto (fun x ↦ (tailFn F (c * x))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨(tendsto_tailFn_atTop F).comp (tendsto_id.const_mul_atTop hc), .of_forall fun _ ↦ hpos _⟩)
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).mul
    ((hF.tendsto_div c hc).inv₀ (by positivity))
  rw [Real.rpow_neg hc.le, inv_inv, one_mul] at h2
  refine h2.congr fun x ↦ ?_
  have := (hpos (c * x)).ne'
  have := (hpos x).ne'
  simp only [Function.comp_apply, mul_comm x c]
  field_simp

/-- **The middle range between `1 / F((δx, ∞))` and `1 / F((x / δ, ∞))`.** Let the gap law `F` have
a tail `F((x, ∞))` that is regularly varying with index `-α`, `α ∈ (0, 1)`, and let `h` be the
greatest lattice span of `F`, or any positive number if `F` is nonlattice. For every `δ > 0`,

`x F((x, ∞)) ∑ F^{∗n}((x - h, x]) → h α ∫_{(δ, 1/δ]} z ^ (-α) dν(z)`,

where the sum is over `1 / F((δx, ∞)) < n ≤ 1 / F((x / δ, ∞))` and `ν` is the positive stable law
with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. As `δ → 0` the limit tends to `h sin(πα) / π`,
by `TauCeti.Probability.tendsto_mul_setIntegral_Ioc_rpow_neg_positiveStableMeasure_Gamma`. -/
theorem tendsto_mul_tailFn_mul_sum_middle_convolutionPower [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {h : ℝ≥0}
    (hh : F.IsRenewalWindow h) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ x * tailFn F x *
      ∑ n ∈ Finset.Ioc ⌊(tailFn F (δ * x))⁻¹⌋₊ ⌊(tailFn F (x / δ))⁻¹⌋₊,
        (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x)) atTop
      (𝓝 (h * (α * ∫ z in Ioc δ δ⁻¹, z ^ (-α)
        ∂positiveStableMeasure α (Real.Gamma (1 - α))))) := by
  have hα0 := hα.1.ne'
  have h2 := tendsto_floor_inv_tailFn_mul hF (inv_pos.2 hδ)
  simp_rw [inv_mul_eq_div] at h2
  convert tendsto_mul_tailFn_mul_sum_Ioc_convolutionPower hα hF hh (by positivity)
    (by positivity) (tendsto_floor_inv_tailFn_mul hF hδ) h2 using 7
  · rw [← Real.rpow_mul (by positivity), mul_neg, mul_inv_cancel₀ hα0, Real.rpow_neg_one, inv_inv]
  · rw [← Real.rpow_mul hδ.le, mul_neg, mul_inv_cancel₀ hα0, Real.rpow_neg_one]

end MeasureTheory.Measure
