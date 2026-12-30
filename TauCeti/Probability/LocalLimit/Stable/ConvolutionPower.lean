/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.Probability.Distributions.Stable.Positive
public import TauCeti.Probability.Renewal.Lattice.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.Probability.Renewal.StableLimit

/-!
# Local limit theorems for convolution powers of a law with a regularly varying tail

Let `F` be a probability law on `[0, ∞)` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `α ∈ (0, 1)`, and let `a` be a norming, `n F((a n, ∞)) → 1`. The sum of `n` independent
variables of law `F`, divided by `a n`, converges in distribution to the positive stable law `ν`
with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. This file states the corresponding local limit
theorems for the mass that the convolution power `F^{∗n}`, the law of that sum, gives to a window
`(x - h, x]`. With `g` the continuous density of `ν`, and uniformly in the real `x`:

* if `F` is carried by no translated lattice, then `a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0`
  for every `h ≥ 0`;
* if `F` is carried by `hℤ` and by no translate of a sparser lattice, then
  `a n F^{∗n}((x - h, x]) - h g(h ⌊x / h⌋ / a n) → 0`, where `h ⌊x / h⌋` is the point of `hℤ` in the
  window.

They follow from the local limit theorems for sums of independent real variables, applied to the
coordinates of an infinite product of copies of `F`.

## Main results

* `MeasureTheory.Measure.localLimit_convolutionPower_nonlattice`: the first statement.
* `MeasureTheory.Measure.localLimit_convolutionPower_lattice`: the second statement.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorems 8.4.1 and 8.4.2, p. 351.
-/

public section

open Filter Set Topology ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal

namespace MeasureTheory.Measure

variable {α : ℝ}

/-- The sum of `n` coordinates has the law `F^{∗n}`. -/
private theorem measureReal_sum_eval_mem (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ)
    {t : Set ℝ} (ht : MeasurableSet t) :
    (infinitePi fun _ : ℕ ↦ F).real {ω | ∑ i ∈ Finset.range n, (ω i : ℝ) ∈ t} =
      (F.convolutionPower n).real ((↑) ⁻¹' t) := by
  simpa only [Finset.card_range, NNReal.coe_sum, preimage] using
    (F.hasLaw_finset_sum_infinitePi_convolutionPower (Finset.range n)).measureReal_eq
      (p := fun p : ℝ≥0 ↦ (p : ℝ) ∈ t) (measurable_coe_nnreal_real ht)

/-- The normed sums of the coordinates converge in distribution to the positive stable law. -/
private theorem tendstoInDistribution_sum_eval_div (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    haveI := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
    TendstoInDistribution (fun n (ω : ℕ → ℝ≥0) ↦ (∑ i ∈ Finset.range n, (ω i : ℝ) - 0) / a n) atTop
      id (fun _ ↦ infinitePi fun _ : ℕ ↦ F) (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  have hiid := F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hmap := hiid.map_eq 0
  simpa [arrival_def] using tendstoInDistribution_arrival_div hiid.iIndepFun
    (fun n ↦ hiid.identDistrib n 0) hα (hmap.symm ▸ hF) (hmap.symm ▸ han)

private theorem not_isDegenerate_limit (hα : α ∈ Ioo 0 1) :
    ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
  rw [positiveStableMeasure_def]
  exact not_isDegenerate_stableMeasure
    (positiveStableScale_pos hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))) _

/-- **The local limit theorem for convolution powers, nonlattice case.** Let `F` be a probability
law on `[0, ∞)` which is carried by no translated lattice and whose tail is regularly varying with
index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then, for every `h ≥ 0`,
`a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0` uniformly in the real `x`, where `g` is the
density of the positive stable law with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_convolutionPower_nonlattice (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (hL : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsLatticeLaw) (h : ℝ≥0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |a n * (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) -
        h * (positiveStableMeasure α (Real.Gamma (1 - α))).charFunDensity ((x - h) / a n)| ≤ ε := by
  intro ε hε
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hiid := (F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    measurable_coe_nnreal_real
  have ha := (hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn F) tendsto_natCast_atTop_atTop
    han).eventually_gt_atTop 0
  filter_upwards [hiid.iIndepFun.localLimit_stable_nonlattice (hiid.identDistrib · 0)
    (hiid.map_eq 0 ▸ hL) ha (not_isDegenerate_limit hα)
    (tendstoInDistribution_sum_eval_div F hα hF han) h (ε / 2) (half_pos hε)] with n hn x
  simp only [Function.comp_apply] at hn
  have h1 := hn (x - h) h ⟨h.coe_nonneg, le_rfl⟩
  have h0 := hn (x - h) 0 ⟨le_rfl, h.coe_nonneg⟩
  rw [measureReal_sum_eval_mem F n measurableSet_Icc, sub_add_cancel, sub_zero] at h1
  rw [measureReal_sum_eval_mem F n measurableSet_Icc, add_zero, Icc_self, zero_mul, sub_zero] at h0
  -- The window is the closed interval without its left end point.
  have hdiff : (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) =
      (F.convolutionPower n).real ((↑) ⁻¹' Icc (x - h) x) -
        (F.convolutionPower n).real ((↑) ⁻¹' {x - (h : ℝ)}) := by
    rw [← measureReal_sdiff (preimage_mono (singleton_subset_iff.2
      (left_mem_Icc.2 (sub_le_self _ h.coe_nonneg))))
      (measurable_coe_nnreal_real (measurableSet_singleton _)), ← preimage_sdiff, Icc_sdiff_left]
  rw [hdiff]
  rw [abs_le] at *
  constructor <;> linarith

/-- For a law on `hℕ`, the window `(x - h, x]` holds exactly one lattice point, `h ⌊x / h⌋`. -/
private theorem measureReal_window_eq_of_isLatticeSpan {μ : Measure ℝ≥0} {h : ℝ≥0}
    (hh : μ.IsLatticeSpan h) (x : ℝ) :
    μ.real ((↑) ⁻¹' Ioc (x - h) x) = μ.real ((↑) ⁻¹' {(h * ⌊x / h⌋ : ℝ)}) := by
  have hpos : (0 : ℝ) < h := NNReal.coe_pos.2 hh.pos
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hh.ae_mem_range] with p ⟨k, hk⟩
  have hp : (p : ℝ) = h * k := by rw [← hk]; push_cast; ring
  have hiff : ⌊x / h⌋ = (k : ℤ) ↔ x - h < h * k ∧ h * k ≤ x := by
    rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [mem_preimage, mem_Ioc, mem_singleton_iff]
  rw [hp, ← hiff, mul_right_inj' hpos.ne', eq_comm]
  norm_cast

/-- **The local limit theorem for convolution powers, lattice case.** Let `F` be a probability law
on `[0, ∞)` which is carried by `hℤ` and by no `x' + h'ℤ` with `h' > h`, and whose tail is regularly
varying with index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then
`a n F^{∗n}((x - h, x]) - h g(h ⌊x / h⌋ / a n) → 0` uniformly in the real `x`, where `g` is the
density of the positive stable law with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_convolutionPower_lattice (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {h : ℝ≥0} (hh : F.IsLatticeSpan h)
    (hspan : ∀ x' h' : ℝ, (h : ℝ) < h' →
      F.map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = x' + h' * j} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |a n * (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) -
        h * (positiveStableMeasure α (Real.Gamma (1 - α))).charFunDensity (h * ⌊x / h⌋ / a n)| ≤
          ε := by
  intro ε hε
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
  have hiid := (F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    measurable_coe_nnreal_real
  have ha := (hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn F) tendsto_natCast_atTop_atTop
    han).eventually_gt_atTop 0
  filter_upwards [hiid.iIndepFun.localLimit_stable_lattice_real (hiid.identDistrib · 0)
    (hiid.map_eq 0 ▸ hcar) (hiid.map_eq 0 ▸ hspan) ha (not_isDegenerate_limit hα)
    (tendstoInDistribution_sum_eval_div F hα hF han) (ε / h) (div_pos hε hpos)] with n hn x
  simp only [Function.comp_apply] at hn
  have h1 := hn ⌊x / h⌋
  simp only [mul_zero, zero_add, sub_zero] at h1
  rw [measureReal_window_eq_of_isLatticeSpan (hh.convolutionPower n) x,
    ← measureReal_sum_eval_mem F n (measurableSet_singleton _)]
  simp only [mem_singleton_iff]
  -- Multiply the limit theorem for the lattice points by `h`.
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rwa [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne', mul_sub,
    ← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at h2

end MeasureTheory.Measure
