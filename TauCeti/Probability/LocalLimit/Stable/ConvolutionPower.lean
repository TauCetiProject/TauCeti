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

* `MeasureTheory.Measure.localLimit_stable_nonlattice_convolutionPower`: the first statement.
* `MeasureTheory.Measure.localLimit_stable_lattice_convolutionPower`: the second statement.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1989, Theorems 8.4.1 and 8.4.2, p. 351.
-/

public section

open Filter Set Topology ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal

namespace MeasureTheory.Measure

variable {α : ℝ}

/-- **The local limit theorem for convolution powers, nonlattice case.** Let `F` be a probability
law on `[0, ∞)` which is carried by no translated lattice and whose tail is regularly varying with
index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then, for every `h ≥ 0`,
`a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0` uniformly in the real `x`, where `g` is the
density of the positive stable law with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_stable_nonlattice_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (hL : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsLatticeLaw) (h : ℝ≥0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |a n * (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) -
        h * (positiveStableMeasure α (Real.Gamma (1 - α))).charFunDensity ((x - h) / a n)| ≤ ε := by
  intro ε hε
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hν := not_isDegenerate_positiveStableMeasure hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))
  have hiid := (F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    measurable_coe_nnreal_real
  have ha := (hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn F) tendsto_natCast_atTop_atTop
    han).eventually_gt_atTop 0
  filter_upwards [hiid.iIndepFun.localLimit_stable_nonlattice (b := fun _ ↦ 0)
    (hiid.identDistrib · 0) (hiid.map_eq 0 ▸ hL) ha hν
    (by simpa using tendstoInDistribution_sum_eval_infinitePi_div F hα hF han) h (ε / 2)
      (half_pos hε)] with n hn x
  simp only [Function.comp_apply] at hn
  have hmass {t : Set ℝ} (ht : MeasurableSet t) :=
    infinitePi_real_setOf_sum_coe_mem F (Finset.range n) ht
  simp only [Finset.card_range] at hmass
  have h1 := hn (x - h) h ⟨h.coe_nonneg, le_rfl⟩
  have h0 := hn (x - h) 0 ⟨le_rfl, h.coe_nonneg⟩
  rw [hmass measurableSet_Icc, sub_add_cancel, sub_zero] at h1
  rw [hmass measurableSet_Icc, add_zero, Icc_self, zero_mul, sub_zero] at h0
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

/-- **The local limit theorem for convolution powers, lattice case.** Let `F` be a probability law
on `[0, ∞)` which is carried by `hℤ` and by no `x' + h'ℤ` with `h' > h`, and whose tail is regularly
varying with index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then
`a n F^{∗n}((x - h, x]) - h g(h ⌊x / h⌋ / a n) → 0` uniformly in the real `x`, where `g` is the
density of the positive stable law with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_stable_lattice_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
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
  have hν := not_isDegenerate_positiveStableMeasure hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))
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
  filter_upwards [hiid.iIndepFun.localLimit_stable_lattice_real (b := fun _ ↦ 0)
    (hiid.identDistrib · 0) (hiid.map_eq 0 ▸ hcar) (hiid.map_eq 0 ▸ hspan) ha hν
    (by simpa using tendstoInDistribution_sum_eval_infinitePi_div F hα hF han) (ε / h)
      (div_pos hε hpos)] with n hn x
  simp only [Function.comp_apply] at hn
  have h1 := hn ⌊x / h⌋
  simp only [mul_zero, zero_add, sub_zero] at h1
  have hmass := infinitePi_real_setOf_sum_coe_mem F (Finset.range n)
    (measurableSet_singleton (h * ⌊x / h⌋ : ℝ))
  rw [Finset.card_range] at hmass
  simp only [mem_singleton_iff] at hmass
  rw [(hh.convolutionPower n).measureReal_preimage_Ioc_sub_eq x, ← hmass]
  -- Multiply the limit theorem for the lattice points by `h`.
  have key (P g : ℝ) : a n * P - h * g = h * (a n / h * P - g) := by field_simp
  rw [key, abs_mul, abs_of_pos hpos]
  exact (le_div_iff₀' hpos).1 h1

end MeasureTheory.Measure
