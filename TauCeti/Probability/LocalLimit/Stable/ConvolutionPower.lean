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
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.Probability.Renewal.StableLimit

/-!
# Local limit theorems for convolution powers of a law with a regularly varying tail

Let `F` be a probability law on `[0, ∞)` whose tail `F((x, ∞))` is regularly varying with index
`-α`, `α ∈ (0, 1)`, and let `a` be a norming, `n F((a n, ∞)) → 1`. The sum of `n` independent
variables of law `F`, divided by `a n`, converges in distribution to the positive stable law `ν`
with Laplace transform `λ ↦ exp (-Γ(1 - α) λ ^ α)`. This file states the corresponding local limit
theorems for the mass that the convolution power `F^{∗n}`, the law of that sum, gives to a window
`(x - h, x]`. With `g` the continuous density of `ν`, and uniformly in the real `x`:

* if `F` is carried by no translated lattice, then
  `a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0`, uniformly also in `h ∈ [0, H]` for every `H`;
* if `F` is carried by the translated lattice `x₀ + hℤ` and by no translate of a sparser lattice,
  then `a n F^{∗n}((x - h, x]) - h g(yₙ / a n) → 0`, where `yₙ = n x₀ + h ⌊(x - n x₀) / h⌋` is the
  only point in the window of the translated lattice `n x₀ + hℤ`, which carries `F^{∗n}`.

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
index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then, for every `H ≥ 0`,
`a n F^{∗n}((x - h, x]) - h g((x - h) / a n) → 0` uniformly in the real `x` and in `h ∈ [0, H]`,
where `g` is the density of the positive stable law with Laplace transform
`λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_stable_nonlattice_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (hL : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsLatticeLaw) (H : ℝ≥0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h : ℝ≥0, h ≤ H →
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
    (by simpa using tendstoInDistribution_sum_eval_infinitePi_div F hα hF han) H (ε / 2)
      (half_pos hε)] with n hn x h hh
  simp only [Function.comp_apply] at hn
  have hmass {t : Set ℝ} (ht : MeasurableSet t) :=
    infinitePi_real_setOf_sum_coe_mem F (Finset.range n)
      (measurable_coe_nnreal_real ht).nullMeasurableSet
  simp only [Finset.card_range] at hmass
  have h1 := hn (x - h) h ⟨h.coe_nonneg, NNReal.coe_le_coe.2 hh⟩
  have h0 := hn (x - h) 0 ⟨le_rfl, H.coe_nonneg⟩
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
on `[0, ∞)` which is carried by `x₀ + hℤ` and by no `x' + h'ℤ` with `h' > h` (so `h > 0`), and whose
tail is regularly varying with index `-α`, `α ∈ (0, 1)`, and let `n F((a n, ∞)) → 1`. Then
`a n F^{∗n}((x - h, x]) - h g((n x₀ + h ⌊(x - n x₀) / h⌋) / a n) → 0` uniformly in the real `x`,
where `g` is the density of the positive stable law with Laplace transform
`λ ↦ exp (-Γ(1 - α) λ ^ α)`. -/
theorem localLimit_stable_lattice_convolutionPower (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) {x₀ h : ℝ}
    (hcarrier : F.map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = x₀ + h * j} = 0)
    (hspan : ∀ x' h' : ℝ, h < h' → F.map ((↑) : ℝ≥0 → ℝ) {x | ¬ ∃ j : ℤ, x = x' + h' * j} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |a n * (F.convolutionPower n).real ((↑) ⁻¹' Ioc (x - h) x) -
        h * (positiveStableMeasure α (Real.Gamma (1 - α))).charFunDensity
          ((n * x₀ + h * ⌊(x - n * x₀) / h⌋) / a n)| ≤ ε := by
  intro ε hε
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hν := not_isDegenerate_positiveStableMeasure hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))
  have hpos := pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  have hiid := (F.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    measurable_coe_nnreal_real
  have ha := (hF.tendsto_atTop_of_tendsto_mul (antitone_tailFn F) tendsto_natCast_atTop_atTop
    han).eventually_gt_atTop 0
  have hcoord : ∀ᵐ ω ∂infinitePi fun _ : ℕ ↦ F, ∀ i, ∃ j : ℤ, (ω i : ℝ) = x₀ + h * j :=
    ae_all_iff.2 fun i ↦ ae_of_ae_map (hiid.identDistrib i 0).aemeasurable_fst
      (ae_iff.2 (hiid.map_eq i ▸ hcarrier))
  filter_upwards [hiid.iIndepFun.localLimit_stable_lattice_real (b := fun _ ↦ 0)
    (hiid.identDistrib · 0) (hiid.map_eq 0 ▸ hcarrier) (hiid.map_eq 0 ▸ hspan) ha hν
    (by simpa using tendstoInDistribution_sum_eval_infinitePi_div F hα hF han) (ε / h)
      (div_pos hε hpos)] with n hn x
  have h1 := hn ⌊(x - n * x₀) / h⌋
  simp only [Function.comp_apply, sub_zero] at h1
  have hmass := infinitePi_real_setOf_sum_coe_mem F (Finset.range n)
    (measurable_coe_nnreal_real (measurableSet_Ioc (a := x - h) (b := x))).nullMeasurableSet
  -- Almost surely the sum is a point of `n x₀ + hℤ`, and the window holds only one such point.
  have hwindow : (infinitePi fun _ : ℕ ↦ F).real
        {ω | ∑ i ∈ Finset.range n, (ω i : ℝ) ∈ Ioc (x - h) x} =
      (infinitePi fun _ : ℕ ↦ F).real
        {ω | ∑ i ∈ Finset.range n, (ω i : ℝ) = n * x₀ + h * ⌊(x - n * x₀) / h⌋} := by
    refine measureReal_congr (eventuallyEqSet_iff.2 (hcoord.mono fun ω hω ↦ ?_))
    choose j hj using hω
    have hsum : ∑ i ∈ Finset.range n, (ω i : ℝ) =
        n * x₀ + h * (∑ i ∈ Finset.range n, j i : ℤ) := by
      simp [hj, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mem_ofPred_eq, hsum]
    rw [_root_.add_right_inj, mul_right_inj' hpos.ne', Int.cast_inj,
      ← mul_intCast_mem_Ioc_sub_iff hpos, sub_right_comm, Set.add_mem_Ioc_iff_right]
  rw [← hwindow, hmass, Finset.card_range] at h1
  -- Multiply the limit theorem for the lattice points by `h`.
  have key (P g : ℝ) : a n * P - h * g = h * (a n / h * P - g) := by field_simp
  rw [key, abs_mul, abs_of_pos hpos]
  exact (le_div_iff₀' hpos).1 h1

end MeasureTheory.Measure
