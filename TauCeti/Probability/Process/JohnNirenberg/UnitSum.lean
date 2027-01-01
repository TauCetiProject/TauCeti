/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.Process.JohnNirenberg.Inequality
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import Mathlib.Probability.HasLawExists
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.Process.Adapted
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.UnitSum
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Sign

/-!
# Conditional oscillation of unit-law sums and the Kahane–Khintchine inequality

Let `ν` be a unit probability law on `𝕜 = ℝ` or `ℂ` (`MeasureTheory.Measure.IsUnitLaw`): the law
of a random sign over `ℝ`, the uniform law on the unit circle over `ℂ`. Let `r : ℤ → Ω → 𝕜` be
random scalars and `ℱ` a filtration indexed by `ℤ`. On a finite set of times `s`, let the scalars be
adapted to `ℱ` with law `ν`, and for each time `k` let the scalars of `s` after `k` be independent
of `ℱₖ`. Let `x : ℤ → E` be vectors of a seminormed space over `𝕜`. This file computes the tests of
the conditional oscillation `A_q` (`TauCeti.conditionalOscillation`) of the partial sums

`Sₙ = ∑ j ∈ s, j ≤ n, rⱼ xⱼ`

exactly: for `k ≤ n` and an `ℱₖ`-measurable set `A`,

`∫_A ‖Sₙ - Sₖ₋₁‖ ^ q = μ(A) H_q(x|T) ^ q`,  `T = {j ∈ s | k ≤ j ≤ n}`,

where `H_q` is the random norm `ν.lawNorm q`
(`TauCeti.setLIntegral_enorm_sum_smul_rpow_eq_mul_lawNorm`). Deleting terms increases `H_q` at most
by the factor `c_q = ENNReal.LpAddConst q`, which is `2 ^ (1 / q - 1)` for `0 < q < 1` and one for
`1 ≤ q`. Hence

* `TauCeti.conditionalOscillation_sum_smul_le`: `A_q(S) ≤ c_q H_q(x|s)` for `0 < q`;
* `TauCeti.lawNorm_le_conditionalOscillation_sum_smul`: `H_q(x|s) ≤ A_q(S)` for `0 < q`, by testing
  on the whole space; this needs only independent scalars with a common law on a second-countable
  normed field, not a unit law;
* `TauCeti.conditionalOscillation_sum_smul_eq_lawNorm`: `A_q(S) = H_q(x|s)` for `1 ≤ q`.

The independence hypothesis holds for mutually independent scalars and the filtration they generate
(`TauCeti.indep_iSup_comap_of_iIndepFun`).

Combined with the John–Nirenberg inequality for adapted sequences, which bounds the maximal
conditional oscillation `B_p ≥ A_p` by `K(p, q) A_q`, where `K(p, q)` is
`TauCeti.johnNirenbergFactor p q`
(`TauCeti.maximalConditionalOscillation_le_johnNirenbergFactor_mul`), these estimates give the
**Kahane–Khintchine inequality** for every finite family `x` of vectors in a seminormed space over
`𝕜`, with the same constants for real signs and for complex phases:

* `MeasureTheory.Measure.IsUnitLaw.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul`:
  `H_p(x) ≤ c_q K(p, q) H_q(x)` for `0 < p, q`;
* `MeasureTheory.Measure.IsUnitLaw.lawNorm_le_johnNirenbergFactor_mul`: `H_p(x) ≤ K(p, q) H_q(x)`
  for `0 < p` and `1 ≤ q`;
* `MeasureTheory.Measure.IsUnitLaw.lawNorm_le_mul_div_mul`: `H_p(x) ≤ 4e (p / q) H_q(x)` for
  `1 ≤ q ≤ p`, a constant growing linearly in `p / q`; as a moment multiplier it is
  `MeasureTheory.Measure.IsUnitLaw.momentBound_mul_div`. Some finite multiplier exists for all
  `p < ∞` and `0 < q ≤ ∞` (`MeasureTheory.Measure.IsUnitLaw.exists_forall_momentBound`).

To apply the estimates to a given family, realize it as a random sum indexed by `ℤ` over
independent scalars with their natural filtration, whose partial sums are strongly adapted
(`MeasureTheory.StronglyAdapted.sum_smul`), and chain `H_p ≤ A_p ≤ B_p ≤ K(p, q) A_q`.

For real signs `H_q` is the Rademacher moment `K_q = TauCeti.rademacherMoment q`, and the
inequalities read

* `TauCeti.rademacherMoment_le_two_rpow_mul_johnNirenbergFactor_mul`:
  `K_p(x) ≤ 2 ^ (1 / q - 1) K(p, q) K_q(x)` for `0 < p` and `0 < q ≤ 1`;
* `TauCeti.rademacherMoment_le_johnNirenbergFactor_mul`: `K_p(x) ≤ K(p, q) K_q(x)` for `0 < p` and
  `1 ≤ q`;
* `TauCeti.rademacherMoment_le_mul_div_mul`: `K_p(x) ≤ 4e (p / q) K_q(x)` for `1 ≤ q ≤ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Section 3.2.d, pp. 187–193.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

universe u

namespace TauCeti

/-! ### The partial sums and their conditional oscillation -/

section NormedField

variable {Ω 𝕜 E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  {ν : Measure 𝕜} {r : ℤ → Ω → 𝕜} {s : Finset ℤ} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The random norm as a test of the conditional oscillation.** Let the scalars `rⱼ`, `j ∈ s`, be
independent with common law `ν` on a second-countable normed field; `ν` need not be a unit law. For
`0 < q` and every filtration, the random norm of `x|s`, the `q`-th moment norm of the full sum, is
at most the conditional `q`-oscillation of the partial sums. -/
theorem lawNorm_le_conditionalOscillation_sum_smul (hi : iIndepFun (fun j : s ↦ r j) μ)
    (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ) (x : ℤ → E) {q : ℝ} (hq : 0 < q) :
    ν.lawNorm (.ofReal q) (fun j : s ↦ x j) ≤
      conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, r j ω • x j) q := by
  have := hi.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- Test on the whole space, from the first to the last time of `s`, where the block is full.
  have hlast : s.filter (· ≤ s.max' hs) = s := filter_true_of_mem fun j hj ↦ s.le_max' j hj
  have hfirst : s.filter (· ≤ s.min' hs - 1) = ∅ := filter_false_of_mem fun j hj ↦ by
    have := s.min'_le j hj
    omega
  have hmoment : ∫⁻ ω, ‖∑ j ∈ s, r j ω • x j‖ₑ ^ q ∂μ =
      ν.lawNorm (.ofReal q) (fun j : s ↦ x j) ^ q := by
    simpa only [← sum_coe_sort s] using hi.lintegral_enorm_sum_smul_rpow_eq_lawNorm_rpow
      (fun j ↦ hlaw j j.property) hq.le fun j : s ↦ x j
  have h := le_conditionalOscillation (μ := μ) (f := fun n ω ↦ ∑ j ∈ s with j ≤ n, r j ω • x j)
    (p := q) (MeasurableSet.univ : MeasurableSet[F (s.min' hs)] Set.univ)
    (by simp) (by simp) (s.min'_le_max' hs)
  simp only [hlast, hfirst, sum_empty, sub_zero] at h
  rwa [Measure.restrict_univ, laverage_eq_lintegral, hmoment, ENNReal.rpow_rpow_inv hq.ne'] at h

end NormedField

variable {Ω E : Type*} {𝕜 : Type u} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {r : ℤ → Ω → 𝕜} {s : Finset ℤ} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Each test of the conditional `q`-oscillation of the partial sums is the random norm of the
block of vectors it sees. -/
private theorem setLAverage_rpow_inv_eq (hν : ν.IsUnitLaw)
    (hr : ∀ j ∈ s, StronglyMeasurable[F j] (r j)) (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 0 < q) {k n : ℤ} (hkn : k ≤ n) {A : Set Ω}
    (hA : MeasurableSet[F k] A) (h₀ : 0 < μ A) (h_top : μ A < ∞) :
    (⨍⁻ ω in A, ‖(∑ j ∈ s with j ≤ n, r j ω • x j) -
        ∑ j ∈ s with j ≤ k - 1, r j ω • x j‖ₑ ^ q ∂μ) ^ q⁻¹ =
      ν.lawNorm (.ofReal q) fun j : (s.filter fun j ↦ k ≤ j ∧ j ≤ n) ↦ x j := by
  simp_rw [Int.le_sub_one_iff, sum_filter_le_sub_sum_filter_lt s _ hkn]
  rw [setLAverage_eq, setLIntegral_enorm_sum_smul_rpow_eq_mul_lawNorm hν hr hlaw hfut hA
    (filter_subset _ s) (fun j hj ↦ (mem_filter.1 hj).2.1) x hq.le,
    mul_div_assoc, ENNReal.mul_div_cancel h₀.ne' h_top.ne, ENNReal.rpow_rpow_inv hq.ne']

/-- **Conditional oscillation of a unit-law sum.** On a finite set of times `s`, let the scalars `r`
be adapted to `ℱ` with a unit probability law `ν`, and let the scalars of `s` after each time `k`
be independent of `ℱₖ`. For `0 < q`, the conditional `q`-oscillation of the partial sums
`Sₙ = ∑ j ∈ s, j ≤ n, rⱼ xⱼ` is at most `ENNReal.LpAddConst q` times the random norm of `x|s`.
The factor is `2 ^ (1 / q - 1)` for `q < 1`. For `1 ≤ q` it is one, and equality holds
(`TauCeti.conditionalOscillation_sum_smul_eq_lawNorm`). -/
theorem conditionalOscillation_sum_smul_le (hν : ν.IsUnitLaw)
    (hr : ∀ j ∈ s, StronglyMeasurable[F j] (r j)) (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 0 < q) :
    conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, r j ω • x j) q ≤
      ENNReal.LpAddConst (.ofReal q) * ν.lawNorm (.ofReal q) fun j : s ↦ x j := by
  have := hν.symmetricLaw.isNegInvariant
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  rw [setLAverage_rpow_inv_eq hν hr hlaw hfut x hq hkn hA h₀ h_top]
  exact Measure.lawNorm_comp_embedding_le_LpAddConst_mul (ν := ν) _
    ⟨Set.inclusion (filter_subset (fun j ↦ k ≤ j ∧ j ≤ n) s), Set.inclusion_injective _⟩
    fun j : s ↦ x j

/-- **The conditional oscillation of a unit-law sum for `1 ≤ q`.** Under the hypotheses of
`TauCeti.conditionalOscillation_sum_smul_le`, for `1 ≤ q` the conditional `q`-oscillation of the
partial sums is the random norm of `x|s`, the `q`-th moment norm of the full sum. -/
theorem conditionalOscillation_sum_smul_eq_lawNorm (hν : ν.IsUnitLaw)
    (hr : ∀ j ∈ s, StronglyMeasurable[F j] (r j)) (hlaw : ∀ j ∈ s, HasLaw (r j) ν μ)
    (hfut : ∀ k, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j), MeasurableSpace.comap (r j) inferInstance)
      (F k) μ)
    (x : ℤ → E) {q : ℝ} (hq : 1 ≤ q) :
    conditionalOscillation μ F (fun n ω ↦ ∑ j ∈ s with j ≤ n, r j ω • x j) q =
      ν.lawNorm (.ofReal q) fun j : s ↦ x j := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  refine le_antisymm (by
    simpa [ENNReal.LpAddConst_of_one_le (ENNReal.one_le_ofReal.2 hq)] using
      conditionalOscillation_sum_smul_le hν hr hlaw hfut x hq₀) ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have : IsProbabilityMeasure μ := (hlaw i hi).isProbabilityMeasure_iff.2 inferInstance
  exact lawNorm_le_conditionalOscillation_sum_smul
    (iIndepFun_of_indep_iSup_comap_filtration (X := r) (s := (s : Set ℤ))
      (fun j hj ↦ (hr j hj).measurable) fun k _ ↦ hfut k) hlaw x hq₀

/-! ### Kahane–Khintchine inequality with the John–Nirenberg constant -/

/-- Every finite family of vectors is realized, with the same random norms, by a random sum
indexed by `ℤ` on a probability space, whose scalars after each time `k` are independent of
`ℱₖ`. -/
private theorem exists_unitSum_model (ν : Measure 𝕜) [IsProbabilityMeasure ν] {ι : Type*}
    [Fintype ι] (x : ι → E) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (μ' : Measure Ω') (F' : Filtration ℤ m')
      (r' : ℤ → Ω' → 𝕜) (s' : Finset ℤ) (y : ℤ → E), IsProbabilityMeasure μ' ∧
      StronglyAdapted F' r' ∧ (∀ j ∈ s', HasLaw (r' j) ν μ') ∧
      (∀ k, Indep (⨆ (j) (_ : j ∈ s') (_ : k < j), MeasurableSpace.comap (r' j) inferInstance)
        (F' k) μ') ∧
      ∀ p, ν.lawNorm p (fun j : s' ↦ y j) = ν.lawNorm p x := by
  obtain ⟨Ω', m', μ', r', hmeas, hlaw, hind, hprob⟩ := exists_iid ℤ ν
  -- Place the family at distinct times `ψ i` and use the natural filtration of iid scalars.
  set ψ : ι → ℤ := fun i ↦ ((Fintype.equivFin ι i : ℕ) : ℤ)
  have hψ : Function.Injective ψ :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  refine ⟨Ω', m', μ', Filtration.natural r' fun j ↦ (hmeas j).stronglyMeasurable, r',
    univ.image ψ, Function.extend ψ x 0, hprob, Filtration.stronglyAdapted_natural _,
    fun j _ ↦ hlaw j, fun k ↦ indep_iSup_comap_of_iIndepFun hmeas hind (fun _ ↦ le_rfl) _ k,
    fun p ↦ ?_⟩
  let e : ι ≃ univ.image ψ :=
    (Equiv.ofInjective ψ hψ).trans (Set.equivOfEq Fintype.coe_image_univ.symm)
  rw [← Measure.lawNorm_comp_equiv e]
  congr 1
  ext i
  exact hψ.extend_apply x 0 i

end TauCeti

namespace MeasureTheory.Measure.IsUnitLaw

open TauCeti

variable {𝕜 : Type u} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν] {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

/-- **Kahane–Khintchine inequality with the John–Nirenberg constant.** Let `ν` be a unit
probability law on `ℝ` or `ℂ`. For a finite family `x` of vectors of a seminormed space and
exponents `0 < p` and `0 < q`, the random norms with coefficient law `ν` satisfy
`H_p(x) ≤ c_q K(p, q) H_q(x)`, where `K(p, q)` is `TauCeti.johnNirenbergFactor p q` and `c_q` is
`ENNReal.LpAddConst q`, that is `2 ^ (1 / q - 1)` for `q < 1` and one for `1 ≤ q`. -/
theorem lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul (hν : ν.IsUnitLaw) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : ι → E) :
    ν.lawNorm (.ofReal p) x ≤ ENNReal.LpAddConst (.ofReal q) *
      ENNReal.ofReal (johnNirenbergFactor p q) * ν.lawNorm (.ofReal q) x := by
  obtain ⟨Ω', m', μ', F', r', s', y, hprob, hr, hlaw, hfut, hy⟩ := exists_unitSum_model ν x
  have hi : iIndepFun (fun j : s' ↦ r' j) μ' :=
    iIndepFun_of_indep_iSup_comap_filtration (X := r') (s := (s' : Set ℤ))
      (fun j _ ↦ (hr j).measurable) fun k _ ↦ hfut k
  rw [← hy, ← hy]
  calc ν.lawNorm (.ofReal p) (fun j : s' ↦ y j)
      ≤ maximalConditionalOscillation μ' F' (fun n ω ↦ ∑ j ∈ s' with j ≤ n, r' j ω • y j) p :=
        (lawNorm_le_conditionalOscillation_sum_smul hi hlaw y hp).trans
          (conditionalOscillation_le_maximalConditionalOscillation _ _ _ _)
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          conditionalOscillation μ' F' (fun n ω ↦ ∑ j ∈ s' with j ≤ n, r' j ω • y j) q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul (hr.sum_smul s' y) hp hq
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          (ENNReal.LpAddConst (.ofReal q) * ν.lawNorm (.ofReal q) fun j : s' ↦ y j) := by
        gcongr
        exact conditionalOscillation_sum_smul_le hν (fun j _ ↦ hr j) hlaw hfut y hq
    _ = _ := by rw [mul_left_comm, mul_assoc]

/-- **Kahane–Khintchine inequality with the John–Nirenberg constant for `1 ≤ q`.** For a unit
probability law `ν` on `ℝ` or `ℂ`, a finite family `x` of vectors of a seminormed space and
exponents `0 < p` and `1 ≤ q`, the random norms satisfy `H_p(x) ≤ K(p, q) H_q(x)`, where `K(p, q)`
is `TauCeti.johnNirenbergFactor p q`. -/
theorem lawNorm_le_johnNirenbergFactor_mul (hν : ν.IsUnitLaw) {p q : ℝ} (hp : 0 < p)
    (hq : 1 ≤ q) (x : ι → E) :
    ν.lawNorm (.ofReal p) x ≤
      ENNReal.ofReal (johnNirenbergFactor p q) * ν.lawNorm (.ofReal q) x := by
  simpa [ENNReal.LpAddConst_of_one_le (ENNReal.one_le_ofReal.2 hq)] using
    hν.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul hp (one_pos.trans_le hq) x

/-- **Kahane–Khintchine inequality with linear growth.** For a unit probability law `ν` on `ℝ` or
`ℂ`, a finite family `x` of vectors of a seminormed space and exponents `1 ≤ q ≤ p`, the random
norms satisfy `H_p(x) ≤ 4e (p / q) H_q(x)`. -/
theorem lawNorm_le_mul_div_mul (hν : ν.IsUnitLaw) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (x : ι → E) :
    ν.lawNorm (.ofReal p) x ≤
      ENNReal.ofReal (4 * Real.exp 1 * (p / q)) * ν.lawNorm (.ofReal q) x :=
  (hν.lawNorm_le_johnNirenbergFactor_mul (by linarith) hq x).trans <| by
    gcongr
    exact johnNirenbergFactor_le_mul_div hq hqp

/-- **Moment multipliers with linear growth.** A unit probability law on `ℝ` or `ℂ` admits the
multiplier `4e (p / q)` from the `q`-th to the `p`-th moment for `1 ≤ q ≤ p`, uniformly over the
number of summands and the seminormed space. Unlike the hypercontractive multipliers, which need
`1 < q`, it includes the exponent `q = 1`. -/
theorem momentBound_mul_div (hν : ν.IsUnitLaw) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    MomentBound ν E (.ofReal p) (.ofReal q) (4 * Real.exp 1 * (p / q)).toNNReal :=
  momentBound_iff.2 fun _ x ↦ by
    simpa only [lawNorm_def, ENNReal.ofReal] using hν.lawNorm_le_mul_div_mul hq hqp x

/-- **Comparison of moments, qualitative form.** For a unit probability law on `ℝ` or `ℂ` and
exponents `p < ∞` and `0 < q ≤ ∞` there is a finite multiplier that bounds the random norm of order
`p` by that of order `q`, uniformly over the number of summands and the seminormed space. No order
between `p` and `q` is assumed. -/
theorem exists_forall_momentBound (hν : ν.IsUnitLaw) {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ 0) :
    ∃ K : ℝ≥0, ∀ (F : Type*) [SeminormedAddCommGroup F] [NormedSpace 𝕜 F],
      MomentBound ν F p q K := by
  rcases le_total p q with hpq | hqp
  · refine ⟨1, fun F _ _ ↦ momentBound_iff.2 fun _ x ↦ ?_⟩
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_of_exponent_le hpq
  · have hq' : q ≠ ∞ := ne_top_of_le_ne_top hp hqp
    have hp₀ : p ≠ 0 := ((pos_iff_ne_zero.2 hq).trans_le hqp).ne'
    let K := ENNReal.LpAddConst q * ENNReal.ofReal (johnNirenbergFactor p.toReal q.toReal)
    have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne ENNReal.ofReal_ne_top
    refine ⟨K.toNNReal, fun F _ _ ↦ momentBound_iff.2 fun _ x ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hK]
    simpa only [lawNorm_def, ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hq'] using
      hν.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul (ENNReal.toReal_pos hp₀ hp)
        (ENNReal.toReal_pos hq hq') x

end MeasureTheory.Measure.IsUnitLaw

namespace TauCeti

/-! ### Rademacher moments -/

variable {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- **Kahane–Khintchine inequality for real signs and `q ≤ 1`.** For a finite family `x` of
vectors of a real seminormed space and exponents `0 < p` and `0 < q ≤ 1`, the Rademacher moments
satisfy `K_p(x) ≤ 2 ^ (1 / q - 1) K(p, q) K_q(x)`, where `K(p, q)` is
`TauCeti.johnNirenbergFactor p q`. -/
theorem rademacherMoment_le_two_rpow_mul_johnNirenbergFactor_mul (x : ι → E) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hq₁ : q ≤ 1) :
    rademacherMoment p x ≤ 2 ^ (1 / q - 1) * johnNirenbergFactor p q * rademacherMoment q x := by
  have hc : ENNReal.LpAddConst (.ofReal q) = ENNReal.ofReal (2 ^ (1 / q - 1)) := by
    rcases hq₁.eq_or_lt with rfl | hq₁
    · simp [ENNReal.LpAddConst_of_one_le]
    · rw [ENNReal.LpAddConst, ite_eq_left ⟨by simpa using hq, by simpa using hq₁⟩,
        ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hK := (johnNirenbergFactor_pos p hq).le
  have h := Measure.isUnitLaw_rademacherMeasure.lawNorm_le_LpAddConst_mul_johnNirenbergFactor_mul
    hp hq x
  rw [Measure.lawNorm_rademacherMeasure hp, Measure.lawNorm_rademacherMeasure hq, hc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (rademacherMoment_nonneg _ _))).1 h

/-- **Kahane–Khintchine inequality for real signs and `1 ≤ q`.** For a finite family `x` of
vectors of a real seminormed space and exponents `0 < p` and `1 ≤ q`, the Rademacher moments
satisfy `K_p(x) ≤ K(p, q) K_q(x)`, where `K(p, q)` is `TauCeti.johnNirenbergFactor p q`. -/
theorem rademacherMoment_le_johnNirenbergFactor_mul (x : ι → E) {p q : ℝ} (hp : 0 < p)
    (hq : 1 ≤ q) :
    rademacherMoment p x ≤ johnNirenbergFactor p q * rademacherMoment q x := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hK := (johnNirenbergFactor_pos p hq₀).le
  have h := Measure.isUnitLaw_rademacherMeasure.lawNorm_le_johnNirenbergFactor_mul hp hq x
  rw [Measure.lawNorm_rademacherMeasure hp, Measure.lawNorm_rademacherMeasure hq₀,
    ← ENNReal.ofReal_mul hK] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (rademacherMoment_nonneg _ _))).1 h

/-- **Kahane–Khintchine inequality with linear growth for real signs.** For a finite family `x` of
vectors of a real seminormed space and exponents `1 ≤ q ≤ p`, the Rademacher moments satisfy
`K_p(x) ≤ 4e (p / q) K_q(x)`. -/
theorem rademacherMoment_le_mul_div_mul (x : ι → E) {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    rademacherMoment p x ≤ 4 * Real.exp 1 * (p / q) * rademacherMoment q x :=
  (rademacherMoment_le_johnNirenbergFactor_mul x (by linarith) hq).trans <|
    mul_le_mul_of_nonneg_right (johnNirenbergFactor_le_mul_div hq hqp) (rademacherMoment_nonneg _ _)

end TauCeti
