/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Data.ENNReal.Inv
import Mathlib.Probability.Independence.Integration

/-!
# Laplace functional of a Poisson random measure

The independent-count definition implies the exponential Laplace formula for every measurable
extended nonnegative test. Infinite test integrals and atoms of the intensity are allowed.
The formula identifies the functionals used to assemble Poisson laws from independent pieces.
At the infinite indicator test of a measurable set `A` it gives the void probability
`P {N A = 0} = exp (-Λ A)`, which vanishes when `Λ A = ∞`. On a standard Borel space with
σ-finite intensity, this is also the probability that `A` contains no atom of `N`
(`IsPoissonRandomMeasure.measure_setOf_disjoint_positiveSingletons`). Combined with the
independence of restrictions to disjoint sets, it shows that among infinitely many disjoint sets
of uniformly bounded intensity some set receives no point, almost surely
(`IsPoissonRandomMeasure.ae_exists_eq_zero`).

The argument follows G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge
University Press, 2018, Theorem 3.9: first use disjoint level sets, then monotone approximation
and exhaustion by positive level sets. An infinite-intensity positive level forces both
sides to vanish, so the intensity need not be sigma-finite.
-/

public section

open Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private theorem poisson_laplace_simple [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) (f : SimpleFunc X ℝ≥0∞) :
    P.laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  classical
  let e := Fintype.equivFin f.range
  let A (i : f.range) : Set X := f ⁻¹' {i.val}
  have hm (i : f.range) : MeasurableSet (A i) := f.measurableSet_preimage _
  have hi : iIndepFun (fun i : f.range => fun ω => N ω (A i)) P := by
    apply iIndepFun.of_precomp e.symm.surjective
    exact h.iIndepFun (fun i => hm (e.symm i)) (fun _ => measure_lt_top _ _)
      (fun i j hij => (Set.disjoint_singleton.mpr
        (fun heq => hij (e.symm.injective (Subtype.ext heq)))).preimage f)
  have heval (μ : Measure X) : ∫⁻ x, f x ∂μ = ∑ i : f.range, i.val * μ (A i) := by
    rw [f.lintegral_eq_lintegral, SimpleFunc.lintegral]
    exact (Finset.sum_coe_sort f.range (fun y => y * μ (f ⁻¹' {y}))).symm
  have htransform (i : f.range) :
      ∫⁻ ω, (ENNReal.expNeg (i.val * N ω (A i)) : ℝ≥0∞) ∂P =
        (ENNReal.expNeg (Λ (A i) * (1 - (ENNReal.expNeg i.val : ℝ≥0∞))) : ℝ≥0∞) := by
    rw [(h.hasLaw (hm i) (measure_lt_top _ _)).lintegral_comp
      (f := fun t => (ENNReal.expNeg (i.val * t) : ℝ≥0∞)) (by fun_prop),
      lintegral_map (by fun_prop) Measurable.of_discrete,
      lintegral_expNeg_mul_natCast_poissonMeasure, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rw [Measure.laplaceFunctional_def]
  simp_rw [heval, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  have hmeas (i : f.range) :
      Measurable (fun ω => (ENNReal.expNeg (i.val * N ω (A i)) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul ((Measure.measurable_coe (hm i)).comp h.measurable)))
  have hi' : iIndepFun (fun i : f.range => fun ω =>
      (ENNReal.expNeg (i.val * N ω (A i)) : ℝ≥0∞)) P := by
    simpa only [Function.comp_def] using
      hi.comp (fun i => fun t => (ENNReal.expNeg (i.val * t) : ℝ≥0∞)) (fun _ => by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hmeas]
  simp_rw [htransform]
  rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum]
  congr 2
  have hmap := (f.map (fun t => 1 - (ENNReal.expNeg t : ℝ≥0∞))).lintegral_eq_lintegral Λ
  simp only [SimpleFunc.map_apply] at hmap
  rw [hmap, SimpleFunc.map_lintegral,
    ← Finset.sum_coe_sort f.range (fun t => (1 - (ENNReal.expNeg t : ℝ≥0∞)) * Λ (f ⁻¹' {t}))]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The Poisson Laplace formula passes from an increasing sequence of measurable tests
to their pointwise supremum. -/
theorem laplaceFunctional_iSup_eq_expNeg_of_monotone
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (hmono : Monotone f)
    (hformula : ∀ n, P.laplaceFunctional N (f n) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f n x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞)) :
    P.laplaceFunctional N (fun x => ⨆ n, f n x) =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (⨆ n, f n x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  have hl := Measure.tendsto_laplaceFunctional_iSup (P := P) (N := N) hf hmono
    (by rw [hformula]; exact ENNReal.coe_ne_top)
  simp_rw [hformula] at hl
  apply tendsto_nhds_unique hl
  apply ENNReal.continuous_coe.continuousAt.tendsto.comp
  apply ENNReal.continuous_expNeg.continuousAt.tendsto.comp
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    fun_prop
  · filter_upwards [] with x m n hmn
    exact ENNReal.monotone_one_sub_expNeg (hmono hmn x)
  · filter_upwards [] with x
    exact (ENNReal.continuous_sub_left (by simp)).continuousAt.tendsto.comp
      ((ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (tendsto_atTop_iSup (fun m n hmn => hmono hmn x)))

private theorem poisson_laplace_finite [IsFiniteMeasure Λ]
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  simpa only [SimpleFunc.iSup_eapprox_apply hf] using
    laplaceFunctional_iSup_eq_expNeg_of_monotone (fun n => (SimpleFunc.eapprox f n).measurable)
      (SimpleFunc.monotone_eapprox f) (fun n => poisson_laplace_simple h (SimpleFunc.eapprox f n))

private theorem poisson_laplace_infinite_level
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hΛ : Λ {x | c ≤ f x} = ∞) :
    P.laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  have hA : MeasurableSet {x | c ≤ f x} := measurableSet_le measurable_const hf
  have hcount : P.laplaceFunctional N f = 0 := by
    rw [Measure.laplaceFunctional_def]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [h.ae_eq_top hA hΛ] with ω hω
    have hbound := mul_meas_ge_le_lintegral (μ := N ω) hf c
    simp only [hω, ENNReal.mul_top hc] at hbound
    simp [top_unique hbound]
  have hpos := ENNReal.expNeg_lt_one hc
  have hbound : (1 - (ENNReal.expNeg c : ℝ≥0∞)) * Λ {x | c ≤ f x} ≤
      ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ := by
    rw [← lintegral_indicator_const hA]
    apply lintegral_mono
    intro x
    by_cases hx : c ≤ f x
    · simpa [hx] using ENNReal.monotone_one_sub_expNeg hx
    · simp [hx]
  rw [hΛ, ENNReal.mul_top (ne_of_gt (tsub_pos_iff_lt.mpr hpos))] at hbound
  simp [hcount, top_unique hbound]

/-- The exponential Laplace formula for a Poisson random measure with arbitrary intensity.
The test may take the value `∞`; no moment or atomlessness hypothesis is required. -/
theorem IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) := by
  classical
  let A (n : ℕ) := {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const hf
  by_cases hfin : ∀ n, Λ (A n) < ∞
  swap
  · obtain ⟨n, hn⟩ := not_forall.mp hfin
    exact poisson_laplace_infinite_level h hf (by simp)
      (top_unique (not_lt.mp hn))
  let g (n : ℕ) := (A n).indicator f
  have hg (n : ℕ) : Measurable (g n) := hf.indicator (hA n)
  rw [← ENNReal.iSup_indicator_inv_natCast_add_one_le f]
  apply laplaceFunctional_iSup_eq_expNeg_of_monotone hg
    (ENNReal.monotone_indicator_inv_natCast_add_one_le f)
  intro n
  let : IsFiniteMeasure (Λ.restrict (A n)) := isFiniteMeasure_restrict.mpr (hfin n).ne
  have hn := poisson_laplace_finite (h.restrict (hA n)) hf
  rw [Measure.laplaceFunctional_restrict _ _ (hA n)] at hn
  convert hn using 2
  congr 1
  rw [← lintegral_indicator (hA n)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A n <;> simp [g, hx]

/-- **Void probabilities of a Poisson random measure**: a measurable set `A` receives no point
with probability `exp (-Λ A)`. A set of infinite intensity is almost surely occupied, which
matches `ENNReal.expNeg ∞ = 0`. -/
theorem IsPoissonRandomMeasure.measure_apply_eq_zero_eq_expNeg
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A = 0} = ENNReal.expNeg (Λ A) := by
  rw [← Measure.laplaceFunctional_indicator_top h.measurable hA,
    h.laplaceFunctional_eq_expNeg (measurable_const.indicator hA), ← lintegral_indicator_one hA]
  congr 3
  funext x
  by_cases hx : x ∈ A <;> simp [hx]

/-- **Occupation probabilities of a Poisson random measure**: a measurable set `A` receives a point
with probability `1 - exp (-Λ A)`, which is `1` when `A` has infinite intensity. -/
theorem IsPoissonRandomMeasure.measure_apply_ne_zero_eq_one_sub_expNeg
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A ≠ 0} = 1 - ENNReal.expNeg (Λ A) := by
  have := h.isProbabilityMeasure
  rw [← h.measure_apply_eq_zero_eq_expNeg hA]
  exact prob_compl_eq_one_sub
    (((Measure.measurable_coe hA).comp h.measurable) (measurableSet_singleton 0))

/-- A Poisson random measure charges a set `A` with probability at most `Λ A`. The set need not be
measurable. -/
theorem IsPoissonRandomMeasure.measure_apply_ne_zero_le
    (h : IsPoissonRandomMeasure P N Λ) (A : Set X) : P {ω | N ω A ≠ 0} ≤ Λ A := by
  let B := toMeasurable Λ A
  calc P {ω | N ω A ≠ 0}
      ≤ P {ω | N ω B ≠ 0} :=
        measure_mono fun _ hω h0 ↦ hω (measure_mono_null (subset_toMeasurable Λ A) h0)
    _ = 1 - ENNReal.expNeg (Λ B) :=
        h.measure_apply_ne_zero_eq_one_sub_expNeg (measurableSet_toMeasurable Λ A)
    _ ≤ Λ B := ENNReal.one_sub_expNeg_le _
    _ = Λ A := measure_toMeasurable A

/-- A measurable set `A` of finite intensity receives no point of a Poisson random measure with
probability `Real.exp (-(Λ A).toReal)`. -/
theorem IsPoissonRandomMeasure.measureReal_apply_eq_zero_eq_exp
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A ≠ ∞) :
    P.real {ω | N ω A = 0} = Real.exp (-(Λ A).toReal) := by
  lift Λ A to ℝ≥0 using hfin with a ha
  rw [measureReal_def, h.measure_apply_eq_zero_eq_expNeg hA, ← ha, ENNReal.expNeg_coe]
  simp [Real.exp_nonneg]

/-- **Void probability through atoms.** On a standard Borel space, a Poisson random measure with
σ-finite intensity `Λ` has no atom in a measurable set `A` with probability `exp(-Λ(A))`; this is
`0` when `Λ(A) = ∞`. -/
theorem IsPoissonRandomMeasure.measure_setOf_disjoint_positiveSingletons [StandardBorelSpace X]
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | Disjoint A (N ω).positiveSingletons} = ENNReal.expNeg (Λ A) := by
  rw [← h.measure_apply_eq_zero_eq_expNeg hA]
  -- Almost surely `N ω` is σ-finite and integer-valued, so it vanishes on `A` exactly when `A`
  -- contains none of its atoms.
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [h.ae_isIntegerValued, h.ae_sigmaFinite] with ω hint _
  exact hint.measure_eq_zero_iff_disjoint_positiveSingletons.symm

open Set in
/-- **An infinite family of disjoint sets of bounded intensity has an empty member.** For a
Poisson random measure and a pairwise disjoint sequence of measurable sets whose intensities are
bounded by some `a < ∞`, almost surely some set of the sequence receives no point: the first `n`
sets are all occupied with probability at most `(1 - e^{-a})^n`. -/
theorem IsPoissonRandomMeasure.ae_exists_eq_zero (h : IsPoissonRandomMeasure P N Λ)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) {a : ℝ≥0∞}
    (ha : a ≠ ∞) (hΛ : ∀ n, Λ (A n) ≤ a) : ∀ᵐ ω ∂P, ∃ n, N ω (A n) = 0 := by
  have := h.isProbabilityMeasure
  have hind := h.iIndepFun_restrict hA hd
  set p : ℝ≥0∞ := (ENNReal.expNeg a : ℝ≥0∞)
  have hp : p ≠ 0 := by simpa [p] using ha
  have hT : MeasurableSet {μ : Measure X | μ univ ≠ 0} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0).compl
  -- Each set is occupied with probability at most `1 - p`.
  have hstep (n : ℕ) :
      P ((fun ω ↦ (N ω).restrict (A n)) ⁻¹' {μ | μ univ ≠ 0}) ≤ 1 - p := by
    have hm : MeasurableSet {ω | N ω (A n) = 0} :=
      ((Measure.measurable_coe (hA n)).comp h.measurable) (measurableSet_singleton 0)
    have hpre : (fun ω ↦ (N ω).restrict (A n)) ⁻¹' {μ | μ univ ≠ 0} = {ω | N ω (A n) = 0}ᶜ := by
      ext ω
      simp
    rw [hpre, prob_compl_eq_one_sub hm, h.measure_apply_eq_zero_eq_expNeg (hA n)]
    exact tsub_le_tsub_left (ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (hΛ n))) 1
  rw [ae_iff]
  simp only [not_exists]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp)) fun n ↦ ?_) zero_le
  calc P {ω | ∀ n, N ω (A n) ≠ 0}
      ≤ P (⋂ i ∈ Finset.range n, (fun ω ↦ (N ω).restrict (A i)) ⁻¹' {μ | μ univ ≠ 0}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [mem_iInter, mem_preimage, mem_ofPred_eq, Measure.restrict_apply_univ]
        exact fun i _ ↦ hω i
    _ = ∏ i ∈ Finset.range n,
        P ((fun ω ↦ (N ω).restrict (A i)) ⁻¹' {μ | μ univ ≠ 0}) :=
      hind.measure_inter_preimage_eq_mul _ fun _ _ ↦ hT
    _ ≤ (1 - p) ^ n := by
      simpa using Finset.prod_le_pow_card (Finset.range n) _ _ fun i _ ↦ hstep i

end TauCeti.Probability
