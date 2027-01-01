/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Moments.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Bernoulli.Cdf
import TauCeti.Probability.Independence.Randomization
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# The Rademacher distribution

The Rademacher law is the probability measure on `ℝ` assigning equal mass to `-1` and `1`.
This file gives its masses and support, its classical self-convolution
`¼ δ₋₂ + ½ δ₀ + ¼ δ₂` (`rademacherMeasure_conv_rademacherMeasure`), cumulative distribution and
quantile, natural moments, and moment- and characteristic-function formulas, proves that it is
sub-Gaussian with variance proxy `1` (`TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure`),
and shows that a variable with this law is almost surely `±1`, so it agrees with an independent
almost surely `±1` variable with probability `1/2`. The corresponding results in
`ProbabilityTheory.HasLaw` transfer
the integrability and expectation of arbitrary observables, raw moments, mean, variance, MGF, CGF,
and characteristic function to random variables with this law, and record that such a variable
takes each value `±1` with probability `1 / 2`.
`HasKWiseIndepSigns` packages Rademacher marginals with bounded-subfamily independence,
and `HasKWiseIndepSigns.indepFun_of_two_le` gives independence of distinct signs.
Under `HasKWiseIndepSigns` of order `m`, `HasKWiseIndepSigns.integral_multiset_prod` computes the
mean of any product of at most `m` signs: it is one when every index occurs an even number of
times and zero otherwise. `HasKWiseIndepSigns.integral_mul` and
`HasKWiseIndepSigns.integral_mul_mul_mul_of_ne` are the second and fourth mixed moments used by
sketching estimators such as CountSketch.
For signs of order at least `2`, that is, pairwise independent signs,
`HasKWiseIndepSigns.not_ae_exists_tendsto` shows that a sequence of signs whose consecutive terms
are distinct, for instance a subsequence, does not converge almost surely.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace TauCeti.Probability

/-- The Rademacher law, assigning probability `1 / 2` to each of `-1` and `1`.
This is the zero-field Ising single-site law. -/
noncomputable def rademacherMeasure : Measure ℝ :=
  Ber((-1 : ℝ), 1, ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩)

/-- The Rademacher law is the equally weighted sum of the Dirac masses at `-1` and `1`. -/
theorem rademacherMeasure_eq :
    rademacherMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 := by
  rw [rademacherMeasure, bernoulliMeasure_def]
  congr 2
  · ext
    norm_num

/-- The mass of a set is the sum of the half-masses of the spins it contains. -/
@[simp low] theorem rademacherMeasure_apply {s : Set ℝ} :
    rademacherMeasure s = s.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (-1) +
      s.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) 1 := by
  rw [rademacherMeasure_eq]
  simp only [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply, ENNReal.smul_def]
  by_cases hn : (-1 : ℝ) ∈ s <;> by_cases hp : (1 : ℝ) ∈ s <;> simp [hn, hp, one_div]

/-- The Rademacher law is a probability measure. -/
instance : IsProbabilityMeasure rademacherMeasure := by
  rw [rademacherMeasure]
  infer_instance

/-- The Rademacher law is invariant under reflection in the origin. -/
theorem rademacherMeasure_map_neg :
    rademacherMeasure.map (fun x : ℝ ↦ -x) = rademacherMeasure := by
  rw [rademacherMeasure_eq, Measure.map_add _ _ measurable_neg]
  rw [Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable]
  simp [add_comm]

/-- The Rademacher law is invariant under negation. -/
instance : rademacherMeasure.IsNegInvariant :=
  ⟨by simpa [Measure.neg_def] using rademacherMeasure_map_neg⟩

/-- The classical convolution of two Rademacher laws `β = (δ₋₁ + δ₁) / 2` is the atomic law
`β ∗ β = ¼ δ₋₂ + ½ δ₀ + ¼ δ₂`. -/
theorem rademacherMeasure_conv_rademacherMeasure :
    rademacherMeasure ∗ rademacherMeasure =
      (1 / 4 : ℝ≥0) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac 0 +
        (1 / 4 : ℝ≥0) • Measure.dirac 2 := by
  -- Split the middle atom so that both sides are sums of quarter-weighted Dirac masses.
  have h0 : (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) =
      (1 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 0 := by
    rw [← add_smul]
    norm_num
  rw [h0, rademacherMeasure_eq]
  simp only [ENNReal.smul_def, Measure.conv_add, Measure.add_conv, Measure.conv_smul_left,
    Measure.conv_smul_right, Measure.dirac_conv_dirac, smul_add, smul_smul, ← ENNReal.coe_mul]
  norm_num
  abel

/-- Integration against the Rademacher law is the average of evaluation at `-1` and `1`. -/
theorem integral_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 := by
  rw [rademacherMeasure, integral_bernoulliMeasure]
  norm_num

/-- Every function is integrable with respect to the finitely supported Rademacher law. -/
@[simp]
theorem integrable_rademacherMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f rademacherMeasure := by
  rw [rademacherMeasure]
  exact integrable_bernoulliMeasure _ _ _ _

/-- Each of the two atoms of the Rademacher law has mass `1 / 2`, and every other singleton has
mass zero. -/
theorem rademacherMeasure_singleton (x : ℝ) :
    rademacherMeasure {x} = if x = -1 ∨ x = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [rademacherMeasure_eq]
  simp only [_root_.add_apply, _root_.smul_apply, MeasurableSet.singleton, Measure.dirac_apply']
  by_cases hxneg : x = -1
  · subst x
    norm_num
  · by_cases hxpos : x = 1
    · subst x
      norm_num
    · simp [hxneg, hxpos]

attribute [simp] rademacherMeasure_singleton

/-- The topological support of the Rademacher law consists exactly of its two atoms. -/
@[simp]
theorem support_rademacherMeasure :
    rademacherMeasure.support = {(-1 : ℝ), 1} := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hmem
    have hopen : IsOpen ({(-1 : ℝ), 1} : Set ℝ)ᶜ :=
      (Set.Finite.isClosed (Set.finite_insert.mpr (Set.finite_singleton 1))).isOpen_compl
    have hxcompl : x ∈ ({(-1 : ℝ), 1} : Set ℝ)ᶜ := hmem
    have hpos := hx _ (hopen.mem_nhds hxcompl)
    rw [rademacherMeasure_eq] at hpos
    simp at hpos
  · intro hx U hU
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hatom : 0 < rademacherMeasure {(-1 : ℝ)} := by
        rw [rademacherMeasure_singleton]
        norm_num
      exact hatom.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    · have hatom : 0 < rademacherMeasure {(1 : ℝ)} := by
        rw [rademacherMeasure_singleton]
        norm_num
      exact hatom.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- The cumulative distribution function of the Rademacher law. -/
@[simp]
theorem cdf_rademacherMeasure (x : ℝ) :
    cdf rademacherMeasure x =
      if x < -1 then 0 else if x < 1 then 1 / 2 else 1 := by
  rw [rademacherMeasure, cdf_bernoulliMeasure]
  split_ifs <;> norm_num <;> linarith

/-- The interior lower quantile of the Rademacher law is `-1` on the lower half of the unit
interval and `1` on the upper half. -/
@[simp]
theorem quantile_rademacherMeasure {u : ℝ} (hu : u ∈ Ioo 0 1) :
    rademacherMeasure.quantile u = if u ≤ 1 / 2 then -1 else 1 := by
  split_ifs with hu_half
  · apply le_antisymm
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_rademacherMeasure]
      norm_num
      exact hu_half
    · by_contra hlt
      have hlevel := Measure.le_cdf_quantile rademacherMeasure hu.2
      rw [cdf_rademacherMeasure] at hlevel
      simp only [ite_eq_left (lt_of_not_ge hlt)] at hlevel
      exact (not_le_of_gt hu.1) hlevel
  · apply le_antisymm
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_rademacherMeasure]
      norm_num
      exact hu.2.le
    · by_contra hlt
      have hlevel := Measure.le_cdf_quantile rademacherMeasure hu.2
      rw [cdf_rademacherMeasure] at hlevel
      have hx : rademacherMeasure.quantile u < 1 := lt_of_not_ge hlt
      split_ifs at hlevel <;> linarith

/-- The lower quantile tends to the lower endpoint of the Rademacher support as the level tends to
zero from above. -/
theorem tendsto_quantile_rademacherMeasure_nhdsGT_zero :
    Tendsto rademacherMeasure.quantile (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  rw [quantile_rademacherMeasure ⟨hu.1, hu.2.trans (by norm_num)⟩, ite_eq_left hu.2.le]

/-- The lower quantile tends to the upper endpoint of the Rademacher support as the level tends to
one from below. -/
theorem tendsto_quantile_rademacherMeasure_nhdsLT_one :
    Tendsto rademacherMeasure.quantile (nhdsWithin 1 (Iio 1)) (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  rw [quantile_rademacherMeasure ⟨(half_pos zero_lt_one).trans hu.1, hu.2⟩,
    ite_eq_right (not_le_of_gt hu.1)]

/-- Every natural power is integrable under the Rademacher law. -/
theorem integrable_pow_rademacherMeasure (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) rademacherMeasure :=
  integrable_rademacherMeasure _

/-- The `n`th raw moment of the Rademacher law is one for even `n` and zero for odd `n`. -/
@[simp]
theorem integral_pow_rademacherMeasure (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂rademacherMeasure = if Even n then 1 else 0 := by
  rw [integral_rademacherMeasure]
  simp only [smul_eq_mul, one_div, one_pow, mul_one, neg_one_pow_eq_ite]
  split_ifs <;> norm_num

/-- The Rademacher law is centered. -/
@[simp]
theorem integral_id_rademacherMeasure : ∫ x, x ∂rademacherMeasure = 0 := by
  simpa using integral_pow_rademacherMeasure 1

/-- The variance of the Rademacher law is one. -/
@[simp]
theorem variance_id_rademacherMeasure : variance id rademacherMeasure = 1 := by
  rw [variance_eq_integral (by fun_prop)]
  simp only [id_eq, integral_id_rademacherMeasure, sub_zero]
  rw [integral_rademacherMeasure]
  norm_num

/-- Every exponential moment of the Rademacher law is integrable. -/
theorem integrable_exp_mul_id_rademacherMeasure (t : ℝ) :
    Integrable (fun x : ℝ ↦ exp (t * x)) rademacherMeasure :=
  integrable_rademacherMeasure _

/-- The exponential-integrability domain of the Rademacher law is all of `ℝ`. -/
@[simp]
theorem integrableExpSet_id_rademacherMeasure :
    integrableExpSet id rademacherMeasure = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
  exact integrable_exp_mul_id_rademacherMeasure t

/-- The moment-generating function of the Rademacher law is the hyperbolic cosine. -/
@[simp]
theorem mgf_id_rademacherMeasure (t : ℝ) : mgf id rademacherMeasure t = cosh t := by
  rw [mgf, integral_rademacherMeasure, cosh_eq]
  simp only [id_eq, smul_eq_mul]
  ring_nf

/-- The Rademacher law is sub-Gaussian with variance proxy `1`: its moment generating function
`cosh t` is at most `exp (t ^ 2 / 2)`. -/
theorem hasSubgaussianMGF_id_rademacherMeasure : HasSubgaussianMGF id 1 rademacherMeasure :=
  ⟨fun _ ↦ integrable_rademacherMeasure _, fun t ↦ by
    rw [mgf_id_rademacherMeasure, NNReal.coe_one, one_mul]
    exact cosh_le_exp_half_sq t⟩

/-- The cumulant-generating function of the Rademacher law is the logarithm of the hyperbolic
cosine. -/
@[simp]
theorem cgf_id_rademacherMeasure (t : ℝ) : cgf id rademacherMeasure t = log (cosh t) := by
  rw [cgf, mgf_id_rademacherMeasure]

/-- The characteristic function of the Rademacher law is the cosine. -/
@[simp]
theorem charFun_rademacherMeasure (t : ℝ) :
    charFun rademacherMeasure t = Real.cos t := by
  rw [charFun_apply_real, integral_rademacherMeasure, Complex.ofReal_cos, Complex.cos]
  norm_num only [Complex.ofReal_neg, Complex.ofReal_one]
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  ring_nf

/-- A random variable with the Rademacher law is almost everywhere measurable: an unmeasurable
pushforward is `0` or a Dirac mass, and neither charges both atoms `±1`. -/
theorem aemeasurable_of_map_eq_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ℝ} (h : μ.map ε = rademacherMeasure) : AEMeasurable ε μ := by
  by_contra hnot
  have hpos (x : ℝ) (hx : x = -1 ∨ x = 1) : rademacherMeasure {x} ≠ 0 := by
    simp [hx]
  by_cases hμ : μ = 0
  · rw [hμ, Measure.map_zero] at h
    exact hpos 1 (Or.inr rfl) (by simp [← h])
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ] at h
    -- the Dirac mass at the chosen point `x₀` misses one of the atoms `±1`
    obtain ⟨a, ha, hax⟩ : ∃ a : ℝ, (a = -1 ∨ a = 1) ∧ a ≠ Classical.ofNonempty := by
      by_cases hx : Classical.ofNonempty = (1 : ℝ)
      · exact ⟨-1, Or.inl rfl, by rw [hx]; norm_num⟩
      · exact ⟨1, Or.inr rfl, Ne.symm hx⟩
    refine hpos a ha ?_
    rw [← h, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hax.symm]

/-- A random variable with the Rademacher law equals `±1` almost surely. -/
theorem ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ℝ} (h : μ.map ε = rademacherMeasure) :
    ∀ᵐ ω ∂μ, ε ω = 1 ∨ ε ω = -1 := by
  have hset : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} :=
    (measurableSet_singleton _).union (measurableSet_singleton _)
  have hae : ∀ᵐ x ∂rademacherMeasure, x = 1 ∨ x = -1 := by
    have hc : MeasurableSet {a : ℝ | ¬(a = 1 ∨ a = -1)} := hset.compl
    rw [ae_iff, rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hc, Measure.dirac_apply' _ hc]
    norm_num
  have hε := aemeasurable_of_map_eq_rademacherMeasure h
  rw [← h] at hae
  exact (ae_map_iff hε hset).1 hae

/-- A finite sum of Rademacher variables has integer values almost surely, so its law
is not absolutely continuous with respect to Lebesgue measure. No independence is needed. -/
theorem not_absolutelyContinuous_map_sum_of_hasLaw_rademacherMeasure
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NeZero P] {X : ι → Ω → ℝ}
    {s : Finset ι} (hX : ∀ i ∈ s, HasLaw (X i) rademacherMeasure P) :
    ¬ P.map (fun ω ↦ ∑ i ∈ s, X i ω) ≪ volume :=
  not_absolutelyContinuous_map_comp_sum_of_ae_int (fun i hi ↦ (hX i hi).aemeasurable)
    (fun i hi ↦ (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX i hi).map_eq).mono
      fun ω h ↦ h.elim (fun h ↦ ⟨1, by simp [h]⟩) fun h ↦ ⟨-1, by simp [h]⟩) id

/-- A real variable with law `rademacherMeasure` has norm one almost surely. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_norm_eq_one_of_rademacherMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → ℝ}
    (h : HasLaw ε rademacherMeasure μ) :
    ∀ᵐ ω ∂μ, ‖ε ω‖ = 1 :=
  (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure h.map_eq).mono fun ω hω ↦ by
    rcases hω with hω | hω <;> simp [hω]

/-- Real signs, viewed as real or complex scalars, have modulus one almost surely. -/
theorem ae_norm_eq_one_map_ofReal_rademacherMeasure {𝕜 : Type*} [RCLike 𝕜] :
    ∀ᵐ c ∂rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜), ‖c‖ = 1 := by
  apply (ae_map_iff RCLike.continuous_ofReal.measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2
  simpa only [RCLike.norm_ofReal, Real.norm_eq_abs, id_eq] using
    HasLaw.id.ae_norm_eq_one_of_rademacherMeasure

/-- Real signs, viewed as complex coefficients, have a law invariant under negation. -/
instance : (rademacherMeasure.map Complex.ofReal).IsNegInvariant :=
  Measure.isNegInvariant_map rademacherMeasure (f := Complex.ofRealCLM) (by fun_prop)

/-- A real variable with law `rademacherMeasure` squares to one almost surely. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_sq_eq_one_of_rademacherMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → ℝ}
    (h : HasLaw ε rademacherMeasure μ) :
    ∀ᵐ ω ∂μ, ε ω ^ 2 = 1 :=
  (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure h.map_eq).mono fun ω hω ↦ by
    rcases hω with hω | hω <;> simp [hω]

/-- The product of two independent fair signs is independent of either factor separately. -/
theorem _root_.ProbabilityTheory.IndepFun.indepFun_mul_of_hasLaw_rademacherMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r s : Ω → ℝ} (h : IndepFun r s P)
    (hr : HasLaw r rademacherMeasure P) (hs : HasLaw s rademacherMeasure P) :
    IndepFun (fun ω ↦ r ω * s ω) r P ∧ IndepFun (fun ω ↦ r ω * s ω) s P := by
  have := hr.isProbabilityMeasure
  have hrneg : (P.map r).IsNegInvariant := by rw [hr.map_eq]; infer_instance
  have hsneg : (P.map s).IsNegInvariant := by rw [hs.map_eq]; infer_instance
  exact ⟨h.indepFun_mul_left_of_ae_eq_one_or_eq_neg_one hr.aemeasurable
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hr.map_eq) hs.aemeasurable,
    by simpa only [mul_comm] using
      h.symm.indepFun_mul_left_of_ae_eq_one_or_eq_neg_one hs.aemeasurable
        (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hs.map_eq) hr.aemeasurable⟩

/-- The coordinates of `ε` have Rademacher law, and every subfamily of at most `m`
coordinates is mutually independent under `μ`. -/
structure HasKWiseIndepSigns {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ε : Ω → ι → ℝ) (m : ℕ) : Prop where
  /-- Each sign has law `rademacherMeasure`, regardless of the independence order `m`. -/
  hasLaw (j : ι) : HasLaw (fun ω ↦ ε ω j) rademacherMeasure μ
  /-- The coordinates indexed by a finite set of size at most `m` are jointly independent. -/
  iIndepFun (s : Finset ι) (hs : s.card ≤ m) : iIndepFun (fun j : s ↦ fun ω ↦ ε ω j) μ

/-- Under `HasKWiseIndepSigns` with `2 ≤ m`, distinct signs are independent. -/
theorem HasKWiseIndepSigns.indepFun_of_two_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ι → ℝ} {m : ℕ} (hε : HasKWiseIndepSigns μ ε m) (hm : 2 ≤ m)
    {j l : ι} (hjl : j ≠ l) :
    (fun ω ↦ ε ω j) ⟂ᵢ[μ] (fun ω ↦ ε ω l) := by
  classical
  let s : Finset ι := {j, l}
  let j': s := ⟨j, by simp [s]⟩
  let l': s := ⟨l, by simp [s]⟩
  have hs : s.card = 2 := Finset.card_pair_eq_two_iff.mpr hjl
  have hindep : ProbabilityTheory.iIndepFun (fun i : s ↦ fun ω ↦ ε ω i) μ :=
    hε.iIndepFun s (hs.le.trans hm)
  exact hindep.indepFun (fun he ↦ hjl (congrArg Subtype.val he) : j' ≠ l')

/-- An almost surely `±1`-valued variable `g` equals an independent Rademacher variable `d` with
probability `1/2`. -/
theorem measureReal_eq_of_indepFun_of_hasLaw_rademacherMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g d : Ω → ℝ} (hind : IndepFun g d P)
    (hg : AEMeasurable g P) (hgpm : ∀ᵐ ω ∂P, g ω = 1 ∨ g ω = -1)
    (hd : HasLaw d rademacherMeasure P) :
    P.real {ω | g ω = d ω} = 1 / 2 := by
  have := hd.isProbabilityMeasure
  -- Split `{g = d}` along the common sign.
  have hsplit : {ω | g ω = d ω} =ᵐ[P]
      ((g ⁻¹' {1} ∩ d ⁻¹' {1}) ∪ (g ⁻¹' {-1} ∩ d ⁻¹' {-1}) : Set Ω) := by
    filter_upwards [hgpm, ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hd.map_eq]
      with ω hg' hd'
    rcases hg' with h₁ | h₁ <;> rcases hd' with h₂ | h₂ <;> simp [h₁, h₂] <;> norm_num
  have hmul (x : ℝ) :
      P.real (g ⁻¹' {x} ∩ d ⁻¹' {x}) = P.real (g ⁻¹' {x}) * P.real (d ⁻¹' {x}) := by
    simp only [measureReal_def]
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
      (measurableSet_singleton x), ENNReal.toReal_mul]
  have hhalf (x : ℝ) (hx : x = -1 ∨ x = 1) : P.real (d ⁻¹' {x}) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply₀ hd.aemeasurable
      (measurableSet_singleton x).nullMeasurableSet, hd.map_eq]
    simp [hx]
  have hdisj : Disjoint (g ⁻¹' {1}) (g ⁻¹' {-1}) :=
    (disjoint_singleton.2 (by norm_num)).preimage g
  -- The two sign events of `g` exhaust the probability space.
  have hsigns : P.real (g ⁻¹' {1}) + P.real (g ⁻¹' {-1}) = 1 := by
    have hunion : g ⁻¹' {1} ∪ g ⁻¹' {-1} =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hgpm] with ω hω
      simpa using hω
    rw [← measureReal_union₀ (hg.nullMeasurable (measurableSet_singleton _))
      hdisj.aedisjoint, measureReal_congr hunion, probReal_univ]
  rw [measureReal_congr hsplit, measureReal_union₀
      ((hg.nullMeasurable (measurableSet_singleton _)).inter
        (hd.aemeasurable.nullMeasurable (measurableSet_singleton _)))
      (hdisj.mono inter_subset_left inter_subset_left).aedisjoint,
    hmul, hmul, hhalf 1 (Or.inr rfl), hhalf (-1) (Or.inl rfl), ← add_mul, hsigns, one_mul]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega} {X : Omega → ℝ}

/-- Every function of a Rademacher random variable is integrable. -/
theorem integrable_comp_rademacherMeasure {E : Type*} [NormedAddCommGroup E]
    (hX : HasLaw X rademacherMeasure P) (f : ℝ → E) :
    Integrable (fun omega ↦ f (X omega)) P :=
  hX.integrable_fun_comp (TauCeti.Probability.integrable_rademacherMeasure f)

/-- The expectation of a function of a Rademacher random variable is the average of its values
at `-1` and `1`. -/
theorem integral_comp_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hX : HasLaw X rademacherMeasure P) (f : ℝ → E) :
    ∫ omega, f (X omega) ∂P = (1 / 2 : ℝ) • f (-1) + (1 / 2 : ℝ) • f 1 := by
  rw [← Function.comp_def (f := f),
    hX.integral_comp (TauCeti.Probability.integrable_rademacherMeasure f).1,
    TauCeti.Probability.integral_rademacherMeasure]

/-- A Rademacher random variable takes each of the values `±1` with probability `1 / 2`. -/
theorem measure_preimage_singleton_of_rademacherMeasure (hX : HasLaw X rademacherMeasure P)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    P (X ⁻¹' {c}) = 2⁻¹ := by
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton c),
    hX.map_eq, TauCeti.Probability.rademacherMeasure_singleton]
  rcases hc with rfl | rfl <;> norm_num

/-- A Rademacher random variable takes one of the two values `±c` for `c = ±1`, so the parts of a
measurable set `A` where it equals `c` and `-c` together have the measure of `A`. -/
theorem measure_inter_add_measure_inter_neg_of_rademacherMeasure
    (hX : HasLaw X rademacherMeasure P) {A : Set Omega} (hA : MeasurableSet A) {c : ℝ}
    (hc : c = 1 ∨ c = -1) :
    P (A ∩ {omega | X omega = c}) + P (A ∩ {omega | X omega = -c}) = P A := by
  have hdisj : Disjoint (A ∩ {omega | X omega = c}) (A ∩ {omega | X omega = -c}) :=
    Set.disjoint_left.2 fun omega h₁ h₂ ↦ by
      have := h₁.2.symm.trans h₂.2
      rcases hc with h | h <;> rw [h] at this <;> norm_num at this
  have hnull : NullMeasurableSet (A ∩ {omega | X omega = -c}) P :=
    hA.nullMeasurableSet.inter (hX.aemeasurable.nullMeasurable (measurableSet_singleton _))
  have hpm := ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.map_eq
  rw [← measure_union₀ hnull hdisj.aedisjoint,
    ← Set.inter_union_distrib_left,
    measure_inter_conull (measure_eq_zero_iff_ae_notMem.2 (hpm.mono fun omega hω ↦ ?_))]
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_not]
  rcases hc with rfl | rfl <;> rcases hω with h | h <;> simp [h]

/-- A Rademacher random variable is bounded by one, so it lies in every `Lᵖ`. -/
theorem memLp_rademacherMeasure (hX : HasLaw X rademacherMeasure P) (p : ℝ≥0∞) :
    MemLp X p P := by
  have := hX.isProbabilityMeasure
  exact .of_bound hX.aemeasurable.aestronglyMeasurable 1
    (hX.ae_norm_eq_one_of_rademacherMeasure.mono fun _ h ↦ h.le)

/-- The natural raw moments of a Rademacher random variable alternate between zero and one. -/
theorem integral_pow_rademacherMeasure (hX : HasLaw X rademacherMeasure P) (n : ℕ) :
    ∫ omega, X omega ^ n ∂P = if Even n then 1 else 0 := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_rademacherMeasure]

/-- The expectation of a Rademacher random variable is zero. -/
theorem integral_rademacherMeasure (hX : HasLaw X rademacherMeasure P) :
    ∫ omega, X omega ∂P = 0 := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]

/-- The variance of a Rademacher random variable is one. -/
theorem variance_rademacherMeasure (hX : HasLaw X rademacherMeasure P) :
    variance X P = 1 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]

/-- The exact exponential-integrability domain of a Rademacher random variable is all of `ℝ`. -/
theorem integrableExpSet_rademacherMeasure (hX : HasLaw X rademacherMeasure P) :
    integrableExpSet X P = Set.univ :=
  hX.integrableExpSet_eq.trans integrableExpSet_id_rademacherMeasure

/-- The moment-generating function of a Rademacher random variable is the hyperbolic cosine. -/
theorem mgf_rademacherMeasure (hX : HasLaw X rademacherMeasure P) (t : ℝ) :
    mgf X P t = Real.cosh t :=
  (hX.mgf_eq t).trans (TauCeti.Probability.mgf_id_rademacherMeasure t)

/-- The cumulant-generating function of a Rademacher random variable is the logarithm of the
hyperbolic cosine. -/
theorem cgf_rademacherMeasure (hX : HasLaw X rademacherMeasure P) (t : ℝ) :
    cgf X P t = Real.log (Real.cosh t) :=
  (hX.cgf_eq t).trans (TauCeti.Probability.cgf_id_rademacherMeasure t)

/-- The characteristic function of the law of a Rademacher random variable is the cosine. -/
theorem charFun_map_rademacherMeasure (hX : HasLaw X rademacherMeasure P) (t : ℝ) :
    charFun (P.map X) t = Real.cos t := by
  rw [hX.map_eq, TauCeti.Probability.charFun_rademacherMeasure]

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : Ω → ι → ℝ} {m : ℕ}

/-- `HasKWiseIndepSigns` of order `n` implies `HasKWiseIndepSigns` of every order `m ≤ n`. -/
theorem HasKWiseIndepSigns.mono {n : ℕ} (hε : HasKWiseIndepSigns μ ε n) (hmn : m ≤ n) :
    HasKWiseIndepSigns μ ε m :=
  ⟨hε.hasLaw, fun s hs ↦ hε.iIndepFun s (hs.trans hmn)⟩

/-- Mutually independent Rademacher signs are `m`-wise independent signs for every `m`. -/
theorem HasKWiseIndepSigns.of_iIndepFun {X : ι → Ω → ℝ} (h : ProbabilityTheory.iIndepFun X μ)
    (hX : ∀ j, HasLaw (X j) rademacherMeasure μ) (k : ℕ) :
    HasKWiseIndepSigns μ (fun ω j ↦ X j ω) k :=
  ⟨hX, fun _ _ ↦ h.precomp Subtype.val_injective⟩

/-- Under `HasKWiseIndepSigns`, the random sign vector is almost everywhere measurable. -/
theorem HasKWiseIndepSigns.aemeasurable [Countable ι] (hε : HasKWiseIndepSigns μ ε m) :
    AEMeasurable ε μ :=
  AEMeasurable.of_eval fun j ↦ (hε.hasLaw j).aemeasurable

/-- Under `HasKWiseIndepSigns`, almost surely every sign has absolute value one. -/
theorem HasKWiseIndepSigns.ae_forall_abs_eq_one [Countable ι] (hε : HasKWiseIndepSigns μ ε m) :
    ∀ᵐ ω ∂μ, ∀ j, |ε ω j| = 1 :=
  ae_all_iff.2 fun j ↦ (hε.hasLaw j).ae_norm_eq_one_of_rademacherMeasure

/-- Under `HasKWiseIndepSigns` of order `m`, the mean of a product of at most `m` signs, with
the repeated indices recorded by the multiset `M`, is one when every index occurs an even number
of times in `M` and zero otherwise. -/
theorem HasKWiseIndepSigns.integral_multiset_prod [DecidableEq ι]
    (hε : HasKWiseIndepSigns μ ε m) {M : Multiset ι} (hM : Multiset.card M ≤ m) :
    ∫ ω, (M.map (ε ω)).prod ∂μ = if ∀ j ∈ M, Even (M.count j) then 1 else 0 := by
  have hind : ProbabilityTheory.iIndepFun (fun j : M.toFinset ↦ fun ω ↦ ε ω j) μ :=
    hε.iIndepFun M.toFinset ((Multiset.toFinset_card_le M).trans hM)
  calc ∫ ω, (M.map (ε ω)).prod ∂μ
      = ∫ ω, ∏ j : M.toFinset, ε ω j ^ M.count (j : ι) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (Finset.prod_multiset_map_count M (ε ω)).trans (Finset.prod_coe_sort _ _).symm
    _ = ∏ j : M.toFinset, ∫ ω, ε ω j ^ M.count (j : ι) ∂μ :=
        hind.integral_fun_prod_comp (X := fun (j : M.toFinset) ω ↦ ε ω j)
          (f := fun j x ↦ x ^ M.count (j : ι)) (fun j ↦ (hε.hasLaw j).aemeasurable)
          fun _ ↦ by fun_prop
    _ = ∏ j : M.toFinset, if Even (M.count (j : ι)) then 1 else 0 :=
        Finset.prod_congr rfl fun j _ ↦ (hε.hasLaw j).integral_pow_rademacherMeasure _
    _ = _ := by
        rw [Finset.prod_coe_sort M.toFinset fun j ↦ if Even (M.count j) then (1 : ℝ) else 0,
          Finset.prod_boole]
        simp only [Multiset.mem_toFinset]

/-- Under `HasKWiseIndepSigns` of order at least `2`, the mean of `ε a * ε b` is one when
`a = b` and zero otherwise. -/
theorem HasKWiseIndepSigns.integral_mul [DecidableEq ι] (hε : HasKWiseIndepSigns μ ε m)
    (hm : 2 ≤ m) (a b : ι) : ∫ ω, ε ω a * ε ω b ∂μ = if a = b then 1 else 0 := by
  have h := hε.integral_multiset_prod (M := {a, b}) (by simpa using hm)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at h
  rw [h]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Multiset.count_cons, Ne.symm hab]

/-- Under `HasKWiseIndepSigns` of order at least `4`, for `a ≠ b` and `c ≠ d` the mean of
`ε a * ε b * (ε c * ε d)` is one when `{c, d} = {a, b}` and zero otherwise. -/
theorem HasKWiseIndepSigns.integral_mul_mul_mul_of_ne [DecidableEq ι]
    (hε : HasKWiseIndepSigns μ ε m) (hm : 4 ≤ m) {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, ε ω a * ε ω b * (ε ω c * ε ω d) ∂μ =
      if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then 1 else 0 := by
  have h := hε.integral_multiset_prod (M := {a, b, c, d}) (by simpa using hm)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at h
  simp only [mul_assoc]
  rw [h]
  by_cases hca : c = a <;> by_cases hdb : d = b <;> by_cases hcb : c = b <;> by_cases hda : d = a
  all_goals subst_vars; simp_all [Multiset.count_cons]

/-- Under `HasKWiseIndepSigns` of order at least `2`, a sequence of signs `ε (φ n)` with
`φ n ≠ φ (n + 1)` for all `n` does not converge almost surely. In particular no subsequence of a
sequence of pairwise independent signs converges almost surely. -/
theorem HasKWiseIndepSigns.not_ae_exists_tendsto (hε : HasKWiseIndepSigns μ ε m) (hm : 2 ≤ m)
    {φ : ℕ → ι} (hφ : ∀ n, φ n ≠ φ (n + 1)) :
    ¬ ∀ᵐ ω ∂μ, ∃ z, Tendsto (fun n ↦ ε ω (φ n)) atTop (𝓝 z) := by
  classical
  intro h
  have : IsProbabilityMeasure μ := (hε.hasLaw (φ 0)).isProbabilityMeasure
  -- the products of consecutive terms have integral `0`, but they tend to `1`
  have hlim : Tendsto (fun n ↦ ∫ ω, ε ω (φ n) * ε ω (φ (n + 1)) ∂μ) atTop (𝓝 (∫ _, 1 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hε.hasLaw _).aemeasurable.mul (hε.hasLaw _).aemeasurable).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [(hε.hasLaw (φ n)).ae_norm_eq_one_of_rademacherMeasure,
        (hε.hasLaw (φ (n + 1))).ae_norm_eq_one_of_rademacherMeasure] with ω h1 h2
      simp [norm_mul, h1, h2]
    · filter_upwards [h, ae_all_iff.2 fun n ↦
        (hε.hasLaw (φ n)).ae_sq_eq_one_of_rademacherMeasure] with ω ⟨z, hz⟩ hsq
      have hz1 : z ^ 2 = 1 := tendsto_nhds_unique (hz.pow 2) (by simp [hsq])
      simpa [← hz1, sq] using hz.mul (hz.comp (tendsto_add_atTop_nat 1))
  simp [hε.integral_mul hm, hφ] at hlim

end TauCeti.Probability
