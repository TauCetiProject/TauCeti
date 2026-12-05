/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedSeries

/-!
# Positive operators on `L∞` and countable partitions

Let `T : L∞(μ) → L^q(ν)` be a positive operator between scalar Lebesgue spaces, and let `(Aᵢ)` be
a countable family of pairwise disjoint measurable sets. A bounded countably valued function
`f = ∑ᵢ 𝟙_{Aᵢ} xᵢ` with values in a Banach space `X` has the natural candidate image
`∑ᵢ (T 𝟙_{Aᵢ}) xᵢ`. This file proves that this series makes sense.

* Positivity alone bounds the partial sums: almost everywhere,
  `∑_{i ∈ s} |T 𝟙_{Aᵢ}| ≤ |T 𝟙_U|` for every finite `s` and every measurable `U ⊇ ⋃ᵢ Aᵢ`
  (`ContinuousLinearMap.IsPositiveOnLp.ae_sum_norm_apply_linftyIndicator_le`). Hence, for
  `‖xᵢ‖ ≤ C`, the series `∑ᵢ (T 𝟙_{Aᵢ}) xᵢ` converges absolutely almost everywhere to an element
  of `L^q(ν; X)` of norm at most `C ‖T‖`
  (`ContinuousLinearMap.IsPositiveOnLp.exists_ae_hasSum_apply_linftyIndicator_smul`).
* Positivity does not make `T` countably additive on partitions: an invariant mean on `ℓ∞(ℤ)` is
  positive, takes `1` to `1` and vanishes on every singleton. Countable additivity holds once the
  functionals `f ↦ ∫_E T f dν`, for `E` of finite measure, are given by integrable densities on
  the source, as they are when `T` has a preadjoint `V : Lʳ(ν) → L¹(μ)`. Then, almost
  everywhere, `∑ᵢ T 𝟙_{Aᵢ} = T 𝟙_{⋃ᵢ Aᵢ}`
  (`ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator`, and
  `ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint` in terms of
  the preadjoint).

These are the first steps in extending a positive operator with a preadjoint from scalar `L∞` to
Bochner `L∞(μ; X)`, where finitely valued simple functions are no longer dense and countably valued
functions take their place.
-/

public section

open Filter Function MeasureTheory Set TauCeti RCLike
open scoped ENNReal NNReal ComplexOrder

namespace ContinuousLinearMap

variable {𝕜 S R ι : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} {q : ℝ≥0∞} [Fact (1 ≤ q)] {T : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 q ν}
  {A : ι → Set S}

/-- Positivity gives, almost everywhere, nonnegative values `T 𝟙_{Aᵢ}` whose finite partial sums
are bounded by `T 𝟙_U`. -/
private theorem IsPositiveOnLp.ae_nonneg_and_sum_le [Countable ι] (hT : T.IsPositiveOnLp)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {U : Set S}
    (hU : MeasurableSet U) (hAU : ∀ i, A i ⊆ U) :
    ∀ᵐ t ∂ν, (∀ i, 0 ≤ T (linftyIndicator μ 𝕜 (A i) (hA i)) t) ∧
      ∀ s : Finset ι, ∑ i ∈ s, T (linftyIndicator μ 𝕜 (A i) (hA i)) t ≤
        T (linftyIndicator μ 𝕜 U hU) t := by
  have hnonneg (i : ι) : ∀ᵐ t ∂ν, 0 ≤ T (linftyIndicator μ 𝕜 (A i) (hA i)) t :=
    hT.ae_nonneg ((Lp.coeFn_nonneg _).2 (linftyIndicator_nonneg (hA i)))
  have hsum (s : Finset ι) : ∀ᵐ t ∂ν, ∑ i ∈ s, T (linftyIndicator μ 𝕜 (A i) (hA i)) t ≤
      T (linftyIndicator μ 𝕜 U hU) t := by
    -- The indicators of the disjoint sets `Aᵢ`, `i ∈ s`, add up to at most the indicator of `U`.
    have hle : ∀ᵐ x ∂μ, (∑ i ∈ s, linftyIndicator μ 𝕜 (A i) (hA i) : Lp 𝕜 ∞ μ) x ≤
        linftyIndicator μ 𝕜 U hU x := by
      filter_upwards [Lp.coeFn_finsetSum s fun i => linftyIndicator μ 𝕜 (A i) (hA i),
        ae_all_iff.2 fun i => coeFn_linftyIndicator (μ := μ) (R := 𝕜) (hA i),
        coeFn_linftyIndicator (μ := μ) (R := 𝕜) hU] with x hx hAx hUx
      rw [hx, Finset.sum_apply, hUx]
      simp_rw [hAx]
      rw [← Finset.indicator_biUnion_apply s A fun i _ j _ hij => hd hij]
      exact indicator_le_indicator_of_subset (iUnion₂_subset fun i _ => hAU i)
        (fun _ => zero_le_one) x
    filter_upwards [hT.ae_le_of_ae_le hle,
      Lp.coeFn_finsetSum s fun i => T (linftyIndicator μ 𝕜 (A i) (hA i))] with t ht hts
    rwa [map_sum, hts, Finset.sum_apply] at ht
  filter_upwards [ae_all_iff.2 hnonneg, ae_all_iff.2 hsum] with t h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Positive operators bound partial sums over disjoint sets.** For a positive operator
`T : L∞(μ) → L^q(ν)`, pairwise disjoint measurable sets `Aᵢ` and a measurable `U ⊇ ⋃ᵢ Aᵢ`,
almost everywhere `∑_{i ∈ s} |T 𝟙_{Aᵢ}| ≤ |T 𝟙_U|` for every finite set `s`. -/
theorem IsPositiveOnLp.ae_sum_norm_apply_linftyIndicator_le [Countable ι]
    (hT : T.IsPositiveOnLp) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    {U : Set S} (hU : MeasurableSet U) (hAU : ∀ i, A i ⊆ U) :
    ∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖ ≤
      ‖T (linftyIndicator μ 𝕜 U hU) t‖ := by
  have norm_eq_re {z : 𝕜} (hz : 0 ≤ z) : ‖z‖ = re z := by
    rw [← re_eq_self_of_im_eq_zero (nonneg_iff.1 hz).2, norm_ofReal, ofReal_re,
      abs_of_nonneg (nonneg_iff.1 hz).1]
  filter_upwards [hT.ae_nonneg_and_sum_le hA hd hU hAU] with t ⟨h₁, h₂⟩ s
  have hU₀ : 0 ≤ T (linftyIndicator μ 𝕜 U hU) t := (Finset.sum_nonneg fun i _ => h₁ i).trans (h₂ s)
  calc ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖
      = re (∑ i ∈ s, T (linftyIndicator μ 𝕜 (A i) (hA i)) t) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => norm_eq_re (h₁ i)
    _ ≤ re (T (linftyIndicator μ 𝕜 U hU) t) := (le_iff_re_im.1 (h₂ s)).1
    _ = ‖T (linftyIndicator μ 𝕜 U hU) t‖ := (norm_eq_re hU₀).symm

/-- **The candidate image of a countably valued function under a positive operator.** Let
`T : L∞(μ) → L^q(ν)` be positive, let `Aᵢ` be pairwise disjoint measurable sets and let `xᵢ` be
vectors of a Banach space with `‖xᵢ‖ ≤ C`. Then `∑ᵢ (T 𝟙_{Aᵢ}) xᵢ` converges absolutely almost
everywhere to an element of `L^q(ν; X)` of norm at most `C ‖T‖`. -/
theorem IsPositiveOnLp.exists_ae_hasSum_apply_linftyIndicator_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Countable ι]
    (hT : T.IsPositiveOnLp) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    {x : ι → X} {C : ℝ≥0} (hx : ∀ i, ‖x i‖ ≤ C) :
    ∃ F : Lp X q ν, (∀ᵐ t ∂ν,
        HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t • x i) (F t)) ∧
      ‖F‖ ≤ C * ‖T‖ := by
  set H := T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA))
  obtain ⟨F, hF, hFn⟩ := Lp.exists_ae_hasSum_smul_of_forall_sum_norm_le
    (fun i => (Lp.aestronglyMeasurable (T (linftyIndicator μ 𝕜 (A i) (hA i)))))
    (Lp.memLp H).norm (hT.ae_sum_norm_apply_linftyIndicator_le hA hd (.iUnion hA)
      (subset_iUnion A)) hx
  refine ⟨F, hF, hFn.trans ?_⟩
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable H), ← Lp.norm_def]
  gcongr
  calc ‖H‖ ≤ ‖T‖ * ‖linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * ‖(1 : 𝕜)‖ := by gcongr; exact norm_linftyIndicator_le _
    _ = ‖T‖ := by rw [norm_one, mul_one]

/-- The integral of a function against the indicator class of a measurable set is its integral
over that set. -/
private theorem integral_linftyIndicator_mul {B : Set S} (hB : MeasurableSet B) (w : S → 𝕜) :
    ∫ s, linftyIndicator μ 𝕜 B hB s * w s ∂μ = ∫ s in B, w s ∂μ := by
  rw [← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := 𝕜) hB] with s hs
  rw [hs]
  by_cases h : s ∈ B <;> simp [h]

/-- **Positive operators with integrable densities are countably additive on partitions.** Let
`T : L∞(μ) → L^q(ν)` be positive, with `ν` σ-finite, and suppose that for every measurable `E` of
finite `ν`-measure the functional `f ↦ ∫_E T f dν` is integration against some `w ∈ L¹(μ)`; this
holds when `T` has a preadjoint `V : Lʳ(ν) → L¹(μ)`, with `w = V 𝟙_E`. Then for pairwise disjoint
measurable sets `Aᵢ`, almost everywhere `∑ᵢ T 𝟙_{Aᵢ} = T 𝟙_{⋃ᵢ Aᵢ}`. -/
theorem IsPositiveOnLp.ae_hasSum_apply_linftyIndicator [Countable ι] [SigmaFinite ν]
    (hT : T.IsPositiveOnLp)
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t)
      (T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA)) t) := by
  set h : ι → Lp 𝕜 q ν := fun i => T (linftyIndicator μ 𝕜 (A i) (hA i))
  set H : Lp 𝕜 q ν := T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA))
  have hpos := hT.ae_nonneg_and_sum_le hA hd (.iUnion hA) (subset_iUnion A)
  -- The real parts of the `T 𝟙_{Aᵢ}` form a series dominated by `‖H‖`.
  have hreG : ∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖re (h i t)‖ ≤ ‖H t‖ := by
    filter_upwards [hT.ae_sum_norm_apply_linftyIndicator_le hA hd (.iUnion hA)
      (subset_iUnion A)] with t ht s
    exact (Finset.sum_le_sum fun i _ => (Real.norm_eq_abs _).trans_le (abs_re_le_norm _)).trans
      (ht s)
  have hσ : ∀ᵐ t ∂ν, HasSum (fun i => re (h i t)) (∑' i, re (h i t)) := by
    filter_upwards [hreG] with t ht
    exact ((summable_of_sum_le (fun i => norm_nonneg _) ht).of_norm).hasSum
  have hre_meas (i : ι) : AEStronglyMeasurable (fun t => re (h i t)) ν :=
    continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  -- Testing against sets of finite measure identifies the sum of the real parts with `re H`.
  have hσH : (fun t => re (H t)) =ᵐ[ν] fun t => ∑' i, re (h i t) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun E _ hE => (integrableOn_Lp_of_measure_ne_top H Fact.out hE.ne).re)
      (fun E _ hE => ?_) (fun E hEm hE => ?_)
    · exact memLp_one_iff_integrable.1 (memLp_of_ae_hasSum (fun i => (hre_meas i).restrict)
        (memLp_one_iff_integrable.2 (integrableOn_Lp_of_measure_ne_top H Fact.out hE.ne).norm)
        (ae_restrict_of_ae hreG) (ae_restrict_of_ae hσ))
    obtain ⟨w, hwint, hwT⟩ := hw E hEm hE
    have h₁ : HasSum (fun i => ∫ t in E, re (h i t) ∂ν) (∫ t in E, ∑' i, re (h i t) ∂ν) :=
      hasSum_integral_of_ae_hasSum (fun i => (hre_meas i).restrict)
        (integrableOn_Lp_of_measure_ne_top H Fact.out hE.ne).norm (ae_restrict_of_ae hreG)
        (ae_restrict_of_ae hσ)
    have h₂ : HasSum (fun i => ∫ t in E, re (h i t) ∂ν) (∫ t in E, re (H t) ∂ν) := by
      rw [integral_re (integrableOn_Lp_of_measure_ne_top H Fact.out hE.ne), hwT,
        integral_linftyIndicator_mul]
      simp_rw [integral_re (integrableOn_Lp_of_measure_ne_top (h _) Fact.out hE.ne), h, hwT,
        integral_linftyIndicator_mul]
      exact reCLM.hasSum (hasSum_integral_iUnion hA hd hwint.integrableOn)
    exact h₂.unique h₁
  filter_upwards [hpos, hσ, hσH] with t ⟨h₁, h₂⟩ ht htH
  have hH₀ : 0 ≤ H t := by simpa using h₂ ∅
  have hh : (fun i => h i t) = fun i => ((re (h i t) : ℝ) : 𝕜) :=
    funext fun i => (re_eq_self_of_im_eq_zero (nonneg_iff.1 (h₁ i)).2).symm
  rw [← re_eq_self_of_im_eq_zero (nonneg_iff.1 hH₀).2, htH, hh]
  exact (hasSum_ofReal 𝕜).2 ht

/-- **Positive operators with a preadjoint are countably additive on partitions.** Let
`T : L∞(μ) → L^q(ν)` be positive, with `ν` σ-finite, and let `V : Lʳ(ν) → L¹(μ)` satisfy
`∫ (T f) g dν = ∫ f (V g) dμ`, where `V` need not be linear. Then for pairwise disjoint
measurable sets `Aᵢ`, almost everywhere `∑ᵢ T 𝟙_{Aᵢ} = T 𝟙_{⋃ᵢ Aᵢ}`. -/
theorem IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint [Countable ι]
    [SigmaFinite ν] {r : ℝ≥0∞} (hT : T.IsPositiveOnLp) (V : Lp 𝕜 r ν → Lp 𝕜 1 μ)
    (hV : ∀ (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 r ν), ∫ t, T f t * g t ∂ν = ∫ s, f s * V g s ∂μ)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t)
      (T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA)) t) := by
  refine hT.ae_hasSum_apply_linftyIndicator (fun E hE hνE => ?_) hA hd
  refine ⟨V (indicatorConstLp r hE hνE.ne 1), L1.integrable_coeFn _, fun f => ?_⟩
  rw [← hV, ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := r) (hs := hE) (hμs := hνE.ne) (c := (1 : 𝕜))]
    with t ht
  rw [ht]
  by_cases h : t ∈ E <;> simp [h]

end ContinuousLinearMap
