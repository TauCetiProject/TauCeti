/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedSeries
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Operators on `L∞` and countable partitions

Let `T : L∞(μ) → L^q(ν)` be a bounded operator between scalar Lebesgue spaces, and let `(Aᵢ)` be
a countable family of pairwise disjoint measurable sets. A bounded countably valued function
`f = ∑ᵢ 𝟙_{Aᵢ} xᵢ` with values in a Banach space `X` has the natural candidate image
`∑ᵢ (T 𝟙_{Aᵢ}) xᵢ`. This file proves that this series makes sense.

* Positivity alone bounds the partial sums: for every measurable `U ⊇ ⋃ᵢ Aᵢ`, almost
  everywhere, `∑_{i ∈ s} |T 𝟙_{Aᵢ}| ≤ |T 𝟙_U|` for every finite `s`
  (`ContinuousLinearMap.IsPositiveOnLp.ae_sum_norm_apply_linftyIndicator_le`).
* At `q = ∞` no positivity is needed: for every bounded `T : L∞(μ) → L∞(ν)`, almost everywhere
  `∑_{i ∈ s} |T 𝟙_{Aᵢ}| ≤ ‖T‖` for every finite `s`
  (`ContinuousLinearMap.ae_sum_norm_apply_linftyIndicator_le_opNorm`).
* In either case, the partial sums have a common `L^q` majorant of seminorm at most `‖T‖`
  (`ContinuousLinearMap.exists_memLp_ae_sum_norm_le`). For `‖xᵢ‖ ≤ C`, the series
  `∑ᵢ (T 𝟙_{Aᵢ}) xᵢ` converges almost everywhere to an element of `L^q(ν; X)` of
  norm at most `C ‖T‖` (`ContinuousLinearMap.exists_ae_hasSum_apply_linftyIndicator_smul`).
* Positivity does not make `T` countably additive on partitions: an invariant mean on `ℓ∞(ℤ)` is
  positive, takes `1` to `1` and vanishes on every singleton. Countable additivity holds under two
  conditions together: `ν` is σ-finite and the functionals `f ↦ ∫_E T f dν`, for `E` of finite
  measure, are given by integrable densities on the source, as they are when `T` has a preadjoint
  `V : Lʳ(ν) → L¹(μ)` (`ContinuousLinearMap.exists_integrable_setIntegral_eq_of_preadjoint`); and
  the partial sums of `|T 𝟙_{Aᵢ}|` are dominated in `L^q(ν)`. Then
  `T (∑ᵢ cᵢ 𝟙_{Aᵢ}) = ∑ᵢ cᵢ T 𝟙_{Aᵢ}` almost everywhere for bounded coefficients `cᵢ`
  (`ContinuousLinearMap.ae_hasSum_apply_linftyIndicator_mul`). For positive `T` this gives
  `∑ᵢ T 𝟙_{Aᵢ} = T 𝟙_{⋃ᵢ Aᵢ}` almost everywhere
  (`ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator`, and
  `ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint` in terms of
  the preadjoint).

These are the first steps in extending an adjoint operator from scalar `L∞` to Bochner
`L∞(μ; X)`, where finitely valued simple functions are no longer dense and countably valued
functions take their place; the extension itself is
`TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Linfty`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (Propositions 2.1.4–2.1.7, adjoint operators on `L∞`).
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
  filter_upwards [hT.ae_nonneg_and_sum_le hA hd hU hAU] with t ⟨h₁, h₂⟩ s
  have hU₀ : 0 ≤ T (linftyIndicator μ 𝕜 U hU) t := (Finset.sum_nonneg fun i _ => h₁ i).trans (h₂ s)
  calc ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖
      = re (∑ i ∈ s, T (linftyIndicator μ 𝕜 (A i) (hA i)) t) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => (re_eq_norm.2 (h₁ i)).symm
    _ ≤ re (T (linftyIndicator μ 𝕜 U hU) t) := re_le_re (h₂ s)
    _ = ‖T (linftyIndicator μ 𝕜 U hU) t‖ := re_eq_norm.2 hU₀

/-- **Bounded operators on `L∞` bound partial sums over disjoint sets.** For a bounded operator
`T : L∞(μ) → L∞(ν)` and pairwise disjoint measurable sets `Aᵢ`, almost everywhere
`∑_{i ∈ s} |T 𝟙_{Aᵢ}| ≤ ‖T‖` for every finite set `s`. -/
theorem ae_sum_norm_apply_linftyIndicator_le_opNorm [Countable ι]
    (T : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 ∞ ν) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) :
    ∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖ ≤ ‖T‖ := by
  set a : ι → Lp 𝕜 ∞ ν := fun i => T (linftyIndicator μ 𝕜 (A i) (hA i))
  obtain ⟨D, hDc, hDsub, hD⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.closedBall (0 : 𝕜) 1)
  have : Countable D := hDc.to_subtype
  -- Testing `T` on `∑_{i ∈ s} cᵢ 𝟙_{Aᵢ}` with coefficients `cᵢ ∈ D` bounds
  -- `|∑_{i ∈ s} cᵢ T 𝟙_{Aᵢ}|` by `‖T‖`.
  have htest (s : Finset ι) (c : s → D) : ∀ᵐ t ∂ν, ‖∑ i : s, (c i : 𝕜) * a i t‖ ≤ ‖T‖ := by
    have hc (i : s) : ‖(c i : 𝕜)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hDsub (c i).property)
    set φ : Lp 𝕜 ∞ μ := ∑ i : s, (c i : 𝕜) • linftyIndicator μ 𝕜 (A i) (hA i)
    have hφ : ‖φ‖ ≤ 1 := by
      refine Lp.norm_le_of_ae_bound_top zero_le_one ?_
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
          fun i : s => (c i : 𝕜) • linftyIndicator μ 𝕜 (A i) (hA i),
        ae_all_iff.2 fun i : s => Lp.coeFn_smul (c i : 𝕜) (linftyIndicator μ 𝕜 (A i) (hA i)),
        ae_all_iff.2 fun i : s => coeFn_linftyIndicator (μ := μ) (R := 𝕜) (hA i)]
        with x hx hcx hix
      have h (i : s) : ((c i : 𝕜) • linftyIndicator μ 𝕜 (A i) (hA i) : Lp 𝕜 ∞ μ) x =
          (A i).indicator (fun _ => (c i : 𝕜)) x := by
        rw [hcx i, Pi.smul_apply, hix i]
        by_cases hxi : x ∈ A i <;> simp [hxi]
      rw [hx, Finset.sum_apply]
      simp_rw [h]
      exact Set.PairwiseDisjoint.norm_sum_indicator_le
        ((hd.comp_of_injective Subtype.val_injective).set_pairwise _) zero_le_one fun i _ _ => hc i
    filter_upwards [Lp.ae_norm_le_norm_top (T φ),
      Lp.coeFn_finsetSum Finset.univ fun i : s => (c i : 𝕜) • a i,
      ae_all_iff.2 fun i : s => Lp.coeFn_smul (c i : 𝕜) (a i)] with t ht hsum hsmul
    have hTφ : T φ = ∑ i : s, (c i : 𝕜) • a i := by simp [φ, a, map_sum, map_smul]
    have h := ht.trans ((T.le_opNorm φ).trans (mul_le_of_le_one_right (norm_nonneg T) hφ))
    rw [hTφ, hsum, Finset.sum_apply] at h
    simpa only [hsmul, Pi.smul_apply, smul_eq_mul] using h
  filter_upwards [ae_all_iff.2 fun s : Finset ι => ae_all_iff.2 (htest s)] with t ht s
  rw [← Finset.sum_coe_sort s fun i => ‖a i t‖]
  exact RCLike.sum_norm_le_of_forall_norm_sum_mul_le hD fun c hc => ht s fun i => ⟨c i, hc i⟩

/-- For positive `T` or `q = ∞`, the partial sums of `|T 𝟙_{Aᵢ}|` over pairwise disjoint
measurable sets are dominated by a real function in `L^q(ν)` with seminorm at most `‖T‖`. -/
theorem exists_memLp_ae_sum_norm_le [Countable ι] (hT : T.IsPositiveOnLp ∨ q = ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ∃ G : R → ℝ, MemLp G q ν ∧
      (∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖ ≤ G t) ∧
      (eLpNorm G q ν).toReal ≤ ‖T‖ := by
  rcases hT with hT | rfl
  · set H := T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA))
    refine ⟨fun t => ‖H t‖, (Lp.memLp H).norm,
      hT.ae_sum_norm_apply_linftyIndicator_le hA hd (.iUnion hA) (subset_iUnion A), ?_⟩
    rw [eLpNorm_norm _ (Lp.aestronglyMeasurable H), ← Lp.norm_def]
    calc ‖H‖ ≤ ‖T‖ * ‖linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ‖(1 : 𝕜)‖ := by gcongr; exact norm_linftyIndicator_le _
      _ = ‖T‖ := by rw [norm_one, mul_one]
  · refine ⟨fun _ => ‖T‖, memLp_top_const _,
      ae_sum_norm_apply_linftyIndicator_le_opNorm T hA hd, ?_⟩
    by_cases hν : ν = 0
    · simp [hν]
    · simp [eLpNorm_const _ ENNReal.top_ne_zero hν]

/-- **The candidate image of a countably valued function under a bounded operator.** Let
`T : L∞(μ) → L^q(ν)` be positive or let `q = ∞`, let `Aᵢ` be pairwise disjoint measurable sets,
and let `xᵢ` be vectors of a Banach space with `‖xᵢ‖ ≤ C`. Then `∑ᵢ (T 𝟙_{Aᵢ}) xᵢ` converges
almost everywhere to an element of `L^q(ν; X)` of norm at most `C ‖T‖`. -/
theorem exists_ae_hasSum_apply_linftyIndicator_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [Countable ι]
    (hT : T.IsPositiveOnLp ∨ q = ∞) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    {x : ι → X} {C : ℝ≥0} (hx : ∀ i, ‖x i‖ ≤ C) :
    ∃ F : Lp X q ν, (∀ᵐ t ∂ν,
        HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t • x i) (F t)) ∧
      ‖F‖ ≤ C * ‖T‖ := by
  obtain ⟨G, hG, hAG, hGn⟩ := exists_memLp_ae_sum_norm_le hT hA hd
  obtain ⟨F, hF, hFn⟩ := Lp.exists_ae_hasSum_smul_of_forall_sum_norm_le
    (fun i => Lp.aestronglyMeasurable (T (linftyIndicator μ 𝕜 (A i) (hA i)))) hG hAG hx
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_left hGn C.coe_nonneg)⟩

/-- **Countable additivity on disjoint sets, with bounded coefficients.** Let
`T : L∞(μ) → L^q(ν)`, with `ν` σ-finite, be such that for every measurable `E` of finite
`ν`-measure the functional `f ↦ ∫_E T f dν` is integration against some `w ∈ L¹(μ)`. Let `Aᵢ` be
pairwise disjoint measurable sets for which the partial sums of `|T 𝟙_{Aᵢ}|` are bounded by some
`G ∈ L^q(ν)`, and let `φ = ∑ᵢ cᵢ 𝟙_{Aᵢ}` almost everywhere with bounded coefficients `cᵢ`. Then,
almost everywhere, `T φ = ∑ᵢ cᵢ T 𝟙_{Aᵢ}`.

The domination holds for positive `T`
(`ContinuousLinearMap.IsPositiveOnLp.ae_sum_norm_apply_linftyIndicator_le`) and at `q = ∞`
(`ContinuousLinearMap.ae_sum_norm_apply_linftyIndicator_le_opNorm`). -/
theorem ae_hasSum_apply_linftyIndicator_mul [Countable ι] [SigmaFinite ν]
    (hw : ∀ E : Set R, MeasurableSet E → ν E < ∞ → ∃ w : S → 𝕜, Integrable w μ ∧
      ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) {G : R → ℝ}
    (hG : MemLp G q ν)
    (hAG : ∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖T (linftyIndicator μ 𝕜 (A i) (hA i)) t‖ ≤ G t)
    {c : ι → 𝕜} {C : ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ C) {φ : Lp 𝕜 ∞ μ}
    (hφ : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => c i) s) (φ s)) :
    ∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t * c i) (T φ t) := by
  set a : ι → Lp 𝕜 q ν := fun i => T (linftyIndicator μ 𝕜 (A i) (hA i))
  have hCG : ∀ᵐ t ∂ν, ∀ s : Finset ι, ∑ i ∈ s, ‖a i t * c i‖ ≤ C * G t := by
    filter_upwards [hAG] with t ht s
    calc ∑ i ∈ s, ‖a i t * c i‖ ≤ ∑ i ∈ s, C * ‖a i t‖ := by
          gcongr with i
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
      _ ≤ C * G t := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ht s) C.coe_nonneg
  have hσ := ae_hasSum_tsum_of_forall_sum_norm_le hCG
  have hmeas (i : ι) : AEStronglyMeasurable (fun t => a i t * c i) ν :=
    (Lp.aestronglyMeasurable _).mul_const _
  have hGE {E : Set R} (hE : ν E < ∞) : Integrable (fun t => C * G t) (ν.restrict E) := by
    have : IsFiniteMeasure (ν.restrict E) := isFiniteMeasure_restrict.2 hE.ne
    exact ((hG.restrict E).integrable Fact.out).const_mul _
  suffices h : (fun t => T φ t) =ᵐ[ν] fun t => ∑' i, a i t * c i by
    filter_upwards [hσ, h] with t ht hte
    rwa [hte]
  -- Testing against sets of finite measure identifies the sum with `T φ`.
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun E _ hE => integrableOn_Lp_of_measure_ne_top _ Fact.out hE.ne)
    (fun E _ hE => (hGE hE).mono' (aestronglyMeasurable_of_ae_hasSum
      (fun i => (hmeas i).restrict) (ae_restrict_of_ae hσ))
      (ae_restrict_of_ae (ae_norm_le_of_ae_hasSum hCG hσ))) (fun E hEm hE => ?_)
  obtain ⟨w, hwint, hwT⟩ := hw E hEm hE
  have h₁ : HasSum (fun i => ∫ t in E, a i t * c i ∂ν) (∫ t in E, ∑' i, a i t * c i ∂ν) :=
    hasSum_integral_of_dominated_partialSums (fun i => (hmeas i).restrict) (hGE hE)
      (fun s => ae_restrict_of_ae (hCG.mono fun t ht => (norm_sum_le _ _).trans (ht s)))
      (ae_restrict_of_ae hσ)
  -- On the source side, `∫ φ w = ∑ᵢ cᵢ ∫_{Aᵢ} w` by dominated convergence.
  have h₂ : HasSum (fun i => ∫ s, (A i).indicator (fun _ => c i) s * w s ∂μ) (∫ s, φ s * w s ∂μ) :=
    hasSum_integral_of_dominated_partialSums
      (fun i => (aestronglyMeasurable_const.indicator (hA i)).mul hwint.aestronglyMeasurable)
      (hwint.norm.const_mul C)
      (fun s => .of_forall fun x => by
        rw [← Finset.sum_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (Set.PairwiseDisjoint.norm_sum_indicator_le (hd.set_pairwise _) C.coe_nonneg
            fun i _ _ => hc i)
          (norm_nonneg _))
      (hφ.mono fun x hx => hx.mul_right (w x))
  have h₃ (i : ι) : ∫ s, (A i).indicator (fun _ => c i) s * w s ∂μ = ∫ t in E, a i t * c i ∂ν := by
    rw [integral_mul_const, hwT, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_linftyIndicator (μ := μ) (R := 𝕜) (hA i)] with x hx
    by_cases hxA : x ∈ A i <;> simp [hx, hxA, mul_comm]
  simp_rw [h₃, ← hwT] at h₂
  exact h₂.unique h₁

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
  have hφ : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => (1 : 𝕜)) s)
      (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA) s) := by
    filter_upwards [coeFn_linftyIndicator (μ := μ) (R := 𝕜) (.iUnion hA)] with s hs
    rw [hs]
    by_cases h : ∃ i, s ∈ A i
    · obtain ⟨i, hi⟩ := h
      rw [indicator_of_mem (mem_iUnion.2 ⟨i, hi⟩)]
      exact hd.hasSum_indicator_apply_of_mem (fun _ _ => (1 : 𝕜)) hi
    · rw [indicator_of_notMem (by simpa using h)]
      simp [indicator_of_notMem (fun hi => h ⟨_, hi⟩)]
  simpa using ae_hasSum_apply_linftyIndicator_mul hw hA hd (Lp.memLp _).norm
    (hT.ae_sum_norm_apply_linftyIndicator_le hA hd (.iUnion hA) (subset_iUnion A))
    (C := 1) (fun _ => by simp) hφ

/-- **The densities of a preadjoint.** If `V : Lʳ(ν) → L¹(μ)` satisfies
`∫ (T f) g dν = ∫ f (V g) dμ`, where `V` need not be linear, then for every measurable `E` of
finite `ν`-measure the functional `f ↦ ∫_E T f dν` is integration against `V 𝟙_E ∈ L¹(μ)`. -/
theorem exists_integrable_setIntegral_eq_of_preadjoint {r : ℝ≥0∞} (V : Lp 𝕜 r ν → Lp 𝕜 1 μ)
    (hV : ∀ (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 r ν), ∫ t, T f t * g t ∂ν = ∫ s, f s * V g s ∂μ)
    {E : Set R} (hE : MeasurableSet E) (hνE : ν E < ∞) :
    ∃ w : S → 𝕜, Integrable w μ ∧ ∀ f : Lp 𝕜 ∞ μ, ∫ t in E, T f t ∂ν = ∫ s, f s * w s ∂μ := by
  refine ⟨V (indicatorConstLp r hE.nullMeasurableSet hνE.ne 1), L1.integrable_coeFn _, fun f => ?_⟩
  rw [← hV, ← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := r) (hs := hE.nullMeasurableSet) (hμs := hνE.ne)
    (c := (1 : 𝕜))] with t ht
  simp [ht, ← Set.indicator_mul_right]

/-- **Positive operators with a preadjoint are countably additive on partitions.** Let
`T : L∞(μ) → L^q(ν)` be positive, with `ν` σ-finite, and let `V : Lʳ(ν) → L¹(μ)` satisfy
`∫ (T f) g dν = ∫ f (V g) dμ`, where `V` need not be linear. Then for pairwise disjoint
measurable sets `Aᵢ`, almost everywhere `∑ᵢ T 𝟙_{Aᵢ} = T 𝟙_{⋃ᵢ Aᵢ}`. -/
theorem IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint [Countable ι]
    [SigmaFinite ν] {r : ℝ≥0∞} (hT : T.IsPositiveOnLp) (V : Lp 𝕜 r ν → Lp 𝕜 1 μ)
    (hV : ∀ (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 r ν), ∫ t, T f t * g t ∂ν = ∫ s, f s * V g s ∂μ)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    ∀ᵐ t ∂ν, HasSum (fun i => T (linftyIndicator μ 𝕜 (A i) (hA i)) t)
      (T (linftyIndicator μ 𝕜 (⋃ i, A i) (.iUnion hA)) t) :=
  hT.ae_hasSum_apply_linftyIndicator
    (fun _ hE hνE => exists_integrable_setIntegral_eq_of_preadjoint V hV hE hνE) hA hd

end ContinuousLinearMap
