/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.Linfty.DisjointIndicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Approximation in Bochner `L∞`

Finitely-valued simple functions are in general not norm dense in Banach-valued `L∞`. A class
`f ∈ L∞` lies in their closure exactly when, for every `ε > 0`, almost all values of `f` lie within
`ε` of a fixed finite set (`MeasureTheory.Lp.mem_closure_simpleFunc_top_iff`). Simple functions
are dense when closed balls of `E` are compact (`MeasureTheory.SimpleFunc.denseRange_toLpTop`).
They are not dense when `E` is infinite-dimensional over a complete nontrivially normed field `𝕜`
and `μ` has infinitely many pairwise disjoint measurable sets of nonzero measure
(`MeasureTheory.Lp.simpleFunc.not_dense_top`): by Riesz's lemma a bounded sequence `(eₙ)` with
`‖eₘ - eₙ‖ ≥ 1` for `m ≠ n` exists, and the class of `∑ₙ 𝟙_{Aₙ} eₙ`
(`TauCeti.linftyDisjointIndicatorₗᵢ`) is not in the closure. Over `ℝ` or `ℂ`, for such a
measure, density is therefore equivalent to finite dimension of `E`
(`MeasureTheory.Lp.simpleFunc.dense_top_iff`).

This file also records the two approximation statements that replace simple-function density at
the exponent `∞`.

* In the support-restricted space `L∞_σ` (`TauCeti.linftySigma`), bounded countably-valued
  functions `∑ₙ 𝟙_{Aₙ} cₙ`, with pairwise disjoint measurable `Aₙ` of finite measure, are norm
  dense. The approximant can be chosen with `‖cₙ‖ ≤ ‖f‖` and hence with norm at most `‖f‖`
  (`MeasureTheory.AEFinStronglyMeasurable.exists_ae_eq_tsum_indicator_const_dist_lt`); for
  σ-finite `μ` these classes are dense in all of native `L∞`
  (`TauCeti.dense_setOf_ae_hasSum_indicator`). Moreover the closure of these classes is exactly
  `L∞_σ` (`TauCeti.closure_setOf_ae_eq_tsum_indicator_const`). In a representation
  `f = ∑ₙ 𝟙_{Aₙ} xₙ` the values on sets of positive measure are bounded by `‖f‖`, and the others
  can be replaced by zero (`Pairwise.exists_norm_le_ae_hasSum_indicator`).
* With values in a proper space, simple functions approximate every `Lᵖ` function, including at
  `p = ∞` (`MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt_of_properSpace`).
* In native `L∞`, simple functions approximate locally in measure: on a set of finite measure and
  outside a set of arbitrarily small measure, a simple function of finite-measure support bounded
  by `‖f‖` is uniformly close to `f`
  (`MeasureTheory.Lp.exists_simpleFunc_norm_le_measure_inter_dist_ge_lt`).

The pointwise constructions are
`MeasureTheory.AEFinStronglyMeasurable.exists_dist_tsum_indicator_const_lt` and
`MeasureTheory.AEStronglyMeasurable.exists_simpleFunc_measure_inter_dist_ge_lt`, applied with the
closed ball of radius `‖f‖` as the set of values.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Lemma 1.2.19 and Remarks 1.2.20–1.2.21.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}

namespace MeasureTheory.AEFinStronglyMeasurable

/-- **Countably-valued approximation in `L∞_σ`.** Every class `f ∈ L∞_σ`, that is, every almost
everywhere finitely strongly measurable class, is within `ε` of the class of a countable sum
`∑ₙ 𝟙_{Aₙ} cₙ` over pairwise disjoint measurable sets of finite measure, with `‖cₙ‖ ≤ ‖f‖`. The
approximating class lies in `L∞_σ` and has norm at most `‖f‖`. -/
theorem exists_ae_eq_tsum_indicator_const_dist_lt {f : Lp E ∞ μ}
    (hf : AEFinStronglyMeasurable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ → Set α) (c : ℕ → E), (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) < ∞) ∧
      Pairwise (Disjoint on A) ∧ (∀ n, ‖c n‖ ≤ ‖f‖) ∧
      ∃ g : Lp E ∞ μ, AEFinStronglyMeasurable g μ ∧
        g =ᵐ[μ] (fun x ↦ ∑' n, (A n).indicator (fun _ ↦ c n) x) ∧ ‖g‖ ≤ ‖f‖ ∧ dist f g < ε := by
  obtain ⟨A, c, hA, hμA, hAd, hc, hae⟩ :=
    hf.exists_dist_tsum_indicator_const_lt
      (K := Metric.closedBall 0 ‖f‖) ⟨0, Metric.mem_closedBall_self (norm_nonneg f)⟩
      (by simpa using Lp.ae_norm_le_norm_top f) (half_pos hε)
  simp only [mem_closedBall_zero_iff] at hc
  set G : α → E := fun x ↦ ∑' n, (A n).indicator (fun _ ↦ c n) x
  have hG : FinStronglyMeasurable G μ := finStronglyMeasurable_tsum_indicator_const hA hμA hAd c
  have hGf (x : α) : ‖G x‖ ≤ ‖f‖ := by
    rcases hAd.tsum_indicator_apply_mem (fun n _ ↦ c n) x with h | ⟨n, h⟩
    · simp [G, h]
    · simpa [G, ← h] using hc n
  have hGmem : MemLp G ∞ μ :=
    memLp_top_of_bound hG.stronglyMeasurable.aestronglyMeasurable ‖f‖ (.of_forall hGf)
  refine ⟨A, c, hA, hμA, hAd, hc, hGmem.toLp G, ?_, hGmem.coeFn_toLp, ?_, ?_⟩
  · exact hG.aefinStronglyMeasurable.congr hGmem.coeFn_toLp.symm
  · refine Lp.norm_le_of_ae_bound_top (norm_nonneg f) ?_
    filter_upwards [hGmem.coeFn_toLp] with x hx
    exact hx ▸ hGf x
  · refine (Lp.dist_le_of_ae_dist_le_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    filter_upwards [hae, hGmem.coeFn_toLp] with x hx hGx
    exact hGx ▸ hx.le

end MeasureTheory.AEFinStronglyMeasurable

namespace TauCeti

variable [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- **Density of countably-valued functions in `L∞_σ`.** The closure in native `L∞` of the
classes of countable sums `∑ₙ 𝟙_{Aₙ} cₙ`, over pairwise disjoint measurable sets of finite
measure, is the support-restricted space `L∞_σ`. -/
theorem closure_setOf_ae_eq_tsum_indicator_const :
    closure {g : Lp E ∞ μ | ∃ (A : ℕ → Set α) (c : ℕ → E), (∀ n, MeasurableSet (A n)) ∧
      (∀ n, μ (A n) < ∞) ∧ Pairwise (Disjoint on A) ∧
      g =ᵐ[μ] fun x ↦ ∑' n, (A n).indicator (fun _ ↦ c n) x} = linftySigma 𝕜 E μ := by
  refine (closure_minimal ?_ isClosed_linftySigma).antisymm fun f hf ↦ ?_
  · rintro g ⟨A, c, hA, hμA, hAd, hg⟩
    exact (mem_linftySigma_iff_of_ae_eq hg).2
      (finStronglyMeasurable_tsum_indicator_const hA hμA hAd c).aefinStronglyMeasurable
  · refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨A, c, hA, hμA, hAd, -, g, -, hg, -, hfg⟩ :=
      (mem_linftySigma_iff.1 hf).exists_ae_eq_tsum_indicator_const_dist_lt hε
    exact ⟨g, ⟨A, c, hA, hμA, hAd, hg⟩, hfg⟩

/-- **Density of countably-valued functions for σ-finite measures.** If `μ` is σ-finite, the
classes `f = ∑ₙ 𝟙_{Aₙ} cₙ` (almost everywhere), over pairwise disjoint measurable sets of finite
measure, are dense in native `L∞(μ; E)`. -/
theorem dense_setOf_ae_hasSum_indicator [SigmaFinite μ] :
    Dense {g : Lp E ∞ μ | ∃ (A : ℕ → Set α) (c : ℕ → E), (∀ n, MeasurableSet (A n)) ∧
      (∀ n, μ (A n) < ∞) ∧ Pairwise (Disjoint on A) ∧
      ∀ᵐ x ∂μ, HasSum (fun n ↦ (A n).indicator (fun _ ↦ c n) x) (g x)} :=
  Metric.dense_iff.2 fun f r hr ↦ by
    obtain ⟨A, c, hA, hμA, hAd, -, g, -, hg, -, hfg⟩ :=
      ((Lp.stronglyMeasurable f).finStronglyMeasurable μ).aefinStronglyMeasurable
        |>.exists_ae_eq_tsum_indicator_const_dist_lt hr
    exact ⟨g, Metric.mem_ball.2 (by rwa [dist_comm]), A, c, hA, hμA, hAd,
      hg.mono fun x hx ↦ by rw [hx]; exact hAd.hasSum_indicator_apply (fun n _ ↦ c n) x⟩

end TauCeti

/-- **Bounding the values of a countably valued class.** If `f = ∑ᵢ 𝟙_{Aᵢ} xᵢ` almost everywhere
with pairwise disjoint sets `Aᵢ`, then also `f = ∑ᵢ 𝟙_{Aᵢ} yᵢ` almost everywhere, where `‖yᵢ‖ ≤ ‖f‖`
and `yᵢ = xᵢ` unless `μ Aᵢ = 0`. -/
theorem Pairwise.exists_norm_le_ae_hasSum_indicator {ι : Type*} [Countable ι] {A : ι → Set α}
    (hd : Pairwise (Disjoint on A)) {x : ι → E} {f : Lp E ∞ μ}
    (hf : ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => x i) s) (f s)) :
    ∃ y : ι → E, (∀ i, ‖y i‖ ≤ ‖f‖) ∧ (∀ i, μ (A i) ≠ 0 → y i = x i) ∧
      ∀ᵐ s ∂μ, HasSum (fun i => (A i).indicator (fun _ => y i) s) (f s) := by
  classical
  refine ⟨fun i => if μ (A i) = 0 then 0 else x i, fun i => ?_, fun i h => by simp [h], ?_⟩
  · dsimp only
    split_ifs with h
    · simp
    -- On a set of positive measure, `f = xᵢ` almost everywhere and `‖f‖` bounds `f`.
    by_contra hlt
    refine h (measure_mono_null (fun s hs => ?_) (ae_iff.1 (hf.and (Lp.ae_norm_le_norm_top f))))
    rintro ⟨h₁, h₂⟩
    rw [h₁.unique (hd.hasSum_indicator_apply_of_mem (fun j _ => x j) hs)] at h₂
    exact hlt h₂
  have hnull : ∀ᵐ s ∂μ, ∀ i, μ (A i) = 0 → s ∉ A i := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : μ (A i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs _ using hs
    · exact .of_forall fun s h' => absurd h' h
  filter_upwards [hf, hnull] with s hs hsn
  convert hs using 2 with i
  by_cases h : μ (A i) = 0
  · simp [indicator_of_notMem (hsn i h)]
  · simp [h]

namespace MeasureTheory.Lp

/-- **Local approximation by simple functions in `L∞`.** For `f ∈ L∞`, a set `B` of finite
measure, `ε > 0` and `δ > 0`, there is a simple function `φ` of finite-measure support with
`‖φ‖ ≤ ‖f‖` everywhere such that `‖f - φ‖ < ε` on `B` outside a set of measure less than `δ`. -/
theorem exists_simpleFunc_norm_le_measure_inter_dist_ge_lt (f : Lp E ∞ μ) {B : Set α}
    (hB : μ B ≠ ∞) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ φ : SimpleFunc α E, (∀ x, ‖φ x‖ ≤ ‖f‖) ∧ μ (support φ) < ∞ ∧
      μ (B ∩ {x | ε ≤ dist (f x) (φ x)}) < δ := by
  obtain ⟨φ, hφ, hsupp, hB⟩ :=
    (Lp.aestronglyMeasurable f).exists_simpleFunc_measure_inter_dist_ge_lt
      (K := Metric.closedBall 0 ‖f‖) (by simpa using Lp.ae_norm_le_norm_top f) hB hε hδ
  refine ⟨φ, fun x ↦ ?_, hsupp, hB⟩
  rcases hφ (mem_range_self x) with h | h
  · simp [h]
  · simpa using h

/-- **The closure of the simple functions in `L∞`.** A class `f ∈ L∞` is a norm limit of
finitely-valued simple functions exactly when, for every `ε > 0`, almost all values of `f` lie
within `ε` of a fixed finite set. -/
theorem mem_closure_simpleFunc_top_iff {f : Lp E ∞ μ} :
    f ∈ closure (Lp.simpleFunc E ∞ μ : Set (Lp E ∞ μ)) ↔
      ∀ ε > 0, ∃ t : Finset E, ∀ᵐ x ∂μ, ∃ c ∈ t, dist (f x) c < ε := by
  refine Metric.mem_closure_iff.trans ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨g, hg, hfg⟩ := h ε hε
    set φ := simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc E ∞ μ)
    refine ⟨φ.range, ?_⟩
    filter_upwards [Lp.ae_dist_le_dist_top f g, simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩]
      with x hx hφx
    exact ⟨φ x, φ.mem_range_self x, hφx ▸ hx.trans_lt hfg⟩
  · -- List `t` as `e 0, e 1, …`; the nearest of `e 0, …, e #t` to `f x` is within `ε / 2`.
    obtain ⟨t, ht⟩ := h (ε / 2) (half_pos hε)
    borelize E
    have hf := Lp.aestronglyMeasurable f
    set e : ℕ → E := fun n ↦ t.toList[n]?.getD 0
    set φ := (SimpleFunc.nearestPt e t.card).comp _ hf.stronglyMeasurable_mk.measurable
    set g := SimpleFunc.toLp φ (SimpleFunc.memLp_top φ μ)
    have hg : ((g : Lp E ∞ μ) : α → E) =ᵐ[μ] φ := by
      rw [simpleFunc.toLp_eq_toLp]
      exact MemLp.coeFn_toLp _
    refine ⟨g, g.property, (Lp.dist_le_of_ae_dist_le_top (half_pos hε).le ?_).trans_lt
      (half_lt_self hε)⟩
    filter_upwards [ht, hf.ae_eq_mk, hg] with x ⟨c, hc, hxc⟩ hfx hgx
    rw [hfx] at hxc ⊢
    rw [hgx]
    obtain ⟨n, hn, rfl⟩ : ∃ n ≤ t.card, e n = c := by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 hc)
      exact ⟨n, ((List.getElem?_eq_some_iff.1 hn).1.trans_eq t.length_toList).le, by simp [e, hn]⟩
    have hφx := SimpleFunc.edist_nearestPt_le e (hf.mk f x) hn
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hφx
    rw [dist_comm]
    exact hφx.trans ((dist_comm _ _).trans_lt hxc).le

section NotDense

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- **Simple functions are not dense in `L∞` with infinite-dimensional values.** If `E` is an
infinite-dimensional normed space over a complete field and `μ` has infinitely many pairwise
disjoint measurable sets of nonzero measure, then finitely-valued simple functions are not norm
dense in `L∞(μ; E)`. -/
theorem simpleFunc.not_dense_top [CompleteSpace 𝕜] (hE : ¬FiniteDimensional 𝕜 E)
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (hAd : Pairwise (Disjoint on A))
    (hμA : ∀ n, μ (A n) ≠ 0) : ¬Dense (Lp.simpleFunc E ∞ μ : Set (Lp E ∞ μ)) := by
  -- Riesz's lemma gives a bounded sequence `e` with `‖e m - e n‖ ≥ 1` for `m ≠ n`, and the class
  -- of `∑ₙ 𝟙_{Aₙ} eₙ` (`linftyDisjointIndicatorₗᵢ`) is almost everywhere `eₙ` on `Aₙ`.
  obtain ⟨R, e, -, he, hsep⟩ := exists_seq_norm_le_one_le_norm_sub hE
  set ê : lp (fun _ : ℕ ↦ E) ∞ := ⟨e, memℓp_infty_iff.2 ⟨R, forall_mem_range.2 he⟩⟩
  intro hdense
  obtain ⟨t, ht⟩ := mem_closure_simpleFunc_top_iff.1
    (hdense (TauCeti.linftyDisjointIndicatorₗᵢ 𝕜 hA hμA hAd ê)) (1 / 2) one_half_pos
  -- Each `eₙ` is within `1 / 2` of the finite set `t`, since `Aₙ` is not null.
  have hex (n : ℕ) : ∃ c ∈ t, dist (e n) c < 1 / 2 := by
    obtain ⟨x, -, hx, hFx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hμA n)
      ((ae_restrict_of_ae ht).and
        (TauCeti.linftyDisjointIndicatorₗᵢ_ae_eq_on (𝕜 := 𝕜) hA hμA hAd ê n))
    rw [hFx] at hx
    exact hx
  -- Two of the `eₙ` share a nearby point of `t`, so they are closer than `1`.
  choose c hct hc using hex
  obtain ⟨m, n, hmn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite fun n ↦ (⟨c n, hct n⟩ : t)
  have hcmn' : c m = c n := congrArg Subtype.val hcmn
  have h₁ : 1 ≤ dist (e m) (e n) := by
    rw [_root_.dist_eq_norm]
    exact hsep hmn
  have h₂ := hc m
  rw [hcmn'] at h₂
  linarith [hc n, dist_triangle_right (e m) (e n) (c n)]

/-- **Simple-function density in `L∞` detects finite dimension.** Over a locally compact field
such as `ℝ` or `ℂ`, and for a measure with infinitely many pairwise disjoint measurable sets of
nonzero measure, finitely-valued simple functions are norm dense in `L∞(μ; E)` exactly when `E`
is finite-dimensional. -/
theorem simpleFunc.dense_top_iff [LocallyCompactSpace 𝕜] {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet (A n)) (hAd : Pairwise (Disjoint on A)) (hμA : ∀ n, μ (A n) ≠ 0) :
    Dense (Lp.simpleFunc E ∞ μ : Set (Lp E ∞ μ)) ↔ FiniteDimensional 𝕜 E := by
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  refine ⟨fun h ↦ of_not_not fun hE ↦ not_dense_top hE hA hAd hμA h, fun _ ↦ ?_⟩
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  refine (SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := 𝕜)).mono (range_subset_iff.2 fun s ↦ ?_)
  rw [Lp.ext ((SimpleFunc.coeFn_toLpTop s).trans (s.memLp_top μ).coeFn_toLp.symm)]
  exact (SimpleFunc.toLp s (s.memLp_top μ)).property

end NotDense

end MeasureTheory.Lp

namespace MeasureTheory.MemLp

/-- **Simple approximation at every exponent.** An `Lᵖ` function with values in a proper space is
within any positive `Lᵖ` distance of a simple function, including at `p = ∞`, where this is
uniform approximation off a null set. For `p < ∞` no properness is needed
(`MeasureTheory.MemLp.exists_simpleFunc_eLpNorm_sub_lt`). -/
theorem exists_simpleFunc_eLpNorm_sub_lt_of_properSpace [ProperSpace E]
    {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : SimpleFunc α E, eLpNorm (f - ⇑g) p μ < ε := by
  rcases ne_or_eq p ∞ with hp | rfl
  · obtain ⟨g, hg, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε
    exact ⟨g, hg⟩
  -- the density of simple functions in `L∞` is stated for a linear map; the scalars `ℤ`, which
  -- act boundedly on every normed group, avoid assuming any module structure on `E`
  have : IsBoundedSMul ℤ E := .of_norm_smul_le norm_zsmul_le
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := EMetric.mem_closure_iff.1
    ((SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := ℤ)) (hf.toLp f)) ε (pos_iff_ne_zero.2 hε)
  refine ⟨g, (eLpNorm_congr_ae ?_).trans_lt ((Lp.edist_def _ _).symm.trans_lt hg)⟩
  filter_upwards [hf.coeFn_toLp, SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := ℤ) g] with x h₁ h₂
  simp [h₁, h₂]

end MeasureTheory.MemLp
