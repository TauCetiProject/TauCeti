/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import Mathlib.Topology.MetricSpace.Dilation
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Separability of Bochner spaces

Mathlib proves that `Lᵖ(μ; E)` is separable for `1 ≤ p < ∞` whenever `E` is separable and the
measure `μ` is separable (`MeasureTheory.Lp.SecondCountableTopology`); here a measure is
separable (`MeasureTheory.IsSeparable`) when a countable family of measurable sets approximates
every set of finite measure in the pseudometric `μ (s ∆ t)`. This file proves the converse and
the resulting characterization.

The constants embed into `Lᵖ` through the indicator of any measurable set `s` of finite positive
measure, `c ↦ 𝟙_s c`, which scales distances by `μ(s)^(1/p)`. Hence separability of `Lᵖ(μ; E)`
forces separability of `E` (`TauCeti.separableSpace_of_separableSpace_Lp`). For a fixed
`c ≠ 0`, the distance between `𝟙_s c` and `𝟙_t c` is `‖c‖ μ(s ∆ t)^(1/p)` whenever
`μ(s ∆ t) ≠ 0`, so a countable dense set of such indicators yields a countable measure-dense
family and `μ` is separable (`TauCeti.isSeparable_of_separableSpace_Lp`). Both implications hold
for every `1 ≤ p ≤ ∞`.

For `0 < p < ∞` an `Lᵖ` function vanishes almost everywhere on every measurable set containing no
measurable subset of finite positive measure (`TauCeti.ae_restrict_eq_zero_of_memLp`), by
Chebyshev's inequality. Therefore `Lᵖ(μ; E)` is nonzero exactly when `E` is nonzero and `μ` has a
measurable set of finite positive measure (`TauCeti.nontrivial_Lp_iff`), and for nonzero
`Lᵖ(μ; E)` with `1 ≤ p < ∞`, separability is equivalent to separability of both `E` and `μ`
(`TauCeti.separableSpace_Lp_iff`).

A separable measure splits along a measurable set `S`: on `S` it is σ-finite and separable, while
`Sᶜ` is purely infinite, meaning each of its measurable subsets has measure zero or infinity
(`TauCeti.isSeparable_iff_exists_sigmaFinite_restrict`). One may take `S` to be the union of a
countable measure-dense family of sets of finite measure, which then generates the measurable
subsets of `S` modulo null sets (`TauCeti.exists_countable_measureDense_sUnion`, from
`MeasureTheory.Measure.MeasureDense.exists_measurableSet_generateFrom_ae_eq_inter`, a
Borel–Cantelli argument). Restriction to such an `S` is a linear isometric equivalence of `Lᵖ`
spaces for `1 ≤ p < ∞`, with extension by zero as inverse (`TauCeti.restrictLpEquivₗᵢ`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Definition 1.2.27 and Proposition 1.2.29, pp. 27–28.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Filter
open scoped ENNReal symmDiff

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}

section Vanishing

/-- **`Lᵖ` functions vanish on purely infinite sets.** For `0 < p < ∞`, if a measurable set `S`
has no measurable subset of finite positive measure, then every `Lᵖ` function vanishes almost
everywhere on `S`. -/
theorem ae_restrict_eq_zero_of_memLp (hp₀ : p ≠ 0) (hp : p ≠ ∞) {f : α → E} (hf : MemLp f p μ)
    {S : Set α} (hS : MeasurableSet S) (hS₀ : ∀ t ⊆ S, MeasurableSet t → μ t ≠ ∞ → μ t = 0) :
    f =ᵐ[μ.restrict S] 0 := by
  have hfm := hf.aestronglyMeasurable
  set g := hfm.mk f
  have hg : MemLp g p μ := hf.ae_eq hfm.ae_eq_mk
  -- Each level set `{(n : ℝ≥0∞)⁻¹ ≤ ‖g‖ₑ}` has finite measure by Chebyshev's inequality, so its
  -- part inside `S` is null.
  have hlevel (n : ℕ) : μ (S ∩ {x | (n : ℝ≥0∞)⁻¹ ≤ ‖g x‖ₑ}) = 0 := by
    refine hS₀ _ inter_subset_left
      (hS.inter (measurableSet_le measurable_const hfm.stronglyMeasurable_mk.eNorm)) ?_
    exact ne_top_of_le_ne_top
      (hg.meas_ge_lt_top'_eNorm hp₀ hp (by simp) (by simp)).ne (measure_mono inter_subset_right)
  refine EventuallyEq.trans (ae_restrict_of_ae hfm.ae_eq_mk) ?_
  rw [EventuallyEq, ae_restrict_iff' hS, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hlevel)
  simp only [mem_ofPred_eq, not_imp, Pi.zero_apply] at hx
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hx.2)
  exact mem_iUnion.2 ⟨n, hx.1, hn.le⟩

/-- For `0 < p < ∞`, `Lᵖ(μ; E)` is nonzero exactly when `E` is nonzero and `μ` has a measurable
set of finite positive measure. -/
theorem nontrivial_Lp_iff (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    Nontrivial (Lp E p μ) ↔ Nontrivial E ∧ ∃ s, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, s, hs, hμ₀, hμ⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := exists_ne (0 : Lp E p μ)
    refine ⟨?_, ?_⟩
    · by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      exact hf (Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _))
    · by_contra! hμ
      have h := ae_restrict_eq_zero_of_memLp hp₀ hp (Lp.memLp f) .univ
        fun t _ ht hμt ↦ by_contra fun h ↦ hμt (hμ t ht h)
      rw [Measure.restrict_univ] at h
      exact hf (Lp.ext (h.trans (Lp.coeFn_zero E p μ).symm))
  · obtain ⟨c, hc⟩ := exists_ne (0 : E)
    exact ⟨indicatorConstLp p hs hμ c, 0, by simp [hμ₀, hc]⟩

end Vanishing

section Separability

variable (p) in
/-- **Separability of `Lᵖ` forces separability of the target.** If `Lᵖ(μ; E)` is separable and `μ`
has a measurable set of finite positive measure, then `E` is separable. -/
theorem separableSpace_of_separableSpace_Lp [Fact (1 ≤ p)]
    [TopologicalSpace.SeparableSpace (Lp E p μ)] {s : Set α} (hs : MeasurableSet s)
    (hμ₀ : μ s ≠ 0) (hμ : μ s ≠ ∞) : TopologicalSpace.SeparableSpace E := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr : 0 < μ.real s ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hμ₀ hμ) _
  -- The constants embed into `Lᵖ` by `c ↦ 𝟙_s c`, which multiplies distances by `μ(s)^(1/p)`.
  let φ : E →ᵈ Lp E p μ := Dilation.mkOfDistEq (fun c ↦ indicatorConstLp p hs hμ c)
    ⟨⟨_, hr.le⟩, fun h ↦ hr.ne' (congrArg NNReal.toReal h), fun c d ↦ by
      rw [dist_eq_norm, dist_eq_norm, indicatorConstLp_sub, norm_indicatorConstLp' hp₀ hμ₀]
      exact mul_comm _ _⟩
  have := (Dilation.isEmbedding φ).secondCountableTopology
  infer_instance

variable (E p) in
/-- **Separability of `Lᵖ` forces separability of the measure.** If `Lᵖ(μ; E)` is separable for a
nonzero `E`, then `μ` is separable. This holds for every `1 ≤ p ≤ ∞`. -/
theorem isSeparable_of_separableSpace_Lp [Fact (1 ≤ p)]
    [TopologicalSpace.SeparableSpace (Lp E p μ)] [Nontrivial E] : IsSeparable μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  -- The indicator classes `𝟙_s c` of sets of finite measure have a countable dense subfamily.
  let Φ : {s : Set α // MeasurableSet s ∧ μ s ≠ ∞} → Lp E p μ :=
    fun s ↦ indicatorConstLp p s.property.1 s.property.2 c
  obtain ⟨D, hDΦ, hD, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range Φ)).exists_countable_dense_subset
  choose g hg using fun y : D ↦ hDΦ y.property
  have := hD.to_subtype
  refine ⟨⟨range fun y : D ↦ (g y : Set α), countable_range _,
    fun _ ⟨y, hy⟩ ↦ hy ▸ (g y).property.1, fun s hs hμs ε hε ↦ ?_⟩⟩
  have hδ : 0 < ‖c‖ₑ * ENNReal.ofReal ε ^ (1 / p.toReal) :=
    ENNReal.mul_pos (eNorm_ne_zero.2 hc)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top).ne'
  obtain ⟨y, hyD, hy⟩ := EMetric.mem_closure_iff.1 (hdense (mem_range_self ⟨s, hs, hμs⟩)) _ hδ
  refine ⟨g ⟨y, hyD⟩, ⟨⟨y, hyD⟩, rfl⟩, ?_⟩
  -- If `ε ≤ μ (s ∆ t)`, then `𝟙_s c` and `𝟙_t c` are at distance at least `‖c‖ ε^(1/p)`.
  by_contra! hle
  have hy' : edist (Φ ⟨s, hs, hμs⟩) (Φ (g ⟨y, hyD⟩)) < ‖c‖ₑ * ENNReal.ofReal ε ^ (1 / p.toReal) :=
    by rwa [show Φ (g ⟨y, hyD⟩) = y from hg ⟨y, hyD⟩]
  rw [show edist (Φ ⟨s, hs, hμs⟩) (Φ (g ⟨y, hyD⟩)) = _ from
    edist_indicatorConstLp_eq_mul_rpow hp₀ c ((ENNReal.ofReal_pos.2 hε).trans_le hle).ne'] at hy'
  exact hy'.not_ge (mul_le_mul_right (ENNReal.rpow_le_rpow hle (by positivity)) _)

/-- **Separability of Bochner spaces.** For `1 ≤ p < ∞` and nonzero `Lᵖ(μ; E)`, the space
`Lᵖ(μ; E)` is separable exactly when `E` and `μ` are separable. By `TauCeti.nontrivial_Lp_iff`,
`Lᵖ(μ; E)` is nonzero exactly when `E` is nonzero and `μ` has a measurable set of finite positive
measure. -/
theorem separableSpace_Lp_iff [Fact (1 ≤ p)] (hp : p ≠ ∞) [Nontrivial (Lp E p μ)] :
    TopologicalSpace.SeparableSpace (Lp E p μ) ↔
      TopologicalSpace.SeparableSpace E ∧ IsSeparable μ := by
  obtain ⟨_, s, hs, hμ₀, hμ⟩ :=
    (nontrivial_Lp_iff (E := E) (μ := μ) (zero_lt_one.trans_le Fact.out).ne' hp).1 ‹_›
  refine ⟨fun _ ↦ ⟨separableSpace_of_separableSpace_Lp p hs hμ₀ hμ,
    isSeparable_of_separableSpace_Lp E p⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have : Fact (p ≠ ∞) := ⟨hp⟩
  infer_instance

end Separability

section Decomposition

/-- **A measure-dense family generates finite-measure sets modulo null sets.** Every measurable
set `u` of finite measure is almost everywhere equal to a set in the σ-algebra generated by a
measure-dense family `𝒜`: if `μ (u ∆ t n) < 2⁻ⁿ` with `t n ∈ 𝒜`, then `u` is almost everywhere
equal to `limsup t` by the Borel–Cantelli lemma. -/
theorem _root_.MeasureTheory.Measure.MeasureDense.exists_measurableSet_generateFrom_ae_eq
    {𝒜 : Set (Set α)} (h𝒜 : μ.MeasureDense 𝒜) {u : Set α} (hu : MeasurableSet u)
    (hμu : μ u ≠ ∞) : ∃ v, MeasurableSet[MeasurableSpace.generateFrom 𝒜] v ∧ v =ᵐ[μ] u := by
  choose t ht htu using fun n : ℕ ↦ h𝒜.approx u hu hμu ((1 / 2) ^ n) (by positivity)
  refine ⟨limsup t atTop, @MeasurableSet.measurableSet_limsup _ (MeasurableSpace.generateFrom 𝒜) _
    fun n ↦ MeasurableSpace.measurableSet_generateFrom (ht n), ?_⟩
  have hnull : μ (limsup (fun n ↦ u ∆ t n) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2)) ?_)
    rw [← tsum_geometric_two,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
    exact tsum_le_tsum fun n ↦ (htu n).le
  refine ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ ?_) hnull,
    measure_mono_null (fun x hx ↦ ?_) hnull⟩
  · exact mem_limsup_iff_frequently_mem.2 ((mem_limsup_iff_frequently_mem.1 hx.1).mono
      fun n hn ↦ mem_symmDiff.2 (Or.inr ⟨hn, hx.2⟩))
  · obtain ⟨hxu, hxt⟩ := hx
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hxt
    exact mem_limsup_iff_frequently_mem.2 (hxt.mono
      fun n hn ↦ mem_symmDiff.2 (Or.inl ⟨hxu, hn⟩)).frequently

/-- **A countable measure-dense family generates its union modulo null sets.** If `𝒜` is a
countable measure-dense family of sets of finite measure, then the trace on `⋃₀ 𝒜` of every
measurable set is almost everywhere equal to a set in the σ-algebra generated by `𝒜`. -/
theorem _root_.MeasureTheory.Measure.MeasureDense.exists_measurableSet_generateFrom_ae_eq_inter
    {𝒜 : Set (Set α)} (h𝒜 : μ.MeasureDense 𝒜) (h𝒜c : 𝒜.Countable) (h𝒜fin : ∀ t ∈ 𝒜, μ t ≠ ∞)
    {u : Set α} (hu : MeasurableSet u) :
    ∃ v, MeasurableSet[MeasurableSpace.generateFrom 𝒜] v ∧ v =ᵐ[μ] u ∩ ⋃₀ 𝒜 := by
  choose! v hv hvu using fun t (ht : t ∈ 𝒜) ↦
    h𝒜.exists_measurableSet_generateFrom_ae_eq (hu.inter (h𝒜.measurable t ht))
      (ne_top_of_le_ne_top (h𝒜fin t ht) (measure_mono inter_subset_right))
  refine ⟨⋃ t ∈ 𝒜, v t, @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom 𝒜) _ _ h𝒜c hv,
    ?_⟩
  rw [sUnion_eq_biUnion, inter_iUnion₂]
  exact EventuallyEqSet.countable_bUnion (s := fun t _ ↦ v t) h𝒜c hvu

/-- **The σ-finite carrier of a separable measure.** A separable measure has a countable
measure-dense family `𝒜` of sets of finite measure whose union carries it: no measurable set of
finite positive measure lies outside `⋃₀ 𝒜`. Moreover `𝒜` generates the measurable subsets of
`⋃₀ 𝒜` modulo null sets. -/
theorem exists_countable_measureDense_sUnion [IsSeparable μ] :
    ∃ 𝒜 : Set (Set α), 𝒜.Countable ∧ μ.MeasureDense 𝒜 ∧ (∀ t ∈ 𝒜, μ t ≠ ∞) ∧
      (∀ t ⊆ (⋃₀ 𝒜)ᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) ∧
      ∀ u, MeasurableSet u →
        ∃ v, MeasurableSet[MeasurableSpace.generateFrom 𝒜] v ∧ v =ᵐ[μ] u ∩ ⋃₀ 𝒜 := by
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense μ
  have h𝒜c' : {s | s ∈ 𝒜 ∧ μ s ≠ ∞}.Countable := h𝒜c.mono fun _ h ↦ h.1
  refine ⟨{s | s ∈ 𝒜 ∧ μ s ≠ ∞}, h𝒜c', h𝒜.fin_meas, fun _ h ↦ h.2, ?_,
    fun u hu ↦ h𝒜.fin_meas.exists_measurableSet_generateFrom_ae_eq_inter h𝒜c' (fun _ h ↦ h.2) hu⟩
  intro t ht htm hμt
  by_contra h0
  -- A member `u` of the family approximating `t` is disjoint from `t`, so `μ t ≤ μ (t ∆ u)`.
  obtain ⟨u, hu, htu⟩ :=
    h𝒜.fin_meas.approx t htm hμt (μ t).toReal (ENNReal.toReal_pos h0 hμt)
  rw [ENNReal.ofReal_toReal hμt] at htu
  exact htu.not_ge (measure_mono fun x hx ↦
    mem_symmDiff.2 (Or.inl ⟨hx, fun hxu ↦ ht hx (mem_sUnion_of_mem hxu hu)⟩))

/-- A measure is separable if its restriction to a measurable set `S` is separable and the
complement `Sᶜ` contains no measurable set of finite positive measure. -/
theorem isSeparable_of_isSeparable_restrict {S : Set α} (hS : MeasurableSet S)
    [IsSeparable (μ.restrict S)] (hcompl : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) :
    IsSeparable μ := by
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense (μ.restrict S)
  refine ⟨⟨(· ∩ S) '' 𝒜, h𝒜c.image _, ?_, fun u hu hμu ε hε ↦ ?_⟩⟩
  · rintro - ⟨t, ht, rfl⟩
    exact (h𝒜.measurable t ht).inter hS
  -- Approximate `u` on `S` through the restricted measure; `u \ S` is null.
  have hμu' : μ.restrict S u ≠ ∞ := ne_top_of_le_ne_top hμu (Measure.restrict_apply_le _ _)
  obtain ⟨t, ht, hut⟩ := h𝒜.approx u hu hμu' ε hε
  have htm := h𝒜.measurable t ht
  have hnull : μ (u \ S) = 0 :=
    hcompl _ (sdiff_subset_compl u S) (hu.diff hS)
      (ne_top_of_le_ne_top hμu (measure_mono sdiff_subset))
  refine ⟨t ∩ S, ⟨t, ht, rfl⟩, ?_⟩
  rw [Measure.restrict_apply (hu.symmDiff htm)] at hut
  refine (measure_mono fun x hx ↦ ?_).trans_lt
    ((measure_union_le ((u ∆ t) ∩ S) (u \ S)).trans_lt (by rwa [hnull, add_zero]))
  rcases mem_symmDiff.1 hx with ⟨hxu, hxtS⟩ | ⟨⟨hxt, hxS⟩, hxu⟩
  · by_cases hxS : x ∈ S
    · exact Or.inl ⟨mem_symmDiff.2 (Or.inl ⟨hxu, fun hxt ↦ hxtS ⟨hxt, hxS⟩⟩), hxS⟩
    · exact Or.inr ⟨hxu, hxS⟩
  · exact Or.inl ⟨mem_symmDiff.2 (Or.inr ⟨hxt, hxu⟩), hxS⟩

/-- **Decomposition of a separable measure.** A measure is separable exactly when some measurable
set `S` carries a σ-finite separable restriction while its complement is purely infinite: every
measurable subset of `Sᶜ` has measure zero or infinity. In the forward direction `S` may be
chosen as the union of a countable family of sets of finite measure that generates the measurable
subsets of `S` modulo null sets (`TauCeti.exists_countable_measureDense_sUnion`). -/
theorem isSeparable_iff_exists_sigmaFinite_restrict :
    IsSeparable μ ↔ ∃ S, MeasurableSet S ∧ SigmaFinite (μ.restrict S) ∧
      IsSeparable (μ.restrict S) ∧ ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0 := by
  constructor
  · intro _
    obtain ⟨𝒜, h𝒜c, h𝒜, h𝒜fin, hcompl, -⟩ := exists_countable_measureDense_sUnion (μ := μ)
    have hS : MeasurableSet (⋃₀ 𝒜) := .sUnion h𝒜c h𝒜.measurable
    refine ⟨⋃₀ 𝒜, hS, ?_, IsSeparable.mk ⟨𝒜, h𝒜c, h𝒜.measurable, fun u hu hμu ε hε ↦ ?_⟩, hcompl⟩
    · -- The family `𝒜` together with the null set `(⋃₀ 𝒜)ᶜ` covers the space.
      refine Measure.sigmaFinite_of_countable (h𝒜c.insert (⋃₀ 𝒜)ᶜ) (fun t ht ↦ ?_) (by simp)
      rcases ht with rfl | ht
      · simp [Measure.restrict_apply hS.compl]
      · exact (Measure.restrict_apply_le _ _).trans_lt (h𝒜fin t ht).lt_top
    · rw [Measure.restrict_apply hu] at hμu
      obtain ⟨t, ht, hut⟩ := h𝒜.approx _ (hu.inter hS) hμu ε hε
      refine ⟨t, ht, ?_⟩
      rw [Measure.restrict_apply (hu.symmDiff (h𝒜.measurable t ht))]
      refine (measure_mono (s := (u ∆ t) ∩ ⋃₀ 𝒜) fun x hx ↦ ?_).trans_lt hut
      obtain ⟨hx, hxS⟩ := hx
      rcases mem_symmDiff.1 hx with ⟨hxu, hxt⟩ | ⟨hxt, hxu⟩
      exacts [mem_symmDiff.2 (Or.inl ⟨⟨hxu, hxS⟩, hxt⟩),
        mem_symmDiff.2 (Or.inr ⟨hxt, fun h ↦ hxu h.1⟩)]
  · rintro ⟨S, hS, -, hsep, hcompl⟩
    exact isSeparable_of_isSeparable_restrict hS hcompl

end Decomposition

section Restriction

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- For `1 ≤ p < ∞`, an `Lᵖ` function vanishes almost everywhere off a measurable set `S` whose
complement has no measurable subset of finite positive measure. -/
private theorem ae_eq_zero_of_notMem (hp : p ≠ ∞) [Fact (1 ≤ p)] {S : Set α}
    (hS : MeasurableSet S) (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0)
    (f : Lp E p μ) : ∀ᵐ x ∂μ, x ∉ S → f x = 0 :=
  (ae_restrict_iff' hS.compl).1
    (ae_restrict_eq_zero_of_memLp (zero_lt_one.trans_le Fact.out).ne' hp (Lp.memLp f) hS.compl hS₀)

/-- Under the hypotheses of `TauCeti.restrictLpEquivₗᵢ`, extension by zero from `S` onto the whole
space is surjective, since every `Lᵖ` function vanishes off `S`. -/
private theorem surjective_castLpₗᵢ_extendByZeroLpₗᵢ [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set α}
    (hS : MeasurableSet S) (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) :
    Function.Surjective
      ((castLpₗᵢ (E := E) (p := p) (𝕜 := 𝕜) Measure.restrict_univ).toLinearIsometry.comp
      (extendByZeroLpₗᵢ 𝕜 μ hS.nullMeasurableSet (subset_univ S))) := fun f ↦
  ⟨LpToLpRestrictCLM α E 𝕜 μ p S f,
    castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 hS.nullMeasurableSet
      (ae_eq_zero_of_notMem hp hS hS₀ f)⟩

/-- **Restriction to the carrier of a measure.** For `1 ≤ p < ∞`, if the complement of a
measurable set `S` contains no measurable set of finite positive measure, then restriction to `S`
is a linear isometric equivalence `Lᵖ(μ; E) ≃ Lᵖ(μ|S; E)`, with extension by zero as inverse.
For a separable measure such a set is provided by
`TauCeti.isSeparable_iff_exists_sigmaFinite_restrict`. -/
def restrictLpEquivₗᵢ [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set α} (hS : MeasurableSet S)
    (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) :
    Lp E p μ ≃ₗᵢ[𝕜] Lp E p (μ.restrict S) :=
  (LinearIsometryEquiv.ofSurjective
    ((castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ).toLinearIsometry.comp
      (extendByZeroLpₗᵢ 𝕜 μ hS.nullMeasurableSet (subset_univ S)))
    (surjective_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hp hS hS₀)).symm

/-- The equivalence `TauCeti.restrictLpEquivₗᵢ` is the restriction map `LpToLpRestrictCLM`. -/
theorem restrictLpEquivₗᵢ_apply [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set α} (hS : MeasurableSet S)
    (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) (f : Lp E p μ) :
    restrictLpEquivₗᵢ (E := E) 𝕜 hp hS hS₀ f = LpToLpRestrictCLM α E 𝕜 μ p S f := by
  rw [restrictLpEquivₗᵢ, LinearIsometryEquiv.symm_apply_eq]
  exact (castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM_of_ae_compl_eq_zero 𝕜 hS.nullMeasurableSet
    (ae_eq_zero_of_notMem hp hS hS₀ f)).symm

/-- The restriction of `f` agrees with `f` almost everywhere on `S`. -/
theorem coeFn_restrictLpEquivₗᵢ [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set α} (hS : MeasurableSet S)
    (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0) (f : Lp E p μ) :
    restrictLpEquivₗᵢ (E := E) 𝕜 hp hS hS₀ f =ᵐ[μ.restrict S] f := by
  rw [restrictLpEquivₗᵢ_apply]
  exact LpToLpRestrictCLM_coeFn 𝕜 S f

/-- The inverse of `TauCeti.restrictLpEquivₗᵢ` is extension by zero. -/
theorem coeFn_restrictLpEquivₗᵢ_symm [Fact (1 ≤ p)] (hp : p ≠ ∞) {S : Set α}
    (hS : MeasurableSet S) (hS₀ : ∀ t ⊆ Sᶜ, MeasurableSet t → μ t ≠ ∞ → μ t = 0)
    (g : Lp E p (μ.restrict S)) :
    (restrictLpEquivₗᵢ (E := E) 𝕜 hp hS hS₀).symm g =ᵐ[μ] S.indicator g := by
  rw [restrictLpEquivₗᵢ, LinearIsometryEquiv.symm_symm]
  exact coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 hS.nullMeasurableSet g

end Restriction

end TauCeti
