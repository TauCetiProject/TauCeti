/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Invariant functions and fundamental domains

Let a countable group `G` act on a measure space, preserving the measure, with a fundamental
domain `s`. A function on `s` is the restriction of an invariant function on the whole space, up to
a null set, and properties of an invariant function that hold almost everywhere on `s` hold almost
everywhere. In particular a function that is only almost everywhere invariant agrees almost
everywhere with an invariant one, so its integral over a fundamental domain does not depend on the
domain.

If a set `K` meets every orbit in at most `N` group elements, then the integral over `K` of an
invariant function `f ≥ 0` is at most `N ∫ₛ f`. For a discrete subgroup acting by left
multiplication every compact set has this property (`Subgroup.exists_forall_encard_smul_mem_le`), so
the `Lᵖ` seminorms of invariant functions over compact sets are bounded by their `Lᵖ` seminorms over
a fundamental domain, which may be unbounded, and invariant functions that are in `Lᵖ` over a
fundamental domain are locally in `Lᵖ`.

## Main results

* `MeasureTheory.IsFundamentalDomain.exists_invariant_ae_eq_restrict`: extension of a function from
  a fundamental domain to an invariant function.
* `MeasureTheory.IsFundamentalDomain.exists_invariant_ae_eq`: an almost everywhere invariant
  function has an invariant representative.
* `MeasureTheory.IsFundamentalDomain.setAverage_eq`: the average of an invariant function over a
  fundamental domain does not depend on the domain.
* `MeasureTheory.IsFundamentalDomain.setLIntegral_le_mul_of_encard_le`: the bound of the integral
  over `K` by the integral over a fundamental domain, and
  `MeasureTheory.IsFundamentalDomain.eLpNorm_restrict_le_of_encard_le` for `Lᵖ` seminorms.
* `MeasureTheory.IsFundamentalDomain.tendsto_setLIntegral_zero_of_encard_le`: if the integrals of
  invariant functions over a fundamental domain tend to `0`, so do their integrals over `K`.
* `MeasureTheory.IsFundamentalDomain.exists_eLpNorm_restrict_le`: for a discrete subgroup, the
  bound of `Lᵠ` seminorms over a compact set by the `Lᵖ` seminorm over a fundamental domain,
  `q ≤ p`.
* `MeasureTheory.IsFundamentalDomain.memLpLoc`: for a discrete subgroup, an invariant function that
  is in `Lᵖ` over a fundamental domain is locally in `Lᵖ`.
-/

public section

open MeasureTheory Measure Set Filter TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace MeasureTheory.IsFundamentalDomain

variable {G α β : Type*} [Group G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
  {s t : Set α}

/-- A function on a commutative group is almost everywhere invariant under the action of a subgroup
exactly when it is almost everywhere periodic under each of its elements. -/
@[to_additive /-- A function on a commutative additive group is almost everywhere invariant under
the action of a subgroup exactly when it is almost everywhere periodic under each of its
elements. -/]
theorem _root_.Subgroup.forall_smul_ae_eq_iff {H : Type*} [CommGroup H] [MeasurableSpace H]
    (Γ : Subgroup H) {ν : Measure H} {f : H → β} :
    (∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[ν] f) ↔ ∀ g ∈ Γ, (fun x ↦ f (x * g)) =ᵐ[ν] f :=
  Subtype.forall.trans <| forall₂_congr fun g _ ↦ by
    simp only [Subgroup.mk_smul, smul_eq_mul, mul_comm g]

section Countable

variable [Countable G]

/-- A function on a fundamental domain extends, up to a null set, to an invariant function on the
whole space. -/
@[to_additive /-- A function on a fundamental domain extends, up to a null set, to an invariant
function on the whole space. -/]
theorem exists_invariant_ae_eq_restrict (hs : IsFundamentalDomain G s μ) (f : α → β) :
    ∃ f' : α → β, (∀ (g : G) (x : α), f' (g • x) = f' x) ∧ f' =ᵐ[μ.restrict s] f := by
  classical
  -- Choose a point in each orbit, inside `s` whenever the orbit meets `s`.
  have hc (q : MulAction.orbitRel.Quotient G α) :
      ∃ y : α, Quotient.mk'' y = q ∧ ((∃ z ∈ s, Quotient.mk'' z = q) → y ∈ s) := by
    by_cases h : ∃ z ∈ s, Quotient.mk'' z = q
    · obtain ⟨z, hz, hq⟩ := h
      exact ⟨z, hq, fun _ ↦ hz⟩
    · exact ⟨q.out, Quotient.out_eq' q, fun h' ↦ (h h').elim⟩
  choose c hcq hcs using hc
  refine ⟨fun x ↦ f (c (Quotient.mk'' x)), fun g x ↦ ?_, ?_⟩
  · exact congrArg (fun q ↦ f (c q)) (Quotient.sound' ⟨g, rfl⟩)
  · -- Almost every point of `s` is the only point of its orbit in `s`.
    have hdisj : ∀ᵐ x ∂μ, ∀ g : G, g ≠ 1 → ¬(x ∈ g • s ∧ x ∈ s) :=
      ae_all_iff.2 fun g ↦ by
        by_cases hg : g = 1
        · simp [hg]
        · have h0 := hs.aedisjoint hg
          simp only [Function.onFun, one_smul] at h0
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _ using hx
    refine (ae_restrict_iff'₀ hs.nullMeasurableSet).2 (hdisj.mono fun x hx hxs ↦ congrArg f ?_)
    obtain ⟨g, hg⟩ : ∃ g : G, g • x = c (Quotient.mk'' x) := Quotient.exact' (hcq _)
    have hmem : g • x ∈ s := hg ▸ hcs _ ⟨x, hxs, rfl⟩
    have hg1 : g⁻¹ = 1 := by
      by_contra hne
      exact hx g⁻¹ hne ⟨mem_smul_set_iff_inv_smul_mem.2 (by rwa [inv_inv]), hxs⟩
    rw [← hg, inv_eq_one.1 hg1, one_smul]

end Countable

section Invariant

variable [Countable G] [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ]

/-- An invariant property that holds almost everywhere on a fundamental domain holds almost
everywhere. -/
@[to_additive /-- An invariant property that holds almost everywhere on a fundamental domain holds
almost everywhere. -/]
theorem ae_of_ae_restrict (hs : IsFundamentalDomain G s μ) {p : α → Prop}
    (hp : ∀ (g : G) (x : α), p (g • x) ↔ p x) (h : ∀ᵐ x ∂μ.restrict s, p x) : ∀ᵐ x ∂μ, p x := by
  refine hs.measure_zero_of_invariant {x | ¬p x} (fun g ↦ ?_) ?_
  · ext x
    rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, hp]
  · rwa [← Measure.restrict_apply₀' hs.nullMeasurableSet]

/-- Almost everywhere invariant functions that agree almost everywhere on a fundamental domain agree
almost everywhere. -/
@[to_additive /-- Almost everywhere invariant functions that agree almost everywhere on a
fundamental domain agree almost everywhere. -/]
theorem ae_eq_of_ae_eq_restrict (hs : IsFundamentalDomain G s μ) {f f' : α → β}
    (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) (hf' : ∀ g : G, (fun x ↦ f' (g • x)) =ᵐ[μ] f')
    (h : f =ᵐ[μ.restrict s] f') : f =ᵐ[μ] f' := by
  have hall (g : G) : ∀ᵐ x ∂μ, g • x ∈ s → f (g • x) = f' (g • x) :=
    (measurePreserving_smul g μ).quasiMeasurePreserving.ae
      ((ae_restrict_iff'₀ hs.nullMeasurableSet).1 h)
  filter_upwards [hs.ae_covers, ae_all_iff.2 hall, ae_all_iff.2 hf, ae_all_iff.2 hf']
    with x ⟨g, hg⟩ h₁ h₂ h₃
  rw [← h₂ g, ← h₃ g, h₁ g hg]

/-- An almost everywhere invariant function agrees almost everywhere with an invariant function. -/
@[to_additive /-- An almost everywhere invariant function agrees almost everywhere with an invariant
function. -/]
theorem exists_invariant_ae_eq (hs : IsFundamentalDomain G s μ) {f : α → β}
    (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) :
    ∃ f' : α → β, (∀ (g : G) (x : α), f' (g • x) = f' x) ∧ f' =ᵐ[μ] f := by
  obtain ⟨f', hinv, hf'⟩ := hs.exists_invariant_ae_eq_restrict f
  exact ⟨f', hinv, hs.ae_eq_of_ae_eq_restrict (fun g ↦ .of_forall (hinv g)) hf hf'⟩

/-- An invariant function that is almost everywhere strongly measurable on a fundamental domain is
almost everywhere strongly measurable. -/
@[to_additive /-- An invariant function that is almost everywhere strongly measurable on a
fundamental domain is almost everywhere strongly measurable. -/]
theorem aestronglyMeasurable_of_restrict [TopologicalSpace β] [PseudoMetrizableSpace β]
    (hs : IsFundamentalDomain G s μ) {f : α → β} (hf : ∀ (g : G) (x : α), f (g • x) = f x)
    (hfs : AEStronglyMeasurable f (μ.restrict s)) : AEStronglyMeasurable f μ := by
  rw [← hs.sum_restrict, aestronglyMeasurable_sum_measure_iff]
  intro g
  have hg := (measurePreserving_smul g⁻¹ μ).restrict_preimage_emb
    (measurableEmbedding_const_smul g⁻¹) s
  rw [preimage_smul_inv] at hg
  simpa only [Function.comp_def, hf] using hfs.comp_measurePreserving hg

/-- The integral of an almost everywhere invariant function over a fundamental domain does not
depend on the domain. -/
@[to_additive /-- The integral of an almost everywhere invariant function over a fundamental domain
does not depend on the domain. -/]
theorem setLIntegral_eq_of_ae (hs : IsFundamentalDomain G s μ) (ht : IsFundamentalDomain G t μ)
    {f : α → ℝ≥0∞} (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x in t, f x ∂μ := by
  obtain ⟨f', hinv, hf'⟩ := hs.exists_invariant_ae_eq hf
  rw [← lintegral_congr_ae (ae_restrict_of_ae hf'), ← lintegral_congr_ae (ae_restrict_of_ae hf'),
    hs.setLIntegral_eq ht f' hinv]

/-- The Bochner integral of an almost everywhere invariant function over a fundamental domain does
not depend on the domain. -/
@[to_additive /-- The Bochner integral of an almost everywhere invariant function over a fundamental
domain does not depend on the domain. -/]
theorem setIntegral_eq_of_ae [NormedAddCommGroup β] [NormedSpace ℝ β]
    (hs : IsFundamentalDomain G s μ) (ht : IsFundamentalDomain G t μ) {f : α → β}
    (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) : ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  obtain ⟨f', hinv, hf'⟩ := hs.exists_invariant_ae_eq hf
  rw [← integral_congr_ae (ae_restrict_of_ae hf'), ← integral_congr_ae (ae_restrict_of_ae hf'),
    hs.setIntegral_eq ht hinv]

/-- The average of an invariant function over a fundamental domain does not depend on the
domain. -/
@[to_additive /-- The average of an invariant function over a fundamental domain does not depend on
the domain. -/]
protected theorem setAverage_eq [NormedAddCommGroup β] [NormedSpace ℝ β]
    (hs : IsFundamentalDomain G s μ) (ht : IsFundamentalDomain G t μ) {f : α → β}
    (hf : ∀ (g : G) (x : α), f (g • x) = f x) : ⨍ x in s, f x ∂μ = ⨍ x in t, f x ∂μ := by
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, hs.setIntegral_eq ht hf,
    measureReal_def, measureReal_def, hs.measure_eq ht]

/-- If at most `N` elements of the group move any given point into `K`, the integral over `K` of an
almost everywhere invariant function is at most `N` times its integral over a fundamental domain. -/
@[to_additive /-- If at most `N` elements of the group move any given point into `K`, the integral
over `K` of an almost everywhere invariant function is at most `N` times its integral over a
fundamental domain. -/]
theorem setLIntegral_le_mul_of_encard_le (hs : IsFundamentalDomain G s μ) {f : α → ℝ≥0∞}
    (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) (hfm : AEMeasurable f μ) {K : Set α}
    (hK : MeasurableSet K) {N : ℕ} (hN : ∀ x : α, {g : G | g • x ∈ K}.encard ≤ N) :
    ∫⁻ x in K, f x ∂μ ≤ N * ∫⁻ x in s, f x ∂μ := by
  have hm (g : G) : MeasurableSet (g • K) := hK.const_smul g
  calc ∫⁻ x in K, f x ∂μ = ∑' g : G, ∫⁻ x in g • K ∩ s, f (g⁻¹ • x) ∂μ :=
        hs.setLIntegral_eq_tsum' f K
    _ = ∑' g : G, ∫⁻ x in s, (g • K).indicator f x ∂μ := tsum_congr fun g ↦ by
        rw [lintegral_indicator (hm g), Measure.restrict_restrict (hm g)]
        exact lintegral_congr_ae (ae_restrict_of_ae (hf g⁻¹))
    _ = ∫⁻ x in s, ∑' g : G, (g • K).indicator f x ∂μ :=
        (lintegral_tsum fun g ↦ (hfm.indicator (hm g)).restrict).symm
    _ ≤ ∫⁻ x in s, N * f x ∂μ := lintegral_mono fun x ↦ by
        have hset : {g : G | x ∈ g • K} = Inv.inv ⁻¹' {g : G | g • x ∈ K} :=
          ext fun g ↦ mem_smul_set_iff_inv_smul_mem
        calc ∑' g : G, (g • K).indicator f x
            = ∑' g : G, {g : G | x ∈ g • K}.indicator (fun _ ↦ f x) g := by
              simp only [indicator, mem_ofPred_eq]
          _ = {g : G | x ∈ g • K}.encard * f x := by
              rw [← tsum_subtype, ENNReal.tsum_const, ENat.card_coe_set_eq]
          _ ≤ N * f x := by
              gcongr
              rw [hset, encard_preimage_of_injective_subset_range inv_injective (by simp)]
              exact_mod_cast hN x
    _ = N * ∫⁻ x in s, f x ∂μ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)

/-- Let at most `N` elements of the group move any given point into `K`. If the integrals of almost
everywhere invariant functions over a fundamental domain tend to `0`, then so do their integrals
over `K`. -/
@[to_additive /-- Let at most `N` elements of the group move any given point into `K`. If the
integrals of almost everywhere invariant functions over a fundamental domain tend to `0`, then so do
their integrals over `K`. -/]
theorem tendsto_setLIntegral_zero_of_encard_le (hs : IsFundamentalDomain G s μ) {ι : Type*}
    {l : Filter ι} {F : ι → α → ℝ≥0∞} (hF : ∀ i, ∀ g : G, (fun x ↦ F i (g • x)) =ᵐ[μ] F i)
    (hFm : ∀ i, AEMeasurable (F i) μ) {K : Set α} (hK : MeasurableSet K) {N : ℕ}
    (hN : ∀ x : α, {g : G | g • x ∈ K}.encard ≤ N)
    (h : Tendsto (fun i ↦ ∫⁻ x in s, F i x ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x in K, F i x ∂μ) l (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top N))
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ hs.setLIntegral_le_mul_of_encard_le (hF i) (hFm i) hK hN

/-- If at most `N` elements of the group move any given point into `K`, the `Lᵖ` seminorm over `K`
of an almost everywhere invariant function is at most `N ^ (1 / p)` times its `Lᵖ` seminorm over a
fundamental domain. -/
@[to_additive /-- If at most `N` elements of the group move any given point into `K`, the `Lᵖ`
seminorm over `K` of an almost everywhere invariant function is at most `N ^ (1 / p)` times its `Lᵖ`
seminorm over a fundamental domain. -/]
theorem eLpNorm_restrict_le_of_encard_le [NormedAddCommGroup β] (hs : IsFundamentalDomain G s μ)
    {f : α → β} (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) (hfm : AEStronglyMeasurable f μ)
    {K : Set α} (hK : MeasurableSet K) {N : ℕ} (hN : ∀ x : α, {g : G | g • x ∈ K}.encard ≤ N)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p (μ.restrict K) ≤ (N : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm f p (μ.restrict s) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfm.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfm.restrict, ← ENNReal.mul_rpow_of_nonneg _ _
      (by positivity)]
  gcongr
  exact hs.setLIntegral_le_mul_of_encard_le
    (fun g ↦ (hf g).fun_comp fun y ↦ ‖y‖ₑ ^ p.toReal) (hfm.eNorm.pow_const _) hK hN

end Invariant

section Discrete

variable {T E : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [SigmaCompactSpace T]
  [T2Space T] [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [μ.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E] {Γ : Subgroup T} [DiscreteTopology Γ]
  {s : Set T}

/-- For a fundamental domain of a discrete subgroup, the `Lᵠ` seminorm of an almost everywhere
invariant function over a compact set is bounded by its `Lᵖ` seminorm over the fundamental domain,
for `q ≤ p < ∞`, with a constant that does not depend on the function. -/
@[to_additive /-- For a fundamental domain of a discrete subgroup, the `Lᵠ` seminorm of an almost
everywhere invariant function over a compact set is bounded by its `Lᵖ` seminorm over the
fundamental domain, for `q ≤ p < ∞`, with a constant that does not depend on the function. -/]
theorem exists_eLpNorm_restrict_le (hs : IsFundamentalDomain Γ s μ) {K : Set T} (hK : IsCompact K)
    {p q : ℝ≥0∞} (hqp : q ≤ p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : T → E, AEStronglyMeasurable f μ →
      (∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) →
      eLpNorm f q (μ.restrict K) ≤ C * eLpNorm f p (μ.restrict s) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, ENNReal.zero_ne_top, fun f hf _ ↦ by simp [eLpNorm_exponent_zero hf.restrict]⟩
  have : Countable Γ := Γ.countable_of_discreteTopology
  have hp0 : p ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hqp).ne'
  obtain ⟨N, hN⟩ := Γ.exists_forall_encard_smul_mem_le hK
  have hexp : 0 ≤ 1 / q.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hp hqp))
      (ENNReal.toReal_mono hp hqp))
  refine ⟨(N : ℝ≥0∞) ^ (1 / p.toReal) * μ K ^ (1 / q.toReal - 1 / p.toReal),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top N))
      (ENNReal.rpow_ne_top_of_nonneg hexp hK.measure_lt_top.ne), fun f hf hper ↦ ?_⟩
  calc eLpNorm f q (μ.restrict K)
      ≤ eLpNorm f p (μ.restrict K) * μ K ^ (1 / q.toReal - 1 / p.toReal) := by
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hf.restrict
    _ ≤ ((N : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm f p (μ.restrict s)) *
          μ K ^ (1 / q.toReal - 1 / p.toReal) := by
        gcongr
        exact hs.eLpNorm_restrict_le_of_encard_le hper hf hK.measurableSet hN hp0 hp
    _ = _ := by ring

/-- For a fundamental domain of a discrete subgroup, an almost everywhere invariant function that
is in `Lᵖ` over the fundamental domain, `0 < p < ∞`, is locally in `Lᵖ`. -/
@[to_additive /-- For a fundamental domain of a discrete subgroup, an almost everywhere invariant
function that is in `Lᵖ` over the fundamental domain, `0 < p < ∞`, is locally in `Lᵖ`. -/]
theorem memLpLoc (hs : IsFundamentalDomain Γ s μ) {f : T → E} (hf : AEStronglyMeasurable f μ)
    (hper : ∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (h : MemLp f p (μ.restrict s)) : TauCeti.MemLpLoc p univ f μ := by
  refine TauCeti.memLpLoc_iff.2 fun K _ hK ↦ (memLp_iff_eLpNorm_of_ne_zero hp0).2 ?_
  obtain ⟨C, hC, hle⟩ := hs.exists_eLpNorm_restrict_le (E := E) hK le_rfl hp
  exact (hle f hf hper).trans_lt (ENNReal.mul_lt_top hC.lt_top h.eLpNorm_lt_top)

end Discrete

end MeasureTheory.IsFundamentalDomain
