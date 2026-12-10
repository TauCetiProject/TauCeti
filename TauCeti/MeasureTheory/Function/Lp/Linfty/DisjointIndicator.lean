/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Function.Lp.VanishingOn
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Data.Set.Pairwise
import TauCeti.MeasureTheory.Function.Lp.Linfty.Dimension
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Bounded sequences as disjoint step functions in `L∞`

A bounded sequence with values in a normed space defines a bounded Bochner function by placing
its coordinates on countably many pairwise disjoint measurable sets and using zero elsewhere.
If every set has positive measure, this gives the linear isometry
`TauCeti.linftyDisjointIndicatorₗᵢ` from `ℓ∞` into native `L∞`. The sets may have infinite
measure, and the fibre need not be complete. The series defining the function has at most one
nonzero term at each point; its finite partial sums need not converge in the `L∞` norm.

For cells on which the measure is σ-finite, for instance cells of finite measure, the image
belongs to `TauCeti.linftySigma`, the endpoint with σ-finite support. This provides disjoint
sequence-space copies at the infinite exponent, where summation in the norm of `Lᵖ` cannot be
used to construct the embedding. Such copies transfer obstructions for operators with
sequence-space fibres to Bochner fibres.

The pointwise summation formulas use `Pairwise.hasSum_indicator_apply` and
`Pairwise.tsum_indicator_apply_of_mem`.

Such cells exist whenever the space is infinite-dimensional. The scalar space `L∞(μ)` is
infinite-dimensional exactly when `μ` carries a sequence of pairwise disjoint measurable sets of
positive measure (`TauCeti.not_finiteDimensional_Lp_top_iff_exists_pairwise_disjoint`). Remove one
such set at a time from a measurable set `u` off which the vanishing classes still form an
infinite-dimensional space. If no measurable set split `u` into two parts of positive measure,
every class vanishing off `u` would be almost everywhere constant on `u`
(`MeasureTheory.AEStronglyMeasurable.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem`), hence a
multiple of the indicator of `u`. So some split exists, and the classes living on one of its two
parts still form an infinite-dimensional space. Unlike for finite exponents, the sets may have
infinite measure, and Mathlib's `MeasureTheory.Measure.IsAtom` does not detect the splits: for a
measure taking only the values `0` and `∞`, every set of positive measure is an atom.

Consequently `ℓ∞(ι; E)` embeds isometrically into `L∞(μ; E)` for countable `ι` whenever scalar
`L∞(μ)` is infinite-dimensional. When `TauCeti.linftySigma 𝕜 𝕜 μ` is infinite-dimensional, the
sets can be chosen inside one σ-finite support, so the embedding lands in
`TauCeti.linftySigma 𝕜 E μ`.

## Main results

* `TauCeti.linftyDisjointIndicatorₗᵢ`: the isometry `ℓ∞(ι; E) → L∞(μ; E)` attached to disjoint
  sets of positive measure, with image in `TauCeti.linftySigma` for σ-finite cells
  (`TauCeti.linftyDisjointIndicatorₗᵢ_mem_linftySigma`).
* `TauCeti.not_finiteDimensional_Lp_top_iff_exists_pairwise_disjoint`: infinite dimension of
  scalar `L∞(μ)` through disjoint sets of positive measure.
* `TauCeti.exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional`,
  `TauCeti.exists_linearIsometry_lp_top_linftySigma_of_not_finiteDimensional`: copies of `ℓ∞` in
  infinite-dimensional `L∞` spaces.
-/

public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace TauCeti

variable {α 𝕜 ι E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Countable ι]
  {s : ι → Set α}

omit [MeasurableSpace α] [Countable ι] in
private theorem norm_tsum_disjointIndicator_le (hd : Pairwise (Disjoint on s))
    (f : lp (fun _ : ι ↦ E) ∞) (x : α) :
    ‖∑' i, (s i).indicator (fun _ ↦ f i) x‖ ≤ ‖f‖ := by
  rcases hd.tsum_indicator_apply_mem (fun i _ ↦ f i) x with h | ⟨i, hi⟩
  · rw [h, norm_zero]
    exact norm_nonneg _
  · rw [← hi]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f i

private theorem linftyDisjointIndicator_memLp (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (f : lp (fun _ : ι ↦ E) ∞) :
    MemLp (fun x ↦ ∑' i, (s i).indicator (fun _ ↦ f i) x) ∞ μ :=
  memLp_top_of_bound
    (aestronglyMeasurable_of_ae_hasSum
      (fun i ↦ aestronglyMeasurable_const.indicator (hs i))
      (.of_forall fun x ↦ hd.hasSum_indicator_apply _ x)) ‖f‖
    (.of_forall (norm_tsum_disjointIndicator_le hd f))

variable (𝕜) in
/-- Place the coordinates of a bounded sequence on countably many disjoint measurable sets
of positive measure. This is a linear isometry into `L∞`, even if the cells have infinite
measure. -/
def linftyDisjointIndicatorₗᵢ (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Disjoint on s)) :
    lp (fun _ : ι ↦ E) ∞ →ₗᵢ[𝕜] Lp E ∞ μ where
  toFun f := (linftyDisjointIndicator_memLp hs hd f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact .of_forall fun x ↦ by
      simpa only [lp.coeFn_add, Pi.add_apply, indicator_add] using
        ((hd.hasSum_indicator_apply (fun i _ ↦ f i) x).add
          (hd.hasSum_indicator_apply (fun i _ ↦ g i) x)).tsum_eq
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact .of_forall fun x ↦ by
      simpa only [lp.coeFn_smul, Pi.smul_apply, indicator_smul] using
        ((hd.hasSum_indicator_apply (fun i _ ↦ f i) x).const_smul c).tsum_eq
  norm_map' f := by
    let F := (linftyDisjointIndicator_memLp (μ := μ) hs hd f).toLp _
    have hF := (linftyDisjointIndicator_memLp (μ := μ) hs hd f).coeFn_toLp
    apply le_antisymm
    · exact Lp.norm_le_of_ae_bound_top (f := F) (norm_nonneg f) (hF.mono fun x hx ↦
        (congrArg norm hx).trans_le (norm_tsum_disjointIndicator_le hd f x))
    · apply lp.norm_le_of_forall_le (norm_nonneg F)
      intro i
      obtain ⟨x, hx, hFx, hbound⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hμs i)
        (ae_restrict_of_ae (hF.and (Lp.ae_norm_le_norm_top F)))
      exact (congrArg norm (hFx.trans
        (hd.tsum_indicator_apply_of_mem (fun i _ ↦ f i) hx))).symm.trans_le hbound

/-- The embedding is represented by the pointwise sum of the disjoint indicators. -/
theorem coeFn_linftyDisjointIndicatorₗᵢ (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Disjoint on s))
    (f : lp (fun _ : ι ↦ E) ∞) :
    (linftyDisjointIndicatorₗᵢ 𝕜 hs hμs hd f : α → E) =ᵐ[μ]
      fun x ↦ ∑' i, (s i).indicator (fun _ ↦ f i) x :=
  (linftyDisjointIndicator_memLp hs hd f).coeFn_toLp

/-- On each cell the embedded function is almost everywhere its corresponding coordinate. -/
theorem linftyDisjointIndicatorₗᵢ_ae_eq_on (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Disjoint on s))
    (f : lp (fun _ : ι ↦ E) ∞) (i : ι) :
    ∀ᵐ x ∂μ.restrict (s i), linftyDisjointIndicatorₗᵢ 𝕜 hs hμs hd f x = f i := by
  filter_upwards [ae_restrict_of_ae (coeFn_linftyDisjointIndicatorₗᵢ
    (𝕜 := 𝕜) hs hμs hd f), ae_restrict_mem (hs i)] with x hx hxi
  exact hx.trans (hd.tsum_indicator_apply_of_mem (fun i _ ↦ f i) hxi)

/-- The embedded function vanishes almost everywhere outside the union of the cells. -/
theorem linftyDisjointIndicatorₗᵢ_ae_eq_zero_compl (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Disjoint on s))
    (f : lp (fun _ : ι ↦ E) ∞) :
    ∀ᵐ x ∂μ, x ∉ ⋃ i, s i → linftyDisjointIndicatorₗᵢ 𝕜 hs hμs hd f x = 0 := by
  filter_upwards [coeFn_linftyDisjointIndicatorₗᵢ (𝕜 := 𝕜) hs hμs hd f] with x hx hxs
  exact hx.trans ((tsum_congr fun i ↦
    indicator_of_notMem (fun hi ↦ hxs (mem_iUnion.2 ⟨i, hi⟩)) _).trans (tsum_zero))

/-- Cells on which the measure is σ-finite place the image in the endpoint with σ-finite
support. -/
theorem linftyDisjointIndicatorₗᵢ_mem_linftySigma (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Disjoint on s))
    [∀ i, SigmaFinite (μ.restrict (s i))] (f : lp (fun _ : ι ↦ E) ∞) :
    linftyDisjointIndicatorₗᵢ 𝕜 hs hμs hd f ∈ linftySigma 𝕜 E μ := by
  exact mem_linftySigma_iff_exists_sigmaFinite.2
    ⟨⋃ i, s i, MeasurableSet.iUnion hs, inferInstance,
      linftyDisjointIndicatorₗᵢ_ae_eq_zero_compl hs hμs hd f⟩

section InfiniteDimensional

/-- If no measurable subset splits `u` into two parts of positive measure, the scalar `L∞`
classes vanishing off `u` are the multiples of the class of its indicator. The set `u` may have
infinite measure. -/
private theorem finiteDimensional_vanishingOn_compl_top {u : Set α} (hu : MeasurableSet u)
    (h : ∀ b ⊆ u, MeasurableSet b → μ b = 0 ∨ μ (u \ b) = 0) :
    FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 ∞ μ uᶜ) := by
  have hone : MemLp (u.indicator fun _ ↦ (1 : 𝕜)) ∞ μ :=
    memLp_top_of_bound (aestronglyMeasurable_const.indicator hu) 1
      (.of_forall fun x ↦ (norm_indicator_le_norm_self _ x).trans norm_one.le)
  -- The restriction of `μ` to `u` splits no measurable set.
  have hsplit (b : Set α) (hb : MeasurableSet b) :
      (∀ᵐ x ∂μ.restrict u, x ∈ b) ∨ ∀ᵐ x ∂μ.restrict u, x ∉ b := by
    rcases h (u ∩ b) inter_subset_left (hu.inter hb) with h₀ | h₀
    · refine .inr ((ae_restrict_iff' hu).2 ?_)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₀] with x hx hxu hxb
      exact hx ⟨hxu, hxb⟩
    · refine .inl ((ae_restrict_iff' hu).2 ?_)
      rw [sdiff_self_inter] at h₀
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₀] with x hx hxu
      by_contra hxb
      exact hx ⟨hxu, hxb⟩
  refine Submodule.finiteDimensional_of_le (S₂ := 𝕜 ∙ hone.toLp _) fun g hg ↦ ?_
  -- On `u` the class `g` is almost everywhere a constant `c`, and off `u` it vanishes.
  obtain ⟨c, hc⟩ :=
    (Lp.aestronglyMeasurable g).restrict.exists_ae_eq_const_of_forall_ae_mem_or_ae_notMem hsplit
  refine Submodule.mem_span_singleton.2 ⟨c, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_smul c (hone.toLp _), hone.coeFn_toLp,
    Lp.mem_vanishingOn_iff.1 hg, (ae_restrict_iff' hu).1 hc] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply, h₂]
  by_cases hx : x ∈ u
  · rw [indicator_of_mem hx, smul_eq_mul, mul_one, h₄ hx]
  · rw [indicator_of_notMem hx, smul_zero, h₃ hx]

/-- One step of the construction: inside a measurable set `u` off which the vanishing scalar `L∞`
classes form an infinite-dimensional space, there is a set of positive measure whose removal from
`u` keeps that space infinite-dimensional. -/
private theorem exists_subset_not_finiteDimensional_vanishingOn_compl_diff_top {u : Set α}
    (hu : MeasurableSet u) (h : ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 ∞ μ uᶜ)) :
    ∃ s ⊆ u, MeasurableSet s ∧ μ s ≠ 0 ∧
      ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 ∞ μ (u \ s)ᶜ) := by
  obtain ⟨b, hbu, hb, hb₀, hub₀⟩ : ∃ b ⊆ u, MeasurableSet b ∧ μ b ≠ 0 ∧ μ (u \ b) ≠ 0 := by
    by_contra! hall
    exact h (finiteDimensional_vanishingOn_compl_top hu fun b hbu hb ↦
      or_iff_not_imp_left.2 (hall b hbu hb))
  rcases Lp.not_finite_vanishingOn_compl_diff_or_inter hb.nullMeasurableSet h with hdiff | hinter
  · exact ⟨b, hbu, hb, hb₀, hdiff⟩
  · rw [inter_eq_right.2 hbu] at hinter
    exact ⟨u \ b, sdiff_subset, hu.diff hb, hub₀, by rwa [sdiff_sdiff_cancel_left hbu]⟩

/-- **Infinite-dimensional `L∞` spaces.** The scalar space `L∞(μ)` is infinite-dimensional exactly
when `μ` carries a sequence of pairwise disjoint measurable sets of positive measure. The sets may
have infinite measure. -/
theorem not_finiteDimensional_Lp_top_iff_exists_pairwise_disjoint :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 ∞ μ) ↔ ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧
      (∀ n, μ (s n) ≠ 0) ∧ Pairwise (Disjoint on s) := by
  constructor
  · intro h
    obtain ⟨s, -, hs, hd⟩ := Set.exists_pairwise_disjoint_of_forall_exists_diff
      (P := fun u ↦ MeasurableSet u ∧ ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 ∞ μ uᶜ))
      (Q := fun s ↦ MeasurableSet s ∧ μ s ≠ 0) (u := univ)
      ⟨MeasurableSet.univ, by
        rw [compl_univ, Lp.vanishingOn_empty]
        exact fun _ ↦ h (Module.Finite.equiv Submodule.topEquiv)⟩
      fun u ⟨hu, hV⟩ ↦
        let ⟨s, hsu, hs, hs₀, hsV⟩ :=
          exists_subset_not_finiteDimensional_vanishingOn_compl_diff_top hu hV
        ⟨s, hsu, ⟨hs, hs₀⟩, hu.diff hs, hsV⟩
    exact ⟨s, fun n ↦ (hs n).1, fun n ↦ (hs n).2, hd⟩
  · rintro ⟨s, hs, hs₀, hd⟩ _
    -- The unit sequences of `ℓ∞` are linearly independent, and they embed into `L∞` along the
    -- disjoint sets.
    exact Module.Finite.not_linearIndependent_of_infinite _
      ((lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := ∞)).map'
        (linftyDisjointIndicatorₗᵢ 𝕜 (μ := μ) hs hs₀ hd).toLinearMap
        (LinearMap.ker_eq_bot.2 (LinearIsometry.injective _)))

variable (E ι)

/-- **Bounded sequences in an infinite-dimensional `L∞`.** If the scalar space `L∞(μ)` is
infinite-dimensional, then for every countable index type `ι` the sequence space `ℓ∞(ι; E)`
embeds isometrically into `L∞(μ; E)`, along pairwise disjoint sets of positive measure. -/
theorem exists_linearIsometry_lp_top_Lp_top_of_not_finiteDimensional
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 ∞ μ)) :
    Nonempty (lp (fun _ : ι ↦ E) ∞ →ₗᵢ[𝕜] Lp E ∞ μ) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨s, hs, hs₀, hd⟩ := not_finiteDimensional_Lp_top_iff_exists_pairwise_disjoint.1 h
  exact ⟨linftyDisjointIndicatorₗᵢ 𝕜 (fun i ↦ hs (e i)) (fun i ↦ hs₀ (e i))
    fun i j hij ↦ hd (he.ne hij)⟩

/-- **Bounded sequences in an infinite-dimensional `L∞` with σ-finite support.** If the scalar
space `TauCeti.linftySigma 𝕜 𝕜 μ` is infinite-dimensional, then for every countable index type `ι`
the sequence space `ℓ∞(ι; E)` embeds isometrically into `TauCeti.linftySigma 𝕜 E μ`, along
pairwise disjoint sets of positive measure inside a single σ-finite support. -/
theorem exists_linearIsometry_lp_top_linftySigma_of_not_finiteDimensional
    (h : ¬ FiniteDimensional 𝕜 (linftySigma 𝕜 𝕜 μ)) :
    Nonempty (lp (fun _ : ι ↦ E) ∞ →ₗᵢ[𝕜] linftySigma 𝕜 E μ) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨S, hS, hσ, hS'⟩ := not_finiteDimensional_linftySigma_iff_exists_sigmaFinite_restrict.1 h
  obtain ⟨t, ht, ht₀, hd⟩ := not_finiteDimensional_Lp_top_iff_exists_pairwise_disjoint.1 hS'
  -- The cells `t (e i) ∩ S` have positive measure, and `μ` is σ-finite on each of them.
  have hs (i : ι) : MeasurableSet (t (e i) ∩ S) := (ht (e i)).inter hS
  have hs₀ (i : ι) : μ (t (e i) ∩ S) ≠ 0 := by
    rw [← Measure.restrict_apply (ht (e i))]
    exact ht₀ (e i)
  have : ∀ i, SigmaFinite (μ.restrict (t (e i) ∩ S)) := fun i ↦ by
    rw [← Measure.restrict_restrict (ht (e i))]
    infer_instance
  have hd' : Pairwise (Disjoint on fun i ↦ t (e i) ∩ S) := fun i j hij ↦
    (hd (he.ne hij)).mono inter_subset_left inter_subset_left
  let J := linftyDisjointIndicatorₗᵢ (E := E) 𝕜 hs hs₀ hd'
  exact ⟨{ toLinearMap := J.toLinearMap.codRestrict (linftySigma 𝕜 E μ)
              (linftyDisjointIndicatorₗᵢ_mem_linftySigma hs hs₀ hd'),
            norm_map' := J.norm_map }⟩

end InfiniteDimensional

end TauCeti
