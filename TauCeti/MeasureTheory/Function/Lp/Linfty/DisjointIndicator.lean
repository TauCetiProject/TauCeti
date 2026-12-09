/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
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

end TauCeti
