/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Comparison of orbit chart volume and Euclidean volume

The mass of a measurable orbit patch is bounded below by its parameter
volume times the mass of the original chart, up to a volume factor.
The upper bound uses the mass of the enlarged chart. Both comparisons
integrate the intersections with translates of the patch.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {k : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X}

variable [SFinite μ]
  {f : (Fin k → ℝ) → G} (hf : Continuous f)
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

include hf hμ in
/-- Integrate the measure of the set of translations carrying a point
into `S`. The result is the product of the two measures. -/
theorem _root_.Continuous.lintegral_volume_smul_mem {S : Set X} (hs : MeasurableSet S)
    {D : Set (Fin k → ℝ)} (hd : MeasurableSet D) :
    (∫⁻ x, volume {z ∈ D | f z • x ∈ S} ∂μ) = μ S * volume D := by
  let g (z : Fin k → ℝ) (x : X) := f z • x
  have hg : Measurable (Function.uncurry g) :=
    ((hf.comp continuous_fst).smul continuous_snd).measurable
  have h := (MeasurePreserving.id volume).skew_product (μc := μ) (μd := μ) hg
    (Filter.Eventually.of_forall fun z ↦ (hμ z).map_eq)
  have hp := h.measure_preimage (hd.prod hs).nullMeasurableSet
  rw [Measure.prod_apply_symm (h.measurable (hd.prod hs)), Measure.prod_prod, mul_comm] at hp
  exact hp

/-- The coordinate product is uniformly Lipschitz in its first variable for
each fixed second argument in the ball. It also controls the size of products
in smaller balls. The inverse and product laws hold on the chart domain. -/
structure HasChartBounds (f : (Fin k → ℝ) → G) (p : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ)
    (K : ℝ≥0) (r : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : 0 < r
  cont : Continuous f
  inv {v} (hv : ‖v‖ ≤ K * r) : f (-v) = (f v)⁻¹
  prod {v w} (hv : ‖v‖ ≤ K * r) (hw : ‖w‖ ≤ K * r) : f (p v w) = f v * f w
  bound {v w} (hv : ‖v‖ ≤ K * r) (hw : ‖w‖ ≤ K * r) :
    ‖p v w‖ ≤ K * max ‖v‖ ‖w‖
  lip {w} (hw : ‖w‖ ≤ K * r) :
    LipschitzOnWith K (fun v ↦ p v w) (closedBall 0 (K * r))

namespace HasChartBounds

variable {p : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ} {K : ℝ≥0} {r : ℝ}
  (h : HasChartBounds f p K r) {y : X}
  (hi : InjOn (fun z ↦ f z • y) (closedBall 0 (K * (K * r))))
  [T2Space X]

include h in
private lemma expand {s : ℝ} (hs : 0 ≤ s) : s ≤ K * s :=
  le_mul_of_one_le_left hs (by exact_mod_cast h.one_le)

include h in
omit [T2Space X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X] in
/-- A product of two points in a smaller ball lies in the ball scaled by `K`. -/
theorem prod_mem_closedBall {s : ℝ} (hs : s ≤ K * r) {v w : Fin k → ℝ}
    (hv : v ∈ closedBall 0 s) (hw : w ∈ closedBall 0 s) :
    p v w ∈ closedBall 0 (K * s) := by
  rw [mem_closedBall_zero_iff] at hv hw ⊢
  exact (h.bound (hv.trans hs) (hw.trans hs)).trans
    (mul_le_mul_of_nonneg_left (max_le hv hw) K.coe_nonneg)

include h hi hμ in
/-- The mass of a measurable part of an orbit chart has a lower bound in terms
of its volume and the mass of the chart. -/
theorem lower {A : Set (Fin k → ℝ)} (ha : MeasurableSet A) (had : A ⊆ closedBall 0 r) :
    volume A * μ ((fun z ↦ f z • y) '' closedBall 0 r) ≤
      (K : ℝ≥0∞) ^ k * (μ ((fun z ↦ f z • y) '' A) *
        volume (closedBall (0 : Fin k → ℝ) (K * r))) := by
  let S := (fun z ↦ f z • y) '' A
  let D := closedBall (0 : Fin k → ℝ) r
  let E := closedBall (0 : Fin k → ℝ) (K * r)
  let T (x : X) := {z ∈ E | f z • x ∈ S}
  have hc : Continuous (fun z ↦ f z • y) := h.cont.smul continuous_const
  have hde : D ⊆ E := closedBall_subset_closedBall (h.expand h.pos.le)
  have heu : E ⊆ closedBall 0 (K * (K * r)) :=
    closedBall_subset_closedBall (h.expand (h.pos.le.trans (h.expand h.pos.le)))
  have hS := ha.image_of_continuousOn_injOn hc.continuousOn (hi.mono ((had.trans hde).trans heu))
  rw [← h.cont.lintegral_volume_smul_mem hμ hS measurableSet_closedBall,
     ← lintegral_const_mul' _ _ (by finiteness),
    ← setLIntegral_const, ← lintegral_indicator
      ((isCompact_closedBall _ _).image hc).measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ (fun z ↦ f z • y) '' D
  · rw [indicator_of_mem hx]
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' := mem_closedBall_zero_iff.mp (hde hv)
    have hsub : T (f v • y) ⊆ E := fun _ hz ↦ hz.1
    have hl := (h.lip hv').mono hsub
    refine le_trans (measure_mono ?_) hl.volume_image_le
    intro a ha'
    have hav := had ha'
    have ha'' := mem_closedBall_zero_iff.mp (hde hav)
    have hn : ‖-v‖ ≤ K * r := by rwa [norm_neg]
    let z := p a (-v)
    have hz : z ∈ E := h.prod_mem_closedBall (h.expand h.pos.le) hav (by simpa [D] using hv)
    have he : f z • (f v • y) = f a • y := by
      unfold z
      rw [h.prod ha'' hn, h.inv hv', mul_smul, inv_smul_smul]
    refine ⟨z, ⟨hz, a, ha', he.symm⟩, hi (h.prod_mem_closedBall le_rfl hz (hde hv))
      (heu (hde hav)) ?_⟩
    dsimp only
    rwa [h.prod (mem_closedBall_zero_iff.mp hz) hv', mul_smul]
  rw [indicator_of_notMem hx]
  exact zero_le

include h in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [T2Space X] in
/-- A chart that meets the small orbit patch starts in the enlarged patch. -/
theorem mem_image_of_smul_mem {A : Set (Fin k → ℝ)} (had : A ⊆ closedBall 0 r)
    {x : X} {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r)
    (hzx : f z • x ∈ (fun a ↦ f a • y) '' A) :
    x ∈ (fun a ↦ f a • y) '' closedBall 0 (K * r) := by
  obtain ⟨a, ha', he⟩ := hzx
  have hz' := mem_closedBall_zero_iff.mp hz
  have hn : ‖-z‖ ≤ K * r := by rw [norm_neg]; exact hz'.trans (h.expand h.pos.le)
  have ha'' := mem_closedBall_zero_iff.mp (had ha')
  have hmem := h.prod_mem_closedBall (h.expand h.pos.le)
    (v := -z) (by simpa using hz) (had ha')
  refine ⟨p (-z) a, hmem, ?_⟩
  dsimp only at he ⊢
  rw [h.prod hn (ha''.trans (h.expand h.pos.le)), h.inv (hz'.trans (h.expand h.pos.le)),
    mul_smul, he, inv_smul_smul]

include h hi hμ in
/-- The mass of a measurable part of an orbit chart has an upper bound in terms
of its volume and the mass of a larger chart. -/
theorem upper {A : Set (Fin k → ℝ)} (ha : MeasurableSet A) (had : A ⊆ closedBall 0 r) :
    μ ((fun z ↦ f z • y) '' A) * volume (closedBall (0 : Fin k → ℝ) r) ≤
      (K : ℝ≥0∞) ^ k * volume A * μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) := by
  let S := (fun z ↦ f z • y) '' A
  let D := closedBall (0 : Fin k → ℝ) r
  let E := closedBall (0 : Fin k → ℝ) (K * r)
  let T (x : X) := {z ∈ D | f z • x ∈ S}
  have hc : Continuous (fun z ↦ f z • y) := h.cont.smul continuous_const
  have hde : D ⊆ E := closedBall_subset_closedBall (h.expand h.pos.le)
  have heu : E ⊆ closedBall 0 (K * (K * r)) :=
    closedBall_subset_closedBall (h.expand (h.pos.le.trans (h.expand h.pos.le)))
  have hS := ha.image_of_continuousOn_injOn hc.continuousOn (hi.mono ((had.trans hde).trans heu))
  rw [← h.cont.lintegral_volume_smul_mem hμ hS measurableSet_closedBall,
     ← setLIntegral_const, ← lintegral_indicator
      ((isCompact_closedBall _ _).image hc).measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ (fun z ↦ f z • y) '' E
  · rw [indicator_of_mem hx]
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' := mem_closedBall_zero_iff.mp hv
    have hn : ‖-v‖ ≤ K * r := by rwa [norm_neg]
    have hl := (h.lip hn).mono (had.trans hde)
    refine le_trans (measure_mono ?_) hl.volume_image_le
    rintro z ⟨hz, a, ha', he⟩
    have hz' := hde hz
    have ha'' := hde (had ha')
    have hev : p z v = a := by
      apply hi (h.prod_mem_closedBall le_rfl hz' hv) (heu ha'')
      dsimp only at he ⊢
      rw [h.prod (mem_closedBall_zero_iff.mp hz') hv', mul_smul, ← he]
    refine ⟨a, ha', hi (h.prod_mem_closedBall le_rfl ha''
      (mem_closedBall_zero_iff.mpr hn)) (heu hz') ?_⟩
    dsimp only
    rw [h.prod (mem_closedBall_zero_iff.mp ha'') hn, h.inv hv', ← hev,
      h.prod (mem_closedBall_zero_iff.mp hz') hv', mul_inv_cancel_right]
  have ht : T x = ∅ :=
    eq_empty_of_forall_notMem fun _ hz ↦ hx (h.mem_image_of_smul_mem had hz.1 hz.2)
  rw [indicator_of_notMem hx]
  exact (measure_mono ht.subset).trans_eq measure_empty

end HasChartBounds

end MeasureTheory
