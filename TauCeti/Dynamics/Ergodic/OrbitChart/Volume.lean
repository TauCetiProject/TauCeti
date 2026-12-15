/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Comparison of orbit chart volume and Euclidean volume

Integrate the intersection of an orbit chart with its translates.
Lipschitz changes of coordinates bound the volume of each fiber.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {k : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X}

/-- A Lipschitz map in max-norm coordinates expands volume by at most
the dimension power of its Lipschitz constant. -/
theorem volume_image_le_of_lipschitzOnWith {L : ℝ≥0} {f : (Fin k → ℝ) → Fin k → ℝ}
    {S : Set (Fin k → ℝ)} (h : LipschitzOnWith L f S) :
    volume (f '' S) ≤ (L : ℝ≥0∞) ^ k * volume S := by
  have h' := h.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin k)))
  rwa [hausdorffMeasure_pi_real, Fintype.card_fin, ENNReal.rpow_natCast] at h'

variable [SFinite μ] [SecondCountableTopology X]
  {f : (Fin k → ℝ) → G} (hf : Continuous f)
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

include hf hμ in
/-- Integrate the measure of the set of translations carrying a point
into `S`. The result is the product of the two measures. -/
theorem lintegral_volume_smul_mem {S : Set X} (hs : MeasurableSet S)
    {D : Set (Fin k → ℝ)} (hd : MeasurableSet D) :
    (∫⁻ x, volume {z ∈ D | f z • x ∈ S} ∂μ) = μ S * volume D := by
  let A := {p : (Fin k → ℝ) × X | p.1 ∈ D ∧ f p.1 • p.2 ∈ S}
  have ha : MeasurableSet A :=
    (hd.preimage measurable_fst).inter
      (hs.preimage ((hf.comp continuous_fst).smul continuous_snd).measurable)
  have he (z : Fin k → ℝ) : μ (Prod.mk z ⁻¹' A) = D.indicator (fun _ ↦ μ S) z := by
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      have h : Prod.mk z ⁻¹' A = (f z • ·) ⁻¹' S := by ext; simp [A, hz]
      rw [h]
      exact (hμ z).measure_preimage hs.nullMeasurableSet
    have h : Prod.mk z ⁻¹' A = ∅ := by ext; simp [A, hz]
    rw [h, measure_empty, indicator_of_notMem hz]
  rw [← setLIntegral_const, ← lintegral_indicator hd]
  have h := Measure.prod_apply (μ := volume) (ν := μ) ha
  rw [Measure.prod_apply_symm ha] at h
  simp only [he] at h
  exact h

/-- A chart has uniform product bounds if its coordinate product is Lipschitz on
a fixed ball and sends smaller balls to balls of a controlled radius. -/
structure HasChartBounds (f : (Fin k → ℝ) → G) (p : (Fin k → ℝ) → (Fin k → ℝ) → Fin k → ℝ)
    (K : ℝ≥0) (r : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : 0 < r
  cont : Continuous f
  inv (v) : f (-v) = (f v)⁻¹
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

include h hi hμ in
/-- The mass of a compact part of an orbit chart has a lower bound in terms
of its volume and the mass of the chart. -/
theorem lower {A : Set (Fin k → ℝ)} (ha : IsCompact A) (had : A ⊆ closedBall 0 r) :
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
  rw [← lintegral_volume_smul_mem h.cont hμ (ha.image hc).measurableSet
      measurableSet_closedBall, ← lintegral_const_mul' _ _ (by finiteness),
    ← setLIntegral_const, ← lintegral_indicator
      ((isCompact_closedBall _ _).image hc).measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ (fun z ↦ f z • y) '' D
  · rw [indicator_of_mem hx]
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' := mem_closedBall_zero_iff.mp (hde hv)
    have hl := (h.lip hv').mono (show T (f v • y) ⊆ E from fun _ hz ↦ hz.1)
    refine le_trans (measure_mono ?_) (volume_image_le_of_lipschitzOnWith hl)
    intro a ha'
    have hav := had ha'
    have ha'' := mem_closedBall_zero_iff.mp (hde hav)
    have hn : ‖-v‖ ≤ K * r := by rwa [norm_neg]
    let z := p a (-v)
    have hz : z ∈ E := mem_closedBall_zero_iff.mpr
      ((h.bound ha'' hn).trans (mul_le_mul_of_nonneg_left
        (max_le (mem_closedBall_zero_iff.mp hav)
          (by rw [norm_neg]; exact mem_closedBall_zero_iff.mp hv)) K.coe_nonneg))
    have he : f z • (f v • y) = f a • y := by
      rw [show z = p a (-v) from rfl, h.prod ha'' hn, h.inv, mul_smul, inv_smul_smul]
    refine ⟨z, ⟨hz, a, ha', he.symm⟩, hi (mem_closedBall_zero_iff.mpr
      ((h.bound (mem_closedBall_zero_iff.mp hz) hv').trans
        (mul_le_mul_of_nonneg_left (max_le (mem_closedBall_zero_iff.mp hz) hv') K.coe_nonneg)))
      (heu (hde hav)) ?_⟩
    change f (p z v) • y = f a • y
    rwa [h.prod (mem_closedBall_zero_iff.mp hz) hv', mul_smul]
  rw [indicator_of_notMem hx]
  exact zero_le

include h in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [SecondCountableTopology X] [T2Space X] in
/-- A chart that meets the small orbit patch starts in the enlarged patch. -/
theorem mem_image_of_smul_mem {A : Set (Fin k → ℝ)} (had : A ⊆ closedBall 0 r)
    {x : X} {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r)
    (hzx : f z • x ∈ (fun a ↦ f a • y) '' A) :
    x ∈ (fun a ↦ f a • y) '' closedBall 0 (K * r) := by
  obtain ⟨a, ha', he⟩ := hzx
  have hz' := mem_closedBall_zero_iff.mp hz
  have hn : ‖-z‖ ≤ K * r := by rw [norm_neg]; exact hz'.trans (h.expand h.pos.le)
  have ha'' := mem_closedBall_zero_iff.mp (had ha')
  refine ⟨p (-z) a, mem_closedBall_zero_iff.mpr
    ((h.bound hn (ha''.trans (h.expand h.pos.le))).trans (mul_le_mul_of_nonneg_left
      (max_le (by rwa [norm_neg]) ha'') K.coe_nonneg)), ?_⟩
  change f (p (-z) a) • y = x
  change f a • y = f z • x at he
  rw [h.prod hn (ha''.trans (h.expand h.pos.le)), h.inv, mul_smul, he, inv_smul_smul]

include h hi hμ in
/-- The mass of a compact part of an orbit chart has an upper bound in terms
of its volume and the mass of a larger chart. -/
theorem upper {A : Set (Fin k → ℝ)} (ha : IsCompact A) (had : A ⊆ closedBall 0 r) :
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
  have hpu {v w} (hv : v ∈ E) (hw : w ∈ E) :
      p v w ∈ closedBall 0 (K * (K * r)) := by
    rw [mem_closedBall_zero_iff] at hv hw ⊢
    exact (h.bound hv hw).trans (mul_le_mul_of_nonneg_left (max_le hv hw) K.coe_nonneg)
  rw [← lintegral_volume_smul_mem h.cont hμ (ha.image hc).measurableSet
      measurableSet_closedBall, ← setLIntegral_const, ← lintegral_indicator
      ((isCompact_closedBall _ _).image hc).measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ (fun z ↦ f z • y) '' E
  · rw [indicator_of_mem hx]
    obtain ⟨v, hv, rfl⟩ := hx
    have hv' := mem_closedBall_zero_iff.mp hv
    have hn : ‖-v‖ ≤ K * r := by rwa [norm_neg]
    have hl := (h.lip hn).mono (had.trans hde)
    refine le_trans (measure_mono ?_) (volume_image_le_of_lipschitzOnWith hl)
    rintro z ⟨hz, a, ha', he⟩
    have hz' := hde hz
    have ha'' := hde (had ha')
    have hev : p z v = a := by
      apply hi (hpu hz' hv) (heu ha'')
      change f (p z v) • y = f a • y
      rw [h.prod (mem_closedBall_zero_iff.mp hz') hv', mul_smul, ← he]
    refine ⟨a, ha', hi (hpu ha'' (mem_closedBall_zero_iff.mpr hn)) (heu hz') ?_⟩
    change f (p a (-v)) • y = f z • y
    rw [h.prod (mem_closedBall_zero_iff.mp ha'') hn, h.inv, ← hev,
      h.prod (mem_closedBall_zero_iff.mp hz') hv', mul_inv_cancel_right]
  have ht : T x = ∅ :=
    eq_empty_of_forall_notMem fun _ hz ↦ hx (h.mem_image_of_smul_mem had hz.1 hz.2)
  rw [indicator_of_notMem hx]
  exact (measure_mono ht.subset).trans_eq measure_empty

end HasChartBounds

end MeasureTheory
