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
The upper bound uses the mass of the enlarged chart.

## Main declarations

* `lintegral_measure_smul_mem` integrates the mass of points whose translates lie in a set.
* `HasChartBounds` records continuity, product and inverse laws, a norm bound and a Lipschitz
  bound in the first variable on the closed ball of radius `K * r`.
* `HasChartBounds.volume_mul_measure_image_closedBall_le` gives the lower estimate.
* `HasChartBounds.measure_image_mul_volume_closedBall_le` gives the upper estimate.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace MeasureTheory

variable {k : ℕ} {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X}

/-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into `S`
equals `μ S * ν D` if each parameter preserves `μ`. -/
theorem lintegral_measure_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = μ S * ν D := by
  have h := (MeasurePreserving.id ν).skew_product (μc := μ) (μd := μ) hg
    (Filter.Eventually.of_forall fun z ↦ (hμ z).map_eq)
  have hp := h.measure_preimage (hd.prod hs).nullMeasurableSet
  rw [Measure.prod_apply_symm (h.measurable (hd.prod hs)), Measure.prod_prod, mul_comm] at hp
  exact hp

private theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G} (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S B : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {c : ℝ≥0∞}
    (hbound : ∀ x ∈ B, ν {z ∈ D | f z • x ∈ S} ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_smul_mem ν hg hμ hs hd, ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  have he : {z ∈ D | f z • x ∈ S} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  dsimp only
  rw [he, measure_empty]
  exact zero_le

private theorem measure_mul_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G} (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S B : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {a c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : ∀ x ∈ B, a ≤ c * ν {z ∈ D | f z • x ∈ S}) :
    a * μ B ≤ c * (μ S * ν D) := by
  rw [← lintegral_measure_smul_mem ν hg hμ hs hd, ← lintegral_const_mul' _ _ hc,
    ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  rw [indicator_of_notMem hx]
  exact zero_le

variable [SFinite μ] {f : (Fin k → ℝ) → G}
  (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)

/-- Bounds for a local chart `f` with coordinate product `p` on the ball of radius `K * r`.
The inverse and product laws hold there. The product is Lipschitz in its first argument,
and its norm satisfies `‖p v w‖ ≤ K * max ‖v‖ ‖w‖`. -/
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
/-- Right multiplication in chart coordinates increases volume by at most `K ^ k`. -/
theorem volume_image_le {w : Fin k → ℝ} (hw : ‖w‖ ≤ K * r) {S : Set (Fin k → ℝ)}
    (hS : S ⊆ closedBall 0 (K * r)) :
    volume ((fun v ↦ p v w) '' S) ≤ (K : ℝ≥0∞) ^ k * volume S := by
  simpa only [Fintype.card_fin] using ((h.lip hw).mono hS).volume_image_le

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

include h in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [T2Space X] in
/-- Right multiplication by the inverse coordinate cancels the second action. -/
theorem smul_smul_prod_neg {a v : Fin k → ℝ} (ha : ‖a‖ ≤ K * r) (hv : ‖v‖ ≤ K * r)
    (x : X) : f (p a (-v)) • (f v • x) = f a • x := by
  rw [h.prod ha (by simpa using hv), h.inv hv, mul_smul, inv_smul_smul]

include h in
private theorem closedBall_subset_mul {s : ℝ} (hs : 0 ≤ s) :
    closedBall (0 : Fin k → ℝ) s ⊆ closedBall 0 (K * s) :=
  closedBall_subset_closedBall (h.expand hs)

include h in
private theorem inner_subset :
    closedBall (0 : Fin k → ℝ) r ⊆ closedBall 0 (K * r) :=
  h.closedBall_subset_mul h.pos.le

include h in
private theorem outer_subset :
    closedBall (0 : Fin k → ℝ) (K * r) ⊆ closedBall 0 (K * (K * r)) :=
  h.closedBall_subset_mul (h.pos.le.trans (h.expand h.pos.le))

include h hi in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [T2Space X] in
private theorem prod_eq_of_smul_eq {z v a : Fin k → ℝ}
    (hz : z ∈ closedBall 0 (K * r)) (hv : v ∈ closedBall 0 (K * r))
    (ha : a ∈ closedBall 0 (K * r)) (he : f z • (f v • y) = f a • y) : p z v = a := by
  apply hi (h.prod_mem_closedBall le_rfl hz hv) (h.outer_subset ha)
  dsimp only
  rw [h.prod (mem_closedBall_zero_iff.mp hz) (mem_closedBall_zero_iff.mp hv), mul_smul, he]

include h hi in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [T2Space X] in
private theorem prod_neg_eq_of_smul_eq {z v a : Fin k → ℝ}
    (hz : z ∈ closedBall 0 (K * r)) (hv : v ∈ closedBall 0 (K * r))
    (ha : a ∈ closedBall 0 (K * r)) (he : f z • (f v • y) = f a • y) : p a (-v) = z := by
  have hza := h.prod_eq_of_smul_eq hi hz hv ha he
  have hv' := mem_closedBall_zero_iff.mp hv
  apply h.prod_eq_of_smul_eq hi ha (by simpa using hv) hz
  rw [← hza, h.prod (mem_closedBall_zero_iff.mp hz) hv', h.inv hv', mul_smul, smul_inv_smul]

include h hi in
private theorem measurableSet_image {A : Set (Fin k → ℝ)}
    (ha : MeasurableSet A) (had : A ⊆ closedBall 0 r) :
    MeasurableSet ((fun z ↦ f z • y) '' A) := by
  have hc : Continuous (fun z ↦ f z • y) := h.cont.smul continuous_const
  exact ha.image_of_continuousOn_injOn hc.continuousOn
    (hi.mono ((had.trans h.inner_subset).trans h.outer_subset))

include h in
omit [T2Space X] in
private theorem measurable_uncurry_smul :
    Measurable (Function.uncurry fun z (x : X) ↦ f z • x) :=
  ((h.cont.comp continuous_fst).smul continuous_snd).measurable

include h hi hμ in
/-- The mass of a measurable part of an orbit chart has a lower bound in terms
of its volume and the mass of the chart. -/
theorem volume_mul_measure_image_closedBall_le {A : Set (Fin k → ℝ)}
    (ha : MeasurableSet A) (had : A ⊆ closedBall 0 r) :
    volume A * μ ((fun z ↦ f z • y) '' closedBall 0 r) ≤
      (K : ℝ≥0∞) ^ k * (μ ((fun z ↦ f z • y) '' A) *
        volume (closedBall (0 : Fin k → ℝ) (K * r))) := by
  let S := (fun z ↦ f z • y) '' A
  let D := closedBall (0 : Fin k → ℝ) r
  let E := closedBall (0 : Fin k → ℝ) (K * r)
  let T (x : X) := {z ∈ E | f z • x ∈ S}
  have hc : Continuous (fun z ↦ f z • y) := h.cont.smul continuous_const
  have hS := h.measurableSet_image hi ha had
  refine measure_mul_le_of_fiber_lower_bound volume h.measurable_uncurry_smul hμ hS
    measurableSet_closedBall ((isCompact_closedBall _ _).image hc).measurableSet
    (by finiteness) ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.mp (h.inner_subset hv)
    have hsub : T (f v • y) ⊆ E := fun _ hz ↦ hz.1
    have hb := h.volume_image_le hv' hsub
    refine le_trans (measure_mono ?_) hb
    intro a ha'
    have hav := had ha'
    have ha'' := mem_closedBall_zero_iff.mp (h.inner_subset hav)
    let z := p a (-v)
    have hz : z ∈ E := h.prod_mem_closedBall (h.expand h.pos.le) hav (by simpa [D] using hv)
    have he : f z • (f v • y) = f a • y := h.smul_smul_prod_neg ha'' hv' y
    exact ⟨z, ⟨hz, a, ha', he.symm⟩,
      h.prod_eq_of_smul_eq hi hz (h.inner_subset hv) (h.inner_subset hav) he⟩

include h in
omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
  [T2Space X] in
/-- If `z` lies in the radius-`r` ball and `f z • x` lies in the patch over `A`, then `x`
lies in the patch over the radius-`K * r` ball. -/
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
theorem measure_image_mul_volume_closedBall_le {A : Set (Fin k → ℝ)}
    (ha : MeasurableSet A) (had : A ⊆ closedBall 0 r) :
    μ ((fun z ↦ f z • y) '' A) * volume (closedBall (0 : Fin k → ℝ) r) ≤
      (K : ℝ≥0∞) ^ k * volume A * μ ((fun z ↦ f z • y) '' closedBall 0 (K * r)) := by
  have hc : Continuous (fun z ↦ f z • y) := h.cont.smul continuous_const
  have hS := h.measurableSet_image hi ha had
  refine measure_mul_le_of_fiber_bound volume h.measurable_uncurry_smul hμ hS
    measurableSet_closedBall ((isCompact_closedBall _ _).image hc).measurableSet ?_
    (fun _ _ hz hzx ↦ h.mem_image_of_smul_mem had hz hzx)
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.mp hv
    have hn : ‖-v‖ ≤ K * r := by rwa [norm_neg]
    have hb := h.volume_image_le hn (had.trans h.inner_subset)
    refine le_trans (measure_mono ?_) hb
    rintro z ⟨hz, a, ha', he⟩
    exact ⟨a, ha', h.prod_neg_eq_of_smul_eq hi (h.inner_subset hz) hv
      (h.inner_subset (had ha')) he.symm⟩

end HasChartBounds

end MeasureTheory
