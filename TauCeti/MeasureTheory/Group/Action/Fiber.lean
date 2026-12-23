/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Action

/-!
# Fiber bounds for measure-preserving actions

Integrate the measure of the parameters that send each point into a fixed set.
A uniform bound on those fibers gives a bound for the product of two measures.
The fixed set `S`, the parameter set `D` and the set of pairs that enter `S` must
be measurable. The bounds also require measurability of `B`. These general
fiber bounds do not require joint measurability of the action.

For a jointly measurable action with an invariant measure, the integral of the
visit measure equals the product of the window and target measures. The lemma
`ae_ae_smul_of_ae` transfers an almost everywhere property to almost every
point and almost every parameter under the same hypotheses.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- For an invariant measure, suppose `p` holds `μ`-almost everywhere. Then for
`μ`-almost every `x`, the property `p (u • x)` holds for `m`-almost every `u`. -/
theorem ae_ae_smul_of_ae {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
    [SMul H X] [MeasurableSMul₂ H X] (m : Measure H) [SFinite m] {μ : Measure X} [SFinite μ]
    [SMulInvariantMeasure H X μ] {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ u ∂m, p (u • x) := by
  have hq : QuasiMeasurePreserving (fun q : X × H ↦ q.2 • q.1) (μ.prod m) μ :=
    QuasiMeasurePreserving.prod_of_left
      (measurable_snd.smul measurable_fst).aemeasurable
      (Filter.Eventually.of_forall fun u ↦ (measurePreserving_smul u μ).quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hq.ae hp)

section

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]
  [SMul H X] [MeasurableSMul₂ H X] {m : Measure H}
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]

/-- Integrating the orbit integral over an invariant measure gives the integral of the
function times the measure of the window. -/
theorem lintegral_setLIntegral_smul [SFinite m] {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (B : Set H) :
    (∫⁻ x, ∫⁻ u in B, f (u • x) ∂m ∂μ) = m B * ∫⁻ x, f x ∂μ := by
  have hcongr : (fun x ↦ ∫⁻ u in B, f (u • x) ∂m) =ᵐ[μ]
      (fun x ↦ ∫⁻ u in B, hf.mk f (u • x) ∂m) := by
    filter_upwards [ae_ae_smul_of_ae m hf.ae_eq_mk] with x hx
    exact lintegral_congr_ae (ae_restrict_of_ae hx)
  rw [lintegral_congr_ae hcongr, lintegral_congr_ae hf.ae_eq_mk]
  have hm : Measurable (fun p : X × H ↦ hf.mk f (p.2 • p.1)) :=
    hf.measurable_mk.comp (measurable_snd.smul measurable_fst)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [fun u : H ↦ (measurePreserving_smul u μ).lintegral_comp hf.measurable_mk]
  rw [setLIntegral_const, mul_comm]

end

/-- The measure of the parameters in D that send a point into S is a measurable
function of the point. -/
theorem measurable_measure_inter_preimage_smul_comp {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {f : Z → G} {S : Set X}
    (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S)) {D : Set Z} (hd : MeasurableSet D) :
    Measurable fun x : X ↦ ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) :=
  measurable_measure_prodMk_right ((hd.preimage measurable_fst).inter hg)

/-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into `S`
equals `μ S * ν D` if each parameter preserves `μ`. -/
theorem lintegral_measure_inter_preimage_smul_comp {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D) :
    (∫⁻ x, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ∂μ) = μ S * ν D := by
  have h : MeasurableSet {u : Z × X | u.1 ∈ D ∧ f u.1 • u.2 ∈ S} :=
    (measurable_fst hd).inter hg
  refine (Measure.prod_apply_symm (μ := ν) (ν := μ) h).symm.trans ?_
  rw [Measure.prod_apply h, ← setLIntegral_const, ← lintegral_indicator hd]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ D
  · simpa [hz, Set.preimage] using (hμ z).measure_preimage hs.nullMeasurableSet
  · simp [hz]

/-- For a measurable action the measure of visits to S in a window D is measurable. -/
theorem measurable_measure_inter_preimage_smul {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X] (m : Measure G) [SFinite m]
    {S : Set X} {D : Set G} (hs : MeasurableSet S) (hd : MeasurableSet D) :
    Measurable fun x : X ↦ m (D ∩ (· • x) ⁻¹' S) :=
  measurable_measure_inter_preimage_smul_comp m (f := id)
    (by simpa only [id_eq, Function.uncurry_def] using measurable_smul hs) hd

/-- The integral of the visit measure for an invariant measure is the product of the
measure of the window and the measure of the target. -/
theorem lintegral_measure_inter_preimage_smul {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X] (m : Measure G) [SFinite m]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} {D : Set G} (hs : MeasurableSet S) (hd : MeasurableSet D) :
    (∫⁻ x, m (D ∩ (· • x) ⁻¹' S) ∂μ) = m D * μ S :=
  (lintegral_measure_inter_preimage_smul_comp m (f := id)
    (by simpa only [id_eq, Function.uncurry_def] using measurable_smul hs)
    (fun u ↦ measurePreserving_smul u μ) hs hd).trans (mul_comm _ _)

/-- Suppose `μ S * ν D < δ * μ univ`. On a measurable set of positive `μ`-measure,
the parameters in `D` that send `x` into `S` have `ν`-measure at most `δ`. -/
theorem exists_measure_visits_le {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    {δ : ℝ≥0∞} (hlt : μ S * ν D < δ * μ univ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ≤ δ := by
  have hm := measurable_measure_inter_preimage_smul_comp ν hg hd
  refine ⟨_, measurableSet_le hm measurable_const, fun h ↦ hlt.not_ge ?_, fun _ hx ↦ hx⟩
  rw [← lintegral_measure_inter_preimage_smul_comp ν hg hμ hs hd, ← lintegral_const]
  exact lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.mp h).mono
    fun _ hx ↦ (lt_of_not_ge hx).le)

/-- An upper bound on the fiber measure over `B` gives an upper bound on
the product measure when the fibers outside `B` are empty. -/
theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {c : ℝ≥0∞}
    (hbound : ∀ x ∈ B, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_inter_preimage_smul_comp ν hg hμ hs hd,
    ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  have he : D ∩ (fun z ↦ f z • x) ⁻¹' S = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  dsimp only
  rw [he, measure_empty]
  exact zero_le

/-- A lower bound on the fiber measure over `B`, up to a finite factor,
gives a lower bound on the scaled product measure. -/
theorem mul_measure_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {a c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : ∀ x ∈ B, a ≤ c * ν (D ∩ (fun z ↦ f z • x) ⁻¹' S)) :
    a * μ B ≤ c * (μ S * ν D) := by
  rw [← lintegral_measure_inter_preimage_smul_comp ν hg hμ hs hd, ← lintegral_const_mul' _ _ hc,
    ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  rw [indicator_of_notMem hx]
  exact zero_le

end MeasureTheory
