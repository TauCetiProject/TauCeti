/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.PairSum
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The reduced second moment measure of a point process

Let `N` be a point process on an additive group `G` with a reference measure `μ`, and let
`ρ ≥ 0` be a weight, in applications the intensity function of `N`. Each ordered pair `(x, y)` of
distinct points of `N` is weighted by `1/(ρ(x) ρ(y))`, read as `0` where `ρ(x) ρ(y) = 0`
(`TauCeti.pairWeight`). For windows `A` and offset sets `B`,
`𝒦_A(B) = μ(A)⁻¹ 𝔼 ∑^{≠}_{x, y ∈ N} 1[x ∈ A, y - x ∈ B] / (ρ(x) ρ(y))`
(`TauCeti.reducedSecondMoment`). The process is *second-order intensity-reweighted stationary*
(`TauCeti.IsReweightedStationary`) when `𝒦_A` is one σ-finite measure `𝒦`, the same for every
measurable `A` with `0 < μ(A) < ∞`.

For such a measure `𝒦`, the mean reweighted pair sum of a function of the first point and the
offset is its integral against `μ ⊗ 𝒦`: for measurable `F ≥ 0`,
`𝔼 ∑^{≠} F(x, y - x) / (ρ(x) ρ(y)) = ∫ ∫ F(x, h) 𝒦(dh) μ(dx)`
(`TauCeti.lintegral_pairSum_mul_pairWeight`). The rectangles `A × B` give this by the definition;
the σ-finiteness of `𝒦` extends it to all measurable sets.

## Main definitions

* `TauCeti.pairWeight ρ x y`: the weight `1/(ρ(x) ρ(y))`, with `a/0 = 0`.
* `TauCeti.reducedSecondMoment P N μ ρ A B`: the functional `𝒦_A(B)`.
* `TauCeti.IsReweightedStationary P N μ ρ`: `𝒦_A` is one σ-finite measure for every window `A`
  of positive finite measure.

## Main results

* `TauCeti.lintegral_pairSum_mul_pairWeight`: the mean reweighted pair sum of `F(x, y - x)` is
  the integral of `F` against `μ ⊗ 𝒦`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 4.5 and (4.4).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

section Weight

variable {G : Type*}

/-- The **pair weight** `1/(ρ(x) ρ(y))`, read as `0` where `ρ(x) ρ(y) = 0`. -/
def pairWeight (ρ : G → ℝ≥0) (x y : G) : ℝ≥0∞ :=
  if ρ x * ρ y = 0 then 0 else ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹

theorem pairWeight_def (ρ : G → ℝ≥0) (x y : G) :
    pairWeight ρ x y = if ρ x * ρ y = 0 then 0 else ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹ :=
  (rfl)

/-- Where `ρ(x) ρ(y) ≠ 0`, the pair weight is `1/(ρ(x) ρ(y))`. -/
theorem pairWeight_of_ne_zero {ρ : G → ℝ≥0} {x y : G} (h : ρ x * ρ y ≠ 0) :
    pairWeight ρ x y = ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  simp [pairWeight_def, h]

/-- Where `ρ(x) ρ(y) = 0`, the pair weight is `0`. -/
theorem pairWeight_of_eq_zero {ρ : G → ℝ≥0} {x y : G} (h : ρ x * ρ y = 0) :
    pairWeight ρ x y = 0 := by
  simp [pairWeight_def, h]

/-- The pair weight of a measurable `ρ` is jointly measurable. -/
theorem measurable_pairWeight [MeasurableSpace G] {ρ : G → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (uncurry (pairWeight ρ)) := by
  have hm : Measurable fun p : G × G ↦ ρ p.1 * ρ p.2 :=
    (hρ.comp measurable_fst).mul (hρ.comp measurable_snd)
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
    (measurable_coe_nnreal_ennreal.comp hm).inv

end Weight

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [AddGroup G]

/-- The **reduced second moment functional**
`𝒦_A(B) = μ(A)⁻¹ 𝔼 ∑^{≠}_{x, y ∈ N} 1[x ∈ A, y - x ∈ B] / (ρ(x) ρ(y))` of a point process `N`
with respect to a reference measure `μ` and the weight `TauCeti.pairWeight ρ`. -/
def reducedSecondMoment (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G) (ρ : G → ℝ≥0)
    (A B : Set G) : ℝ≥0∞ :=
  (μ A)⁻¹ * ∫⁻ ω, pairSum (N ω : Measure G)
    (fun x y ↦ A.indicator 1 x * B.indicator 1 (y - x) * pairWeight ρ x y) ∂P

theorem reducedSecondMoment_def (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) (A B : Set G) :
    reducedSecondMoment P N μ ρ A B = (μ A)⁻¹ * ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ A.indicator 1 x * B.indicator 1 (y - x) * pairWeight ρ x y) ∂P :=
  (rfl)

/-- **Second-order intensity-reweighted stationarity**: the functionals `𝒦_A` are one σ-finite
measure `𝒦` for all measurable windows `A` with `0 < μ(A) < ∞`. -/
def IsReweightedStationary (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) : Prop :=
  ∃ 𝒦 : Measure G, SigmaFinite 𝒦 ∧ ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
    ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B

theorem isReweightedStationary_iff {N : Ω → PointMeasure G} {μ : Measure G} {ρ : G → ℝ≥0} :
    IsReweightedStationary P N μ ρ ↔
      ∃ 𝒦 : Measure G, SigmaFinite 𝒦 ∧ ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
        ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B :=
  Iff.rfl

section Disintegration

variable [T2Space G] [SigmaCompactSpace G] [OpensMeasurableSpace G] [StandardBorelSpace G]
  [MeasurableSub₂ G] {N : Ω → PointMeasure G} {ρ : G → ℝ≥0}

/-- The mean reweighted pair sum of a measurable function of the first point and the offset is a
measurable function of the point process. -/
private theorem measurable_pairSum_offset (hN : Measurable N) (hρ : Measurable ρ)
    {F : G × G → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω ↦ pairSum (N ω : Measure G) fun x y ↦ F (x, y - x) * pairWeight ρ x y :=
  (PointMeasure.measurable_pairSum ((hF.comp (measurable_fst.prodMk
    (measurable_snd.sub measurable_fst))).mul (measurable_pairWeight hρ))).comp hN

/-- The mean reweighted pair sum of the indicator of `1_C(x, y - x)` is countably additive in
the set `C`. -/
private theorem lintegral_pairSum_indicator_iUnion (hN : Measurable N) (hρ : Measurable ρ)
    {C : ℕ → Set (G × G)} (hC : ∀ i, MeasurableSet (C i)) (hd : Pairwise (Disjoint on C)) :
    ∫⁻ ω, pairSum (N ω : Measure G)
        (fun x y ↦ (⋃ i, C i).indicator 1 (x, y - x) * pairWeight ρ x y) ∂P =
      ∑' i, ∫⁻ ω, pairSum (N ω : Measure G)
        (fun x y ↦ (C i).indicator 1 (x, y - x) * pairWeight ρ x y) ∂P := by
  -- The indicator of the disjoint union is the sum of the indicators.
  have hsum (p : G × G) : (⋃ i, C i).indicator (1 : G × G → ℝ≥0∞) p =
      ∑' i, (C i).indicator (1 : G × G → ℝ≥0∞) p := by
    simp_rw [← Measure.dirac_apply' p (MeasurableSet.iUnion hC), ← Measure.dirac_apply' p (hC _),
      measure_iUnion hd hC]
  refine (lintegral_congr fun ω ↦ ?_).trans (lintegral_tsum fun i ↦
    (measurable_pairSum_offset hN hρ (measurable_one.indicator (hC i))).aemeasurable)
  rw [← PointMeasure.pairSum_tsum]
  congr 1
  funext x y
  rw [hsum, ENNReal.tsum_mul_right]

/-- The measure `C ↦ 𝔼 ∑^{≠} 1_C(x, y - x) / (ρ(x) ρ(y))` on `G × G`. -/
private def reweightedPairMeasure (hN : Measurable N) (hρ : Measurable ρ) : Measure (G × G) :=
  Measure.ofMeasurable
    (fun C _ ↦ ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ C.indicator 1 (x, y - x) * pairWeight ρ x y) ∂P)
    (by simp [pairSum_def]) fun _ hC hd ↦ lintegral_pairSum_indicator_iUnion hN hρ hC hd

/-- The value of `reweightedPairMeasure` on a measurable set. -/
private theorem reweightedPairMeasure_apply (hN : Measurable N) (hρ : Measurable ρ)
    {C : Set (G × G)} (hC : MeasurableSet C) :
    reweightedPairMeasure (P := P) hN hρ C = ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ C.indicator 1 (x, y - x) * pairWeight ρ x y) ∂P :=
  Measure.ofMeasurable_apply C hC

/-- Integrals against `reweightedPairMeasure` are mean reweighted pair sums. -/
private theorem lintegral_reweightedPairMeasure (hN : Measurable N) (hρ : Measurable ρ)
    {F : G × G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂reweightedPairMeasure (P := P) hN hρ = ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ F (x, y - x) * pairWeight ρ x y) ∂P := by
  refine Measurable.ennreal_induction (motive := fun F ↦ ∫⁻ p, F p ∂reweightedPairMeasure hN hρ =
    ∫⁻ ω, pairSum (N ω : Measure G) (fun x y ↦ F (x, y - x) * pairWeight ρ x y) ∂P)
    (fun c s hs ↦ ?_) (fun f g _ hf _ ihf ihg ↦ ?_) (fun f hf hmono ih ↦ ?_) hF
  · rw [lintegral_indicator_const hs, reweightedPairMeasure_apply hN hρ hs,
      ← lintegral_const_mul _ (measurable_pairSum_offset hN hρ (measurable_one.indicator hs))]
    refine lintegral_congr fun ω ↦ ?_
    rw [← PointMeasure.pairSum_const_mul]
    congr 1
    funext x y
    by_cases h : (x, y - x) ∈ s <;> simp [h]
  · simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left hf, ihf, ihg,
      ← lintegral_add_left (measurable_pairSum_offset hN hρ hf)]
    exact lintegral_congr fun ω ↦ (PointMeasure.pairSum_add _ _ _).symm
  · have hmono' (x y : G) : Monotone fun n ↦ f n (x, y - x) * pairWeight ρ x y :=
      fun _ _ hmn ↦ mul_le_mul_left (hmono hmn _) _
    rw [lintegral_iSup hf hmono]
    simp_rw [ih]
    rw [← lintegral_iSup (fun n ↦ measurable_pairSum_offset hN hρ (hf n))
      fun _ _ hmn ω ↦ pairSum_mono _ fun x y ↦ hmono' x y hmn]
    refine lintegral_congr fun ω ↦ ?_
    rw [← PointMeasure.pairSum_iSup _ fun _ _ hmn x y ↦ hmono' x y hmn]
    simp_rw [ENNReal.iSup_mul]

variable {μ 𝒦 : Measure G}

/-- On a rectangle `A × B` with `0 < μ(A) < ∞`, `reweightedPairMeasure` is `μ(A) 𝒦(B)`. -/
private theorem reweightedPairMeasure_prod_of_pos (hN : Measurable N) (hρ : Measurable ρ)
    (h𝒦 : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B)
    {A B : Set G} (hA : MeasurableSet A) (hA0 : 0 < μ A) (hAf : μ A < ∞) (hB : MeasurableSet B) :
    reweightedPairMeasure (P := P) hN hρ (A ×ˢ B) = μ A * 𝒦 B := by
  rw [reweightedPairMeasure_apply hN hρ (hA.prod hB), ← h𝒦 A hA hA0 hAf B hB,
    reducedSecondMoment_def, ← mul_assoc, ENNReal.mul_inv_cancel hA0.ne' hAf.ne, one_mul]
  simp_rw [indicator_prod_one]

/-- On a rectangle `A × B` with `μ(A) = 0` and `𝒦(B) < ∞`, `reweightedPairMeasure` vanishes,
provided some window has positive finite measure. -/
private theorem reweightedPairMeasure_prod_of_eq_zero (hN : Measurable N) (hρ : Measurable ρ)
    (h𝒦 : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B)
    {A₀ : Set G} (hA₀ : MeasurableSet A₀) (hA₀0 : 0 < μ A₀) (hA₀f : μ A₀ < ∞)
    {A B : Set G} (hA : MeasurableSet A) (hA0 : μ A = 0) (hB : MeasurableSet B) (hBf : 𝒦 B < ∞) :
    reweightedPairMeasure (P := P) hN hρ (A ×ˢ B) = 0 := by
  -- `A` and `A₀ \ A` are disjoint, and both `A₀ \ A` and `A ∪ (A₀ \ A)` have the mass of `A₀`.
  have hA' : μ (A₀ \ A) = μ A₀ := measure_sdiff_null hA0
  have hAA' : μ (A ∪ A₀ \ A) = μ A₀ := by
    rw [union_sdiff_self]
    exact le_antisymm ((measure_union_le A A₀).trans (by rw [hA0, zero_add]))
      (measure_mono subset_union_right)
  have hsplit := measure_union (μ := reweightedPairMeasure (P := P) hN hρ)
    (disjoint_sdiff_right.set_prod_left B B) ((hA₀.diff hA).prod hB)
  rw [← union_prod, reweightedPairMeasure_prod_of_pos hN hρ h𝒦 (hA.union (hA₀.diff hA))
      (hAA' ▸ hA₀0) (hAA' ▸ hA₀f) hB, reweightedPairMeasure_prod_of_pos hN hρ h𝒦 (hA₀.diff hA)
      (hA' ▸ hA₀0) (hA' ▸ hA₀f) hB, hAA', hA'] at hsplit
  simpa using ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top hA₀f.ne hBf.ne) hsplit.symm

/-- If some window has positive finite measure, `reweightedPairMeasure` is `μ ⊗ 𝒦`. -/
private theorem prod_eq_reweightedPairMeasure [SigmaFinite μ] [SigmaFinite 𝒦] (hμ : μ ≠ 0)
    (hN : Measurable N) (hρ : Measurable ρ)
    (h𝒦 : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B) :
    μ.prod 𝒦 = reweightedPairMeasure (P := P) hN hρ := by
  obtain ⟨n, hn⟩ : ∃ n, μ (spanningSets μ n) ≠ 0 := by
    by_contra! h
    exact hμ (Measure.measure_univ_eq_zero.1 (by
      rw [← iUnion_spanningSets μ]
      exact measure_iUnion_null h))
  -- The sets of finite measure form a generating π-system containing the spanning sets.
  have hgen (ν : Measure G) [SigmaFinite ν] :
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ ν s < ∞} = ‹_› := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs ↦ hs.1) fun s hs ↦ ?_
    rw [← inter_univ s, ← iUnion_spanningSets ν, inter_iUnion]
    exact .iUnion fun i ↦ .basic _ ⟨hs.inter (measurableSet_spanningSets ν i),
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν i)⟩
  have hpi (ν : Measure G) :
      IsPiSystem {s | MeasurableSet s ∧ ν s < ∞} := fun s hs t ht _ ↦
    ⟨hs.1.inter ht.1, (measure_mono inter_subset_left).trans_lt hs.2⟩
  have hspan (ν : Measure G) [SigmaFinite ν] :
      ν.FiniteSpanningSetsIn {s | MeasurableSet s ∧ ν s < ∞} :=
    ⟨spanningSets ν, fun i ↦ ⟨measurableSet_spanningSets ν i, measure_spanningSets_lt_top ν i⟩,
      measure_spanningSets_lt_top ν, iUnion_spanningSets ν⟩
  refine Measure.prod_eq_generateFrom (hgen μ) (hgen 𝒦) (hpi μ) (hpi 𝒦) (hspan μ) (hspan 𝒦)
    fun A hA B hB ↦ ?_
  rcases eq_or_ne (μ A) 0 with hA0 | hA0
  · rw [hA0, zero_mul]
    exact reweightedPairMeasure_prod_of_eq_zero hN hρ h𝒦 (measurableSet_spanningSets μ n)
      (pos_iff_ne_zero.2 hn) (measure_spanningSets_lt_top μ n) hA.1 hA0 hB.1 hB.2
  · exact reweightedPairMeasure_prod_of_pos hN hρ h𝒦 hA.1 (pos_iff_ne_zero.2 hA0) hA.2 hB.1

/-- **The mean reweighted pair sum as an integral against `μ ⊗ 𝒦`.** Let `𝒦` be a σ-finite
measure with `𝒦_A(B) = 𝒦(B)` for all measurable `A`, `B` with `0 < μ(A) < ∞`, the reference
measure `μ` being σ-finite and nonzero. Then for every measurable `F ≥ 0` of the first point and
the offset, `𝔼 ∑^{≠}_{x, y ∈ N} F(x, y - x) / (ρ(x) ρ(y)) = ∫ ∫ F(x, h) 𝒦(dh) μ(dx)`, the pair
weight being read as `0` where `ρ(x) ρ(y) = 0`. -/
theorem lintegral_pairSum_mul_pairWeight [SigmaFinite μ] [SigmaFinite 𝒦] (hμ : μ ≠ 0)
    (hN : Measurable N) (hρ : Measurable ρ)
    (h𝒦 : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B)
    {F : G → G → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    ∫⁻ ω, pairSum (N ω : Measure G) (fun x y ↦ F x (y - x) * pairWeight ρ x y) ∂P =
      ∫⁻ x, ∫⁻ h, F x h ∂𝒦 ∂μ := by
  have h := lintegral_prod (μ := μ) (ν := 𝒦) _ hF.aemeasurable
  rw [prod_eq_reweightedPairMeasure hμ hN hρ h𝒦, lintegral_reweightedPairMeasure hN hρ hF] at h
  simpa only [uncurry_apply_pair] using h

end Disintegration

end TauCeti
