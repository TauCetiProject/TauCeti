/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.LusinN
import Mathlib.Topology.Connected.HausdorffMeasure
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.JordanDecomposition

/-!
# ACG* is VBG* together with property (N)

The Banach–Zarecki theorem says that a continuous function of bounded variation with Lusin's
property (N) is absolutely continuous. This file proves the analogue for the restricted classes: if
`F` is continuous on an order-connected set `J` and `E ⊆ J` is closed, then `F` is `ACG*` on `E` if
and only if it is `VBG*` on `E` and has property (N) on `E`.

The main step concerns a bounded set `P` on which the restricted variation of `F` is finite. If `F`
has property (N) on the closure of `P`, then `F` is `AC*` on `P`: the oscillation of `F` on an
interval `[c, d]` with endpoints in `P` is at most the integral over `[c, d]` of a fixed function
with finite integral. On the closure of `P` this function is the absolute derivative of a function
of locally bounded variation which agrees with `F` there up to a countable set. On each interval
complementary to the closure it is constant, with integral the measure of the image of that
interval; these measures are summable since the restricted variation is finite.

## Main results

* `TauCeti.AbsContStarOn.of_hasLusinN`: finite restricted variation on a bounded set `P` and
  property (N) on the closure of `P` give `AC*` on `P`;
* `TauCeti.isACGStarOn_iff_isVBGStarOn_and_hasLusinN`: on a closed set, `ACG*` is `VBG*` together
  with property (N).

## References

* B. S. Thomson, *Real Functions*, LNM 1170, Springer 1985, Theorem (45.3), p. 106,
  characterization (ii).
* S. Saks, *Theory of the Integral*, Chapter VII.
-/

public section

namespace TauCeti

open Set Filter MeasureTheory Topology
open scoped ENNReal

variable {F : ℝ → ℝ} {E J P : Set ℝ}

/-- If `F` has bounded variation on a bounded set `P`, is continuous on the closure of `P` and has
property (N) there, then the images of the subsets of the closure are controlled by a function with
finite integral: the absolute derivative of a difference of monotone functions which agrees with
`F` on `P`. -/
private theorem exists_volume_image_le_lintegral (hP : Bornology.IsBounded P)
    (hF : ContinuousOn F (closure P)) (hV : BoundedVariationOn F P)
    (hN : HasLusinN F (closure P)) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ≠ ∞ ∧
      ∀ s ⊆ closure P, volume (F '' s) ≤ ∫⁻ x in s, g x := by
  -- `F` agrees on `P` with a difference `G` of monotone functions on the line
  obtain ⟨p, q, hp, hq, hFG⟩ := hV.exists_monotone_eqOn_sub
  set G : ℝ → ℝ := p - q
  have hG : LocallyBoundedVariationOn G univ :=
    (hp.monotoneOn univ).locallyBoundedVariationOn.sub
      (hq.monotoneOn univ).locallyBoundedVariationOn
  -- off a countable set `D`, the two functions agree on the closure of `P`
  set D := {x | ¬ ContinuousAt p x} ∪ {x | ¬ ContinuousAt q x}
  have hD : D.Countable := hp.countable_not_continuousAt.union hq.countable_not_continuousAt
  have hFG' : EqOn F G (closure P \ D) := by
    rintro x ⟨hx, hxD⟩
    simp only [D, mem_union, mem_ofPred_eq, not_or, not_not] at hxD
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hF x hx).mono_left (nhdsWithin_mono x subset_closure))
      ((hxD.1.sub hxD.2).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono hFG)
  obtain ⟨a, ha⟩ := hP.closure.bddBelow
  obtain ⟨b, hb⟩ := hP.closure.bddAbove
  have hab : closure P ⊆ Icc a b := fun x hx ↦ ⟨ha hx, hb hx⟩
  refine ⟨(Icc a b).indicator fun x ↦ ‖deriv G x‖ₑ,
    (measurable_deriv G).eNorm.indicator measurableSet_Icc, ?_, fun s hs ↦ ?_⟩
  · rw [lintegral_indicator measurableSet_Icc]
    refine ne_top_of_le_ne_top ?_ (lintegral_enorm_deriv_le_eVariationOn G a b)
    rw [← univ_inter (Icc a b)]
    exact hG a b (mem_univ a) (mem_univ b)
  · have hsD : volume (F '' s) ≤ volume (G '' (s \ D)) := by
      rw [← (hFG'.mono (sdiff_subset_sdiff_left hs)).image_eq]
      calc volume (F '' s) ≤ volume (F '' (s \ D) ∪ F '' D) := measure_mono <| by
            rw [← image_union, sdiff_union_self]
            exact image_mono subset_union_left
        _ ≤ volume (F '' (s \ D)) + volume (F '' D) := measure_union_le _ _
        _ = volume (F '' (s \ D)) := by rw [(hD.image F).measure_zero, add_zero]
    refine hsD.trans ((((hN.mono (sdiff_subset.trans hs)).congr
      (hFG'.mono (sdiff_subset_sdiff_left hs))).volume_image_le_lintegral_enorm_deriv
        (ae_restrict_of_ae hG.ae_differentiableAt)).trans ?_)
    rw [setLIntegral_indicator measurableSet_Icc, inter_eq_right.2 (hs.trans hab)]
    exact lintegral_mono_set sdiff_subset

/-- An order-connected set which contains a point of `[c, d]` but neither `c` nor `d` lies in
`[c, d]`. -/
private theorem subset_Icc_of_notMem {S : Set ℝ} (hS : S.OrdConnected) {c d x : ℝ} (hc : c ∉ S)
    (hd : d ∉ S) (hx : x ∈ S) (hxcd : x ∈ Icc c d) : S ⊆ Icc c d := fun _ hy ↦
  ⟨le_of_not_gt fun h ↦ hc (hS.out hy hx ⟨h.le, hxcd.1⟩),
    le_of_not_gt fun h ↦ hd (hS.out hx hy ⟨hxcd.2, h.le⟩)⟩

/-- The oscillations of `F` on finitely many order-connected sets which avoid `P`, and are separated
by points of `P` from each other and on both sides, sum to at most the restricted variation of `F`
on `P`. -/
private theorem sum_ediam_image_le_eVariationStarOn {ι : Type*} {s : Finset ι} {S : ι → Set ℝ}
    (hne : ∀ i ∈ s, (S i).Nonempty) (hord : ∀ i ∈ s, (S i).OrdConnected)
    (hSP : ∀ i ∈ s, Disjoint (S i) P)
    (hhull : ∀ i ∈ s, ∀ x ∈ S i, ∃ c ∈ P, ∃ d ∈ P, c ≤ x ∧ x ≤ d)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, x ≤ y → ∃ p ∈ P, x ≤ p ∧ p ≤ y) :
    ∑ i ∈ s, Metric.ediam (F '' S i) ≤ eVariationStarOn F P := by
  classical
  choose! x hx using hne
  choose! c hcP d hdP hc hd using fun i hi ↦ hhull i hi (x i) (hx i hi)
  choose! p hpP hp₁ hp₂ using fun i hi j hj hij ↦ hsep i hi j hj hij (x i) (hx i hi) (x j) (hx j hj)
  -- the largest and the smallest of the chosen points of `P` on either side of `x i`
  let L : ι → Finset ℝ := fun i ↦
    insert (c i) ((s.filter fun j ↦ j ≠ i ∧ x j ≤ x i).image fun j ↦ p j i)
  let R : ι → Finset ℝ := fun i ↦
    insert (d i) ((s.filter fun j ↦ i ≠ j ∧ x i ≤ x j).image fun j ↦ p i j)
  have hL (i : ι) (hi : i ∈ s) : ∀ y ∈ L i, y ∈ P ∧ y ≤ x i := by
    simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    rintro y (rfl | ⟨j, ⟨hj, hji, hle⟩, rfl⟩)
    exacts [⟨hcP i hi, hc i hi⟩, ⟨hpP j hj i hi hji hle, hp₂ j hj i hi hji hle⟩]
  have hR (i : ι) (hi : i ∈ s) : ∀ y ∈ R i, y ∈ P ∧ x i ≤ y := by
    simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    rintro y (rfl | ⟨j, ⟨hj, hij, hle⟩, rfl⟩)
    exacts [⟨hdP i hi, hd i hi⟩, ⟨hpP i hi j hj hij hle, hp₁ i hi j hj hij hle⟩]
  let I : ι → ℝ × ℝ := fun i ↦
    ((L i).max' (Finset.insert_nonempty _ _), (R i).min' (Finset.insert_nonempty _ _))
  have hI₁ (i : ι) (hi : i ∈ s) := hL i hi _ ((L i).max'_mem (Finset.insert_nonempty _ _))
  have hI₂ (i : ι) (hi : i ∈ s) := hR i hi _ ((R i).min'_mem (Finset.insert_nonempty _ _))
  -- the set `S i` lies between them, because it is order-connected and avoids `P`
  have hsub (i : ι) (hi : i ∈ s) : S i ⊆ Icc (I i).1 (I i).2 :=
    subset_Icc_of_notMem (hord i hi) (disjoint_right.1 (hSP i hi) (hI₁ i hi).1)
      (disjoint_right.1 (hSP i hi) (hI₂ i hi).1) (hx i hi) ⟨(hI₁ i hi).2, (hI₂ i hi).2⟩
  have hlt (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) (hle : x i ≤ x j) :
      Disjoint (Ioo (I i).1 (I i).2) (Ioo (I j).1 (I j).2) := by
    have h₁ : (I i).2 ≤ p i j := Finset.min'_le _ _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hj, hij, hle⟩)
    have h₂ : p i j ≤ (I j).1 := Finset.le_max' _ _ <| Finset.mem_insert_of_mem <|
      Finset.mem_image_of_mem (fun k ↦ p k j) (Finset.mem_filter.2 ⟨hi, hij, hle⟩)
    exact disjoint_left.2 fun z hz hz' ↦ (hz.2.trans_le (h₁.trans h₂)).not_gt hz'.1
  refine (Finset.sum_le_sum fun i hi ↦ Metric.ediam_mono (image_mono (hsub i hi))).trans
    (sum_ediam_image_Icc_le_eVariationStarOn (fun i hi ↦
      ⟨(hI₁ i hi).1, (hI₂ i hi).1, (hI₁ i hi).2.trans (hI₂ i hi).2⟩) fun i hi j hj hij ↦ ?_)
  rcases le_total (x i) (x j) with h | h
  exacts [hlt i hi j hj hij h, (hlt j hj i hi hij.symm h).symm]

/-- Two points in different components of the complement of the closure of `P`, both lying between
points of `P`, are separated by a point of `P`. -/
private theorem exists_mem_between_of_ne {U : Set ℝ}
    (hU : ∀ x, x ∈ U ↔ (∃ c ∈ P, ∃ d ∈ P, c < x ∧ x < d) ∧ x ∉ closure P)
    {C C' : ConnectedComponents U} (hne : C ≠ C') {x y : ℝ} (hx : x ∈ C.carrierIn)
    (hy : y ∈ C'.carrierIn) (hxy : x ≤ y) : ∃ p ∈ P, x ≤ p ∧ p ≤ y := by
  by_contra! hno
  obtain ⟨⟨c, hc, -, -, hcx, -⟩, hxP⟩ := (hU x).1 (C.carrierIn_subset hx)
  obtain ⟨⟨-, -, d, hd, -, hyd⟩, hyP⟩ := (hU y).1 (C'.carrierIn_subset hy)
  -- otherwise `[x, y]` would lie in `U`, hence in one component
  have hIcc : Icc x y ⊆ U := by
    refine fun z hz ↦ (hU z).2 ⟨⟨c, hc, d, hd, hcx.trans_le hz.1, hz.2.trans_lt hyd⟩, ?_⟩
    rcases hz.1.eq_or_lt with rfl | hxz
    · exact hxP
    rcases hz.2.eq_or_lt with rfl | hzy
    · exact hyP
    intro hzP
    obtain ⟨p, hp, hpP⟩ := mem_closure_iff.1 hzP _ isOpen_Ioo ⟨hxz, hzy⟩
    exact (hno p hpP hp.1.le).not_gt hp.2
  exact hne (ConnectedComponents.eq_of_mem_carrierIn
    (isPreconnected_Icc.subset_carrierIn hIcc (left_mem_Icc.2 hxy) hx (right_mem_Icc.2 hxy)) hy)

/-- Given countably many sets `S i` of positive finite measure and values `v i`, there is a function
whose integral is `∑ i, v i`, and whose integral over any set is at least the sum of the `v i` over
the `S i` contained in it. The sum over these `i` is stated through a function `v' ≤ v`. -/
private theorem exists_lintegral_eq_tsum {ι : Type*} [Countable ι] {S : ι → Set ℝ}
    (hS : ∀ i, MeasurableSet (S i)) (h₀ : ∀ i, volume (S i) ≠ 0) (h : ∀ i, volume (S i) ≠ ∞)
    (v : ι → ℝ≥0∞) :
    ∃ g : ℝ → ℝ≥0∞, ∫⁻ x, g x = ∑' i, v i ∧ ∀ (A : Set ℝ) (v' : ι → ℝ≥0∞),
      (∀ i, v' i ≠ 0 → S i ⊆ A) → (∀ i, v' i ≤ v i) → ∑' i, v' i ≤ ∫⁻ x in A, g x := by
  have hv (i : ι) : v i / volume (S i) * volume (S i) = v i := ENNReal.div_mul_cancel (h₀ i) (h i)
  have hmeas (i : ι) : Measurable ((S i).indicator fun _ ↦ v i / volume (S i)) :=
    measurable_const.indicator (hS i)
  refine ⟨fun x ↦ ∑' i, (S i).indicator (fun _ ↦ v i / volume (S i)) x, ?_, fun A v' hA hv' ↦ ?_⟩
  · rw [lintegral_tsum fun i ↦ (hmeas i).aemeasurable]
    exact tsum_congr fun i ↦ by rw [lintegral_indicator_const (hS i), hv]
  · rw [lintegral_tsum fun i ↦ (hmeas i).aemeasurable]
    refine tsum_le_tsum fun i ↦ ?_
    beta_reduce
    by_cases hi : v' i = 0
    · simp [hi]
    · rw [setLIntegral_indicator (hS i), inter_eq_left.2 (hA i hi), setLIntegral_const, hv]
      exact hv' i

/-- If the restricted variation of `F` on `P` is finite, then the image under `F` of the part of
`[c, d]` outside the closure of `P`, for `c` and `d` in `P`, is controlled by a function with finite
integral. -/
private theorem exists_volume_image_sdiff_closure_le_lintegral (hV : eVariationStarOn F P ≠ ∞) :
    ∃ g : ℝ → ℝ≥0∞, ∫⁻ x, g x ≠ ∞ ∧
      ∀ c ∈ P, ∀ d ∈ P, volume (F '' (Icc c d \ closure P)) ≤ ∫⁻ x in Icc c d, g x := by
  -- `U` is the union of the bounded intervals complementary to the closure of `P`
  set U : Set ℝ := (⋃ c ∈ P, ⋃ d ∈ P, Ioo c d) \ closure P
  have hU : IsOpen U := (isOpen_biUnion fun c _ ↦ isOpen_biUnion fun d _ ↦ isOpen_Ioo).sdiff
    isClosed_closure
  have hmemU {x : ℝ} : x ∈ U ↔ (∃ c ∈ P, ∃ d ∈ P, c < x ∧ x < d) ∧ x ∉ closure P := by
    simp only [U, Set.mem_sdiff, mem_iUnion, mem_Ioo, exists_prop]
  have := hU.countable_connectedComponents
  have hSU (C : ConnectedComponents U) : C.carrierIn ⊆ U := C.carrierIn_subset
  have hSo (C : ConnectedComponents U) : IsOpen C.carrierIn := hU.isOpen_carrierIn C
  have hSord (C : ConnectedComponents U) : C.carrierIn.OrdConnected :=
    C.isPreconnected_carrierIn.ordConnected
  have hSP (C : ConnectedComponents U) : Disjoint C.carrierIn P :=
    disjoint_left.2 fun x hx hxP ↦ (hSU C hx).2 (subset_closure hxP)
  -- a component meeting `[c, d]` is contained in it
  have hsub {c d x : ℝ} (hc : c ∈ P) (hd : d ∈ P) {C : ConnectedComponents U}
      (hx : x ∈ C.carrierIn) (hxcd : x ∈ Icc c d) : C.carrierIn ⊆ Icc c d :=
    subset_Icc_of_notMem (hSord C) (disjoint_right.1 (hSP C) hc) (disjoint_right.1 (hSP C) hd) hx
      hxcd
  have hvol (C : ConnectedComponents U) : volume C.carrierIn ≠ ∞ := by
    obtain ⟨x, hx⟩ := C.carrierIn_nonempty
    obtain ⟨⟨c, hc, d, hd, hcx, hxd⟩, -⟩ := hmemU.1 (hSU C hx)
    exact ne_top_of_le_ne_top (by simp) (measure_mono (hsub hc hd hx ⟨hcx.le, hxd.le⟩))
  obtain ⟨g, hg, hgA⟩ := exists_lintegral_eq_tsum (fun C ↦ (hSo C).measurableSet)
    (fun C ↦ ((hSo C).measure_pos volume C.carrierIn_nonempty).ne') hvol
    fun C ↦ volume (F '' C.carrierIn)
  refine ⟨g, ?_, fun c hc d hd ↦ ?_⟩
  · rw [hg]
    refine ne_top_of_le_ne_top hV (CompleteLattice.summable.tsum_le_of_sum_le fun s ↦ ?_)
    refine (Finset.sum_le_sum fun C _ ↦ Real.volume_le_diam _).trans
      (sum_ediam_image_le_eVariationStarOn (S := fun C : ConnectedComponents U ↦ C.carrierIn)
        (fun C _ ↦ C.carrierIn_nonempty) (fun C _ ↦ hSord C) (fun C _ ↦ hSP C)
        (fun C _ x hx ↦ ?_) fun C _ C' _ hCC' x hx y hy hxy ↦
          exists_mem_between_of_ne (fun _ ↦ hmemU) hCC' hx hy hxy)
    obtain ⟨⟨c, hc, d, hd, hcx, hxd⟩, -⟩ := hmemU.1 (hSU C hx)
    exact ⟨c, hc, d, hd, hcx.le, hxd.le⟩
  · have hcover : F '' (Icc c d \ closure P) ⊆
        ⋃ C : ConnectedComponents U, F '' (C.carrierIn ∩ Icc c d) := by
      rintro _ ⟨x, ⟨hx, hxP⟩, rfl⟩
      have hxU : x ∈ U := hmemU.2 ⟨⟨c, hc, d, hd,
        hx.1.lt_of_ne fun h ↦ hxP (h ▸ subset_closure hc),
        hx.2.lt_of_ne fun h ↦ hxP (h ▸ subset_closure hd)⟩, hxP⟩
      rw [← ConnectedComponents.iUnion_carrierIn (s := U)] at hxU
      obtain ⟨C, hC⟩ := mem_iUnion.1 hxU
      exact mem_iUnion.2 ⟨C, mem_image_of_mem F ⟨hC, hx⟩⟩
    refine (measure_mono hcover).trans ((measure_iUnion_le _).trans
      (hgA _ _ (fun C hC ↦ ?_) fun C ↦ measure_mono (image_mono inter_subset_left)))
    rcases (C.carrierIn ∩ Icc c d).eq_empty_or_nonempty with h | ⟨x, hx, hxcd⟩
    · simp [h] at hC
    · exact hsub hc hd hx hxcd

/-- **Finite restricted variation and property (N) give `AC*`.** Let `P` be a bounded set whose
closure lies in an order-connected set `J` on which `F` is continuous. If the restricted variation
of `F` on `P` is finite and `F` has property (N) on the closure of `P`, then `F` is `AC*` on `P`.
Property (N) on `P` alone does not suffice: the Cantor function has it on the countable set of
endpoints of the complementary intervals of the Cantor set. -/
theorem AbsContStarOn.of_hasLusinN (hJ : J.OrdConnected) (hF : ContinuousOn F J)
    (hP : Bornology.IsBounded P) (hPJ : closure P ⊆ J) (hV : eVariationStarOn F P ≠ ∞)
    (hN : HasLusinN F (closure P)) : AbsContStarOn F P := by
  obtain ⟨g₁, hm, hg₁, h₁⟩ := exists_volume_image_le_lintegral hP (hF.mono hPJ)
    (ne_top_of_le_ne_top hV eVariationOn_le_eVariationStarOn) hN
  obtain ⟨g₂, hg₂, h₂⟩ := exists_volume_image_sdiff_closure_le_lintegral hV
  refine .of_ediam_le_lintegral (g := fun x ↦ g₁ x + g₂ x) ?_ fun c hc d hd _ ↦ ?_
  · rw [lintegral_add_left hm]
    exact ENNReal.add_ne_top.2 ⟨hg₁, hg₂⟩
  have hIcc : Icc c d ⊆ J := hJ.out (hPJ (subset_closure hc)) (hPJ (subset_closure hd))
  calc Metric.ediam (F '' Icc c d) ≤ volume (F '' Icc c d) := by
        -- the image is an interval, so its diameter is its length
        rw [← hausdorffMeasure_real]
        exact (isPreconnected_Icc.image F (hF.mono hIcc)).ediam_le_hausdorffMeasure
    _ ≤ volume (F '' (Icc c d ∩ closure P)) + volume (F '' (Icc c d \ closure P)) := by
        refine (measure_mono ?_).trans (measure_union_le _ _)
        rw [← image_union, inter_union_sdiff]
    _ ≤ (∫⁻ x in Icc c d, g₁ x) + ∫⁻ x in Icc c d, g₂ x :=
        add_le_add ((h₁ _ inter_subset_right).trans (lintegral_mono_set inter_subset_left))
          (h₂ c hc d hd)
    _ = ∫⁻ x in Icc c d, g₁ x + g₂ x := (lintegral_add_left hm _).symm

/-- **`ACG*` is `VBG*` together with property (N).** If `F` is continuous on an order-connected set
`J`, for instance on an interval `[a, b]`, and `E ⊆ J` is closed, then `F` is `ACG*` on `E` if and
only if it is `VBG*` on `E` and has Lusin's property (N) on `E`. -/
theorem isACGStarOn_iff_isVBGStarOn_and_hasLusinN (hJ : J.OrdConnected) (hF : ContinuousOn F J)
    (hE : IsClosed E) (hEJ : E ⊆ J) :
    IsACGStarOn F E ↔ IsVBGStarOn F E ∧ HasLusinN F E := by
  refine ⟨fun h ↦ ⟨h.isVBGStarOn, h.hasLusinN⟩, fun ⟨⟨S, hS, hS'⟩, hN⟩ ↦ ?_⟩
  -- cut the pieces into bounded ones
  refine .of_subset_iUnion (S := fun q : ℕ × ℕ ↦ S q.1 ∩ Metric.closedBall 0 q.2) (hF.mono hEJ)
    (fun x hx ↦ ?_) fun q ↦ ?_
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hS ▸ hx)
    obtain ⟨k, hk⟩ := exists_nat_ge (dist x 0)
    exact mem_iUnion.2 ⟨(n, k), hn, hk⟩
  · have hsub : closure (S q.1 ∩ Metric.closedBall 0 q.2) ⊆ E :=
      closure_minimal (inter_subset_left.trans (hS ▸ subset_iUnion S q.1)) hE
    exact .of_hasLusinN hJ hF (Metric.isBounded_closedBall.subset inter_subset_right)
      (hsub.trans hEJ) (ne_top_of_le_ne_top (hS' q.1) (eVariationStarOn_mono inter_subset_left))
      (hN.mono hsub)

end TauCeti
