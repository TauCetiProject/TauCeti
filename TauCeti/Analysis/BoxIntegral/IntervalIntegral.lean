/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-dimensional box integrals and interval integrals

`TauCeti.BoxIntegral.intervalBox` realizes a nondegenerate real interval as a box on `Fin 1`,
and every box on `Fin 1` is the interval box of its endpoints
(`BoxIntegral.Box.eq_intervalBox_lower_upper`). The volume weights in an integral sum
are interval lengths (`BoxIntegral.TaggedPrepartition.integralSum_volume_fin_one`).
The intervals of a Henstock prepartition subordinate to a gauge contain their tags and extend
from them by at most the gauge (`BoxIntegral.TaggedPrepartition.IsHenstock.bounds_fin_one`).
`BoxIntegral.Box.exists_radius_norm_sum_sub_le_of_continuousWithinAt` bounds the
error on sufficiently fine Henstock prepartitions with a common tag.
`BoxIntegral.Box.exists_gauge_norm_sum_sub_le_of_hasDerivWithinAt` controls the error
when the integrand is the derivative of the primitive at each tag within the interval.
For a Bochner integrable function, the box integral agrees with its interval integral for
any non-Riemann integration parameters, in particular Henstock–Kurzweil parameters.
-/

public section

open MeasureTheory Set

open BoxIntegral

namespace TauCeti.BoxIntegral

/-- The one-dimensional box corresponding to the half-open interval `(a, b]`. -/
def intervalBox (a b : ℝ) (hab : a < b) : Box (Fin 1) :=
  ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab⟩

@[simp]
theorem intervalBox_lower (a b : ℝ) (hab : a < b) (i : Fin 1) :
    (intervalBox a b hab).lower i = a := (rfl)

@[simp]
theorem intervalBox_upper (a b : ℝ) (hab : a < b) (i : Fin 1) :
    (intervalBox a b hab).upper i = b := (rfl)

@[simp]
theorem mem_intervalBox {a b : ℝ} {hab : a < b} {x : Fin 1 → ℝ} :
    x ∈ intervalBox a b hab ↔ x 0 ∈ Ioc a b := by
  simp [Box.mem_def, intervalBox]

@[simp]
theorem mem_Icc_intervalBox {a b : ℝ} {hab : a < b} {x : Fin 1 → ℝ} :
    x ∈ Box.Icc (intervalBox a b hab) ↔ x 0 ∈ Icc a b := by
  simp [Box.Icc_def, intervalBox, Pi.le_def]

/-- Evaluation at the sole coordinate identifies the interval box with a real interval. -/
theorem coe_intervalBox (a b : ℝ) (hab : a < b) :
    (intervalBox a b hab : Set (Fin 1 → ℝ)) =
      (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) ⁻¹' Ioc a b := by
  ext x
  simp [MeasurableEquiv.piUnique]

/-- The interval box `(a, b]` has volume `b - a`. -/
@[simp]
theorem volume_real_intervalBox (a b : ℝ) (hab : a < b) :
    volume.real (intervalBox a b hab : Set (Fin 1 → ℝ)) = b - a := by
  simp [measureReal_def]

/-- Almost-everywhere equality on a real interval pulls back to its one-dimensional box. -/
theorem ae_eq_intervalBox {E : Type*} {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc a b)] g) :
    (fun x : Fin 1 → ℝ ↦ f (x 0)) =ᵐ[volume.restrict (intervalBox a b hab)]
      (fun x ↦ g (x 0)) := by
  rw [coe_intervalBox]
  exact ((volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).restrict_preimage
    measurableSet_Ioc).quasiMeasurePreserving.ae_eq_comp h

/-- Interval-box inclusion is exactly the pair of endpoint inequalities. -/
@[simp]
theorem intervalBox_le_intervalBox_iff {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    intervalBox c d hcd ≤ intervalBox a b hab ↔ a ≤ c ∧ d ≤ b := by
  simp [Box.le_iff_bounds, intervalBox, Pi.le_def]

/-- A one-dimensional box is the interval box of its endpoints. -/
theorem _root_.BoxIntegral.Box.eq_intervalBox_lower_upper (J : Box (Fin 1)) :
    J = intervalBox (J.lower 0) (J.upper 0) (J.lower_lt_upper 0) :=
  Box.ext fun x => by simp [Box.mem_def, Fin.forall_fin_one]

/-- Splitting at an interior point gives the lower interval box. -/
theorem splitLower_intervalBox (hac : a < c) (hcb : c < b) :
    (intervalBox a b (hac.trans hcb)).splitLower 0 c =
      (intervalBox a c hac : WithBot (Box (Fin 1))) := by
  rw [← Box.withBotCoe_inj]
  ext x
  simp only [Box.coe_splitLower, Box.coe_coe, mem_inter_iff, mem_ofPred_eq, Box.mem_coe,
    mem_intervalBox, mem_Ioc]
  grind

/-- Splitting at an interior point gives the upper interval box. -/
theorem splitUpper_intervalBox (hac : a < c) (hcb : c < b) :
    (intervalBox a b (hac.trans hcb)).splitUpper 0 c =
      (intervalBox c b hcb : WithBot (Box (Fin 1))) := by
  rw [← Box.withBotCoe_inj]
  ext x
  simp only [Box.coe_splitUpper, Box.coe_coe, mem_inter_iff, mem_ofPred_eq, Box.mem_coe,
    mem_intervalBox, mem_Ioc]
  grind

/-- The boxes of a prepartition of a one-dimensional box give intervals with pairwise disjoint
interiors. -/
theorem _root_.BoxIntegral.Prepartition.pairwiseDisjoint_Ioo_fin_one {I : Box (Fin 1)}
    (π : Prepartition I) :
    (π.boxes : Set (Box (Fin 1))).PairwiseDisjoint fun J ↦ Ioo (J.lower 0) (J.upper 0) := by
  intro J hJ K hK hJK
  refine disjoint_left.2 fun t htJ htK ↦ ?_
  have hmem {L : Box (Fin 1)} (ht : t ∈ Ioo (L.lower 0) (L.upper 0)) : (fun _ ↦ t) ∈ L :=
    L.mem_def.2 (Fin.forall_fin_one.2 (Ioo_subset_Ioc_self ht))
  exact disjoint_left.1 (π.disjoint_coe_of_mem hJ hK hJK) (hmem htJ) (hmem htK)

/-- The endpoint differences of `G` telescope over a partition of a one-dimensional box. -/
theorem _root_.BoxIntegral.Prepartition.IsPartition.sum_sub_lower_upper_fin_one
    {A : Type*} [AddCommGroup A] {I : Box (Fin 1)} {π : Prepartition I}
    (hπ : π.IsPartition) (G : ℝ → A) :
    (∑ J ∈ π.boxes, (G (J.lower 0) - G (J.upper 0))) = G (I.lower 0) - G (I.upper 0) := by
  let A₀ := BoxAdditiveMap.upperSubLower (n := 0) I 0 (fun x _ ↦ -G x)
    (fun x ↦ BoxAdditiveMap.ofMapSplitAdd (fun _ ↦ -G x) _ (fun _ _ i ↦ Fin.elim0 i))
    -- This unfolds `BoxAdditiveMap.ofMapSplitAdd`, which has no coercion lemma in Mathlib.
    (fun _ _ _ ↦ rfl)
  have hA₀ (J : Box (Fin 1)) : A₀ J = G (J.lower 0) - G (J.upper 0) := calc
    A₀ J = -G (J.upper 0) - -G (J.lower 0) := BoxAdditiveMap.upperSubLower_apply ..
    _ = _ := neg_sub_neg _ _
  simpa only [hA₀] using A₀.sum_partition_boxes le_rfl hπ

/-- On a one-dimensional box, the volume-weighted integral sum is the Riemann sum with weights
given by the lengths of the subintervals. -/
theorem _root_.BoxIntegral.TaggedPrepartition.integralSum_volume_fin_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Box (Fin 1)} (π : TaggedPrepartition I) (f : ℝ → E) :
    integralSum (fun x ↦ f (x 0)) BoxAdditiveMap.volume π =
      ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) • f (π.tag J 0) := by
  simp only [integralSum, BoxAdditiveMap.volume_apply, Fin.prod_univ_one]

/-- Each interval `(c, d]` of a Henstock prepartition of a one-dimensional box, subordinate to a
gauge `r`, lies between the endpoints of that box, and its tag `t` satisfies `c ≤ t ≤ d`,
`t - c ≤ r t` and `d - t ≤ r t`. -/
theorem _root_.BoxIntegral.TaggedPrepartition.IsHenstock.bounds_fin_one {I J : Box (Fin 1)}
    {π : TaggedPrepartition I} {r : (Fin 1 → ℝ) → Ioi (0 : ℝ)} (hH : π.IsHenstock)
    (hs : π.IsSubordinate r) (hJ : J ∈ π) :
    I.lower 0 ≤ J.lower 0 ∧ J.upper 0 ≤ I.upper 0 ∧
      π.tag J 0 ∈ Icc (J.lower 0) (J.upper 0) ∧
      π.tag J 0 - J.lower 0 ≤ r (π.tag J) ∧ J.upper 0 - π.tag J 0 ≤ r (π.tag J) := by
  have hle := Box.le_iff_bounds.1 (π.le_of_mem hJ)
  have ht := hH J hJ
  rw [Box.Icc_def] at ht
  have hdist {z : Fin 1 → ℝ} (hz : z ∈ Box.Icc J) : |z 0 - π.tag J 0| ≤ r (π.tag J) :=
    (dist_le_pi_dist z (π.tag J) 0).trans (Metric.mem_closedBall.1 (hs J hJ hz))
  exact ⟨hle.1 0, hle.2 0, ⟨ht.1 0, ht.2 0⟩, (abs_sub_le_iff.1 (hdist J.lower_mem_Icc)).2,
    (abs_sub_le_iff.1 (hdist J.upper_mem_Icc)).1⟩

open Metric in
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f G : ℝ → E} in
/-- Continuity of `G` within a box at `c` gives a positive radius at which the constant gauge
controls the Riemann-sum error on Henstock prepartitions tagged only at `c`. -/
theorem _root_.BoxIntegral.Box.exists_radius_norm_sum_sub_le_of_continuousWithinAt
    (I : Box (Fin 1)) {c : ℝ}
    (hG : ContinuousWithinAt G (Icc (I.lower 0) (I.upper 0)) c) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Ioi (0 : ℝ), ∀ π : TaggedPrepartition I,
      π.IsHenstock → π.IsSubordinate (fun _ ↦ r) → (∀ J ∈ π, π.tag J 0 = c) →
      ‖∑ J ∈ π.boxes,
        ((J.upper 0 - J.lower 0) • f (π.tag J 0) - (G (J.upper 0) - G (J.lower 0)))‖ ≤ ε := by
  let D (x : ℝ) := (x - c) • f c - (G x - G c)
  have hlin : Continuous (fun x : ℝ ↦ (x - c) • f c) := by fun_prop
  have hD : ContinuousWithinAt D (Icc (I.lower 0) (I.upper 0)) c :=
    hlin.continuousWithinAt.sub (hG.sub continuousWithinAt_const)
  obtain ⟨d, hd, hclose⟩ := Metric.continuousWithinAt_iff.1 hD (ε / 4) (by positivity)
  have hDc : D c = 0 := by simp [D]
  refine ⟨⟨d / 2, half_pos hd⟩, fun π hH hs ht ↦ ?_⟩
  have hc : π.boxes.card ≤ 2 := by
    have htags J (hJ : J ∈ π.boxes) : π.tag J = fun _ ↦ c :=
      funext fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ ht J hJ
    simpa only [Finset.filter_true_of_mem htags, Fintype.card_fin, pow_one] using
      hH.card_filter_tag_eq_le (fun _ ↦ c)
  refine (norm_sum_le_of_le π.boxes (n := fun _ ↦ ε / 2) fun J hJ ↦ ?_).trans ?_
  · have hbound {z : Fin 1 → ℝ} (hz : z ∈ Box.Icc J) : ‖D (z 0)‖ ≤ ε / 4 := by
      have hzI : z ∈ Box.Icc I := Box.le_iff_Icc.1 (π.le_of_mem hJ) hz
      have hm : z 0 ∈ Icc (I.lower 0) (I.upper 0) := ⟨hzI.1 0, hzI.2 0⟩
      have hd' : dist (z 0) c ≤ d / 2 := ht J hJ ▸
        (dist_le_pi_dist z (π.tag J) 0).trans (mem_closedBall.mp (hs J hJ hz))
      simpa only [hDc, dist_zero_right] using (hclose hm (hd'.trans_lt (by linarith))).le
    rw [ht J hJ]
    have he : (J.upper 0 - J.lower 0) • f c - (G (J.upper 0) - G (J.lower 0)) =
        D (J.upper 0) - D (J.lower 0) := by
      simp only [D, sub_smul]; abel
    rw [he]
    apply (norm_sub_le _ _).trans
    linarith [hbound J.upper_mem_Icc, hbound J.lower_mem_Icc]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc' : (π.boxes.card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f G : ℝ → E} in
/-- On sufficiently fine Henstock prepartitions tagged where `G` has derivative `f` within
the interval, the Riemann sum of `f` approximates the sum of the increments of `G`. -/
theorem _root_.BoxIntegral.Box.exists_gauge_norm_sum_sub_le_of_hasDerivWithinAt
    (I : Box (Fin 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : (Fin 1 → ℝ) → Ioi (0 : ℝ), ∀ π : TaggedPrepartition I,
      π.IsHenstock → π.IsSubordinate r →
      (∀ J ∈ π, HasDerivWithinAt G (f (π.tag J 0)) (Icc (I.lower 0) (I.upper 0)) (π.tag J 0)) →
      ‖∑ J ∈ π.boxes,
        ((J.upper 0 - J.lower 0) • f (π.tag J 0) - (G (J.upper 0) - G (J.lower 0)))‖ ≤ ε := by
  let S := Icc (I.lower 0) (I.upper 0)
  let c := ε / (I.upper 0 - I.lower 0)
  have hlen := sub_pos.2 (I.lower_lt_upper 0)
  have hc : 0 < c := div_pos hε hlen
  -- Allocate error in proportion to length, using the derivative at each tag.
  have hδ (x : ℝ) : ∃ δ > 0, HasDerivWithinAt G (f x) S x →
      ∀ y ∈ S, |y - x| ≤ δ → ‖G y - G x - (y - x) • f x‖ ≤ c * |y - x| := by
    by_cases hx : HasDerivWithinAt G (f x) S x
    · obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
        (eventually_nhdsWithin_iff.1 (hx.isLittleO.def hc))
      exact ⟨δ, hδ, fun _ y hy hd ↦ h (Metric.mem_closedBall.2 hd) hy⟩
    · exact ⟨1, one_pos, fun h ↦ (hx h).elim⟩
  choose δ hδ hG using hδ
  refine ⟨fun x ↦ ⟨δ (x 0), hδ _⟩, fun π hH hs ht ↦ ?_⟩
  have hJ (J : Box (Fin 1)) (hJ : J ∈ π.boxes) :
      ‖(J.upper 0 - J.lower 0) • f (π.tag J 0) - (G (J.upper 0) - G (J.lower 0))‖ ≤
        c * (J.upper 0 - J.lower 0) := by
    obtain ⟨ha, hb, ⟨hlt, htu⟩, hl, hu⟩ := hH.bounds_fin_one hs hJ
    have h₁ := hG _ (ht J hJ) (J.upper 0) ⟨ha.trans (J.lower_le_upper 0), hb⟩
      (by rwa [abs_of_nonneg (sub_nonneg.2 htu)])
    have h₂ := hG _ (ht J hJ) (J.lower 0) ⟨ha, (J.lower_le_upper 0).trans hb⟩
      (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlt)])
    rw [abs_of_nonneg (sub_nonneg.2 htu)] at h₁
    rw [abs_sub_comm (J.lower 0), abs_of_nonneg (sub_nonneg.2 hlt)] at h₂
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans ?_))
    · congr 1
      simp only [sub_smul]
      abel
    · exact le_of_eq (by ring)
  refine (norm_sum_le_of_le _ hJ).trans ?_
  rw [← Finset.mul_sum]
  have hsum := sum_sub_le_of_pairwiseDisjoint_Ioo (s := π.boxes)
    (I := fun J ↦ (J.lower 0, J.upper 0)) (I.lower_le_upper 0)
    (fun J hJ ↦ by
      obtain ⟨hl, hu, -⟩ := hH.bounds_fin_one hs hJ
      exact ⟨hl, J.lower_le_upper 0, hu⟩) π.pairwiseDisjoint_Ioo_fin_one
  exact (mul_le_mul_of_nonneg_left hsum hc.le).trans_eq (div_mul_cancel₀ _ hlen.ne')

variable {E : Type*} [TopologicalSpace E] [ENormedAddMonoid E]

/-- Integrability on an interval is equivalent to integrability on its interval box. -/
theorem integrableOn_intervalBox_iff {a b : ℝ} (hab : a < b) {f : ℝ → E} :
    IntegrableOn (fun x : Fin 1 → ℝ ↦ f (x 0)) (intervalBox a b hab) ↔
      IntervalIntegrable f volume a b := by
  simp only [coe_intervalBox, IntervalIntegrable, Ioc_eq_empty_of_le hab.le,
    integrableOn_empty, and_true]
  exact (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.piUnique _).measurableEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Bochner integral on an interval box is the usual oriented interval integral. -/
theorem setIntegral_intervalBox {a b : ℝ} (hab : a < b) (f : ℝ → E) :
    (∫ x in (intervalBox a b hab : Set (Fin 1 → ℝ)), f (x 0)) = ∫ x in a..b, f x := by
  rw [coe_intervalBox, intervalIntegral.integral_of_le hab.le]
  exact (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.piUnique _).measurableEmbedding f _

end TauCeti.BoxIntegral

open TauCeti.BoxIntegral in
/-- Every Bochner integrable function has the same non-Riemann box integral on `Fin 1`. -/
theorem IntervalIntegrable.hasBoxIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (hab : a < b) (l : BoxIntegral.IntegrationParams) (hl : l.bRiemann = false) :
    BoxIntegral.HasIntegral (TauCeti.BoxIntegral.intervalBox a b hab) l (fun x ↦ f (x 0))
      BoxIntegral.BoxAdditiveMap.volume (∫ x in a..b, f x) := by
  rw [← TauCeti.BoxIntegral.setIntegral_intervalBox hab]
  exact ((TauCeti.BoxIntegral.integrableOn_intervalBox_iff hab).2 hf).hasBoxIntegral l hl
