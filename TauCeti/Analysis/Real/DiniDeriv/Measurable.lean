/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv

/-!
# Measurability of Dini derivatives

The four one-sided Dini derivatives of an almost everywhere measurable real function are
almost everywhere measurable. The secant suprema used to compute an upper Dini derivative
are lower semicontinuous in the base point and its height when these vary independently.
Evaluating them at height `f x` therefore only requires measurability of `f` in the base point.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., CRM Monograph Series 5,
  American Mathematical Society, 1994, Chapter IV, Theorem 2.1.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Real

-- A fixed second point of the secant witnesses a strict lower bound on an open set of
-- base points and heights. The supremum can thus range over all second points.
private theorem aemeasurable_iSup_slope_Ioo {μ : Measure ℝ} {f a b : ℝ → ℝ}
    (hf : AEMeasurable f μ) (ha : Continuous a) (hb : Continuous b)
    (hside : ∀ x, x ≤ a x ∨ b x ≤ x) :
    AEMeasurable (fun x ↦ ⨆ y ∈ Ioo (a x) (b x), (slope f x y : EReal)) μ := by
  have hlsc : LowerSemicontinuous (fun p : ℝ × ℝ ↦
      ⨆ y ∈ Ioo (a p.1) (b p.1), (((f y - p.2) / (y - p.1) : ℝ) : EReal)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    apply isOpen_iff_mem_nhds.2
    intro p hp
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff] at hp
    obtain ⟨y, hy, hr⟩ := hp
    let s : Set (ℝ × ℝ) := {q | y ∈ Ioo (a q.1) (b q.1)}
    have hs : IsOpen s := (isOpen_lt (ha.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const (hb.comp continuous_fst))
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦
        (((f y - q.2) / (y - q.1) : ℝ) : EReal)) s :=
      continuous_coe_real_ereal.comp_continuousOn <|
        (continuous_const.sub continuous_snd).continuousOn.div
          (continuous_const.sub continuous_fst).continuousOn fun q hq ↦
            sub_ne_zero.mpr ((hside q.1).elim (fun h ↦ (h.trans_lt hq.1).ne')
              (fun h ↦ (hq.2.trans_le h).ne))
    filter_upwards [(hcont.isOpen_inter_preimage hs isOpen_Ioi).mem_nhds ⟨hy, hr⟩]
      with q hq
    simp only [mem_preimage, mem_Ioi, lt_iSup_iff]
    exact ⟨y, hq.1, hq.2⟩
  simpa only [slope_def_field, Function.comp_def, id_eq] using
    hlsc.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hf)

private theorem aemeasurable_limsup_slope {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f μ) {l : ℝ → Filter ℝ} {a b : ℕ → ℝ → ℝ}
    (h_basis : ∀ x, (l x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ Ioo (a n x) (b n x)))
    (ha : ∀ n, Continuous (a n)) (hb : ∀ n, Continuous (b n))
    (hside : ∀ n x, x ≤ a n x ∨ b n x ≤ x) :
    AEMeasurable (fun x ↦ limsup (fun y ↦ (slope f x y : EReal)) (l x)) μ := by
  have h_eq (x : ℝ) : limsup (fun y ↦ (slope f x y : EReal)) (l x) =
      ⨅ n, ⨆ y ∈ Ioo (a n x) (b n x), (slope f x y : EReal) := by
    rw [(h_basis x).limsup_eq_iInf_iSup]
    simp only [iInf_true]
  simp_rw [h_eq]
  exact AEMeasurable.iInf fun n ↦ aemeasurable_iSup_slope_Ioo hf (ha n) (hb n) (hside n)

/-- All four one-sided Dini derivatives of an almost everywhere measurable real function
are almost everywhere measurable for the same measure. For Lebesgue measure this is
Bruckner's measurability theorem. -/
theorem aemeasurable_dini {μ : Measure ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (upperRightDini f) μ ∧ AEMeasurable (lowerRightDini f) μ ∧
      AEMeasurable (upperLeftDini f) μ ∧ AEMeasurable (lowerLeftDini f) μ := by
  let r (n : ℕ) : ℝ := 1 / (↑n + 1)
  have hr (n : ℕ) : 0 < r n := by
    dsimp [r]
    positivity
  have hright {g : ℝ → ℝ} (hg : AEMeasurable g μ) : AEMeasurable (upperRightDini g) μ := by
    rw [show upperRightDini g = _ from funext (upperRightDini_def g)]
    refine aemeasurable_limsup_slope (a := fun _ x ↦ x) (b := fun n x ↦ x + r n) hg
      (fun x ↦ ?_) (fun _ ↦ continuous_id) (fun _ ↦ continuous_id.add continuous_const)
      (fun _ _ ↦ Or.inl le_rfl)
    exact (nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ (Ioi x)).congr
      (fun _ ↦ Iff.rfl) fun n _ ↦ by
        rw [Real.ball_eq_Ioo, Ioo_inter_Ioi, max_eq_right (sub_le_self x (hr n).le)]
  have hleft {g : ℝ → ℝ} (hg : AEMeasurable g μ) : AEMeasurable (upperLeftDini g) μ := by
    rw [show upperLeftDini g = _ from funext (upperLeftDini_def g)]
    refine aemeasurable_limsup_slope (a := fun n x ↦ x - r n) (b := fun _ x ↦ x) hg
      (fun x ↦ ?_) (fun _ ↦ continuous_id.sub continuous_const) (fun _ ↦ continuous_id)
      (fun _ _ ↦ Or.inr le_rfl)
    exact (nhdsWithin_hasBasis Metric.nhds_basis_ball_inv_nat_succ (Iio x)).congr
      (fun _ ↦ Iff.rfl) fun n _ ↦ by
        rw [Real.ball_eq_Ioo, Ioo_inter_Iio, min_eq_right (le_add_of_nonneg_right (hr n).le)]
  refine ⟨hright hf, ?_, hleft hf, ?_⟩
  · exact (hright (g := -f) hf.neg).neg.congr
      (Eventually.of_forall fun x ↦ by simp [upperRightDini_neg])
  · exact (hleft (g := -f) hf.neg).neg.congr
      (Eventually.of_forall fun x ↦ by simp [upperLeftDini_neg])

end TauCeti.Real
