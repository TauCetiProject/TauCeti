/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Almost everywhere measurability of secant slopes

A fixed secant endpoint witnesses a strict lower bound on the slope on an open set of base
points and heights. This gives almost everywhere measurability of the slope supremum over
moving intervals and of the slope limsup over filters with countable bases of such intervals.
-/

public section

open Filter MeasureTheory Set

namespace AEMeasurable

/-- The supremum of secant slopes from `x` to points in the open interval `(a x, b x)` is
almost everywhere measurable when `f` is almost everywhere measurable, `a` is upper
semicontinuous, `b` is lower semicontinuous, and the interval lies to one side of `x`. -/
theorem iSup_slope_Ioo {μ : Measure ℝ} {f a b : ℝ → ℝ}
    (hf : AEMeasurable f μ) (ha : UpperSemicontinuous a) (hb : LowerSemicontinuous b)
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
    have hs : IsOpen s := ((ha.comp continuous_fst).isOpen_preimage y).inter
      ((hb.comp continuous_fst).isOpen_preimage y)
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

/-- For an almost everywhere measurable function, the limsup of secant slopes from `x` along a
filter depending on `x` is almost everywhere measurable if the filter has a countable basis of open
intervals with upper semicontinuous left endpoints and lower semicontinuous right endpoints,
each interval lying to one side of `x`. -/
theorem limsup_slope {ι : Type*} [Countable ι] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f μ) {l : ℝ → Filter ℝ} {a b : ι → ℝ → ℝ}
    (h_basis : ∀ x, (l x).HasBasis (fun _ : ι ↦ True) (fun n ↦ Ioo (a n x) (b n x)))
    (ha : ∀ n, UpperSemicontinuous (a n)) (hb : ∀ n, LowerSemicontinuous (b n))
    (hside : ∀ n x, x ≤ a n x ∨ b n x ≤ x) :
    AEMeasurable (fun x ↦ limsup (fun y ↦ (slope f x y : EReal)) (l x)) μ := by
  have h_eq (x : ℝ) : limsup (fun y ↦ (slope f x y : EReal)) (l x) =
      ⨅ n, ⨆ y ∈ Ioo (a n x) (b n x), (slope f x y : EReal) := by
    rw [(h_basis x).limsup_eq_iInf_iSup]
    simp only [iInf_true]
  simp_rw [h_eq]
  exact AEMeasurable.iInf fun n ↦ hf.iSup_slope_Ioo (ha n) (hb n) (hside n)

end AEMeasurable
