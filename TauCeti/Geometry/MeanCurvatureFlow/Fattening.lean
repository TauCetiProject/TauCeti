/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Fattening of set flows

Fattening time only sees positive times. An initial slice with interior therefore matters
for non-fattening even when the fattening time is infinite. For a self-similar expansion,
the time-one slice determines fattening at every positive time.

The conventions follow Chodosh–Daniels-Holgate–Schulze (arXiv:2312.00759, §2.1)
and Hershkovits–White (arXiv:1704.00431, Definition 1).
-/

public noncomputable section

open scoped NNReal ENNReal

namespace TauCeti.MeanCurvatureFlow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set flow fattens at a positive time when the slice has nonempty interior. -/
def FattensAt (F : ℝ≥0 → Set X) (t : ℝ≥0) : Prop :=
  0 < t ∧ (interior (F t)).Nonempty

/-- Non-fattening includes the initial slice. -/
def IsNonFattening (F : ℝ≥0 → Set X) : Prop :=
  ∀ t, interior (F t) = ∅

/-- Instant fattening persists throughout some initial open interval. -/
def FattensInstantly (F : ℝ≥0 → Set X) : Prop :=
  ∃ ε : ℝ≥0, 0 < ε ∧ ∀ t, 0 < t → t < ε → FattensAt F t

/-- Infimum of the positive fattening times, infinite if there are none. -/
def fatteningTime (F : ℝ≥0 → Set X) : ℝ≥0∞ :=
  ⨅ t : {t // FattensAt F t}, (t.val : ℝ≥0∞)

variable {F : ℝ≥0 → Set X} {G : ℝ≥0 → Set Y}

/-- Homeomorphic slices at positive times have the same fattening behavior. -/
theorem fattensAt_iff_of_image {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (e : X ≃ₜ Y) (he : G s = e '' F t) : FattensAt G s ↔ FattensAt F t := by
  simp only [FattensAt, he, ← e.image_interior, Set.image_nonempty, hs, ht]

/-- The threshold lies strictly below a bound exactly when some fat slice precedes it. -/
theorem fatteningTime_lt_iff {a : ℝ≥0∞} :
    fatteningTime F < a ↔ ∃ t, FattensAt F t ∧ (t : ℝ≥0∞) < a := by
  simp [fatteningTime, iInf_lt_iff]

/-- Non-fattening separates into a condition at zero and an infinite threshold. -/
theorem isNonFattening_iff :
    IsNonFattening F ↔ interior (F 0) = ∅ ∧ fatteningTime F = ∞ := by
  constructor
  · intro h
    refine ⟨h 0, by_contra fun hne => ?_⟩
    obtain ⟨t, ht, -⟩ := fatteningTime_lt_iff.mp (lt_top_iff_ne_top.mpr hne)
    exact ht.2.ne_empty (h t)
  · rintro ⟨h₀, htop⟩ t
    obtain rfl | ht := eq_or_ne t 0
    · exact h₀
    by_contra h
    exact (ne_of_lt (fatteningTime_lt_iff.mpr
      ⟨t, ⟨pos_of_ne_zero ht, Set.ne_empty_iff_nonempty.mp h⟩, ENNReal.coe_lt_top⟩)) htop

/-- Instant fattening forces the threshold to vanish. -/
theorem FattensInstantly.fatteningTime_eq_zero (h : FattensInstantly F) :
    fatteningTime F = 0 := by
  obtain ⟨ε, hε, h⟩ := h
  by_contra hn
  obtain ⟨t, ht, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min (pos_of_ne_zero hn) (ENNReal.coe_pos.mpr hε))
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hlt
  exact (lt_irrefl (fatteningTime F)) (fatteningTime_lt_iff.mpr
    ⟨t, h t (ENNReal.coe_pos.mp ht) (ENNReal.coe_lt_coe.mp hb), ha⟩)

/-- A positive time rescaling by a factor (the square of the spatial scale for a
parabolic dilation) multiplies the threshold by that factor, even at infinity. -/
theorem fatteningTime_rescale {c : ℝ≥0} (hc : 0 < c)
    (h : ∀ t, 0 < t → ∃ e : X ≃ₜ Y, G (c * t) = e '' F t) :
    fatteningTime G = c * fatteningTime F := by
  have hs (t : ℝ≥0) (ht : 0 < t) : FattensAt G (c * t) ↔ FattensAt F t := by
    obtain ⟨e, he⟩ := h t ht
    exact fattensAt_iff_of_image (mul_pos hc ht) ht e he
  unfold fatteningTime
  rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top]
  apply le_antisymm
  · refine le_iInf fun t => ?_
    rw [← ENNReal.coe_mul]
    exact iInf_le_of_le ⟨c * t.val, (hs _ t.property.1).mpr t.property⟩ le_rfl
  · refine le_iInf fun t => ?_
    have ht := div_pos t.property.1 hc
    have he := mul_div_cancel₀ t.val hc.ne'
    have hf := (hs _ ht).mp (he.symm ▸ t.property : FattensAt G (c * (t.val / c)))
    refine iInf_le_of_le ⟨_, hf⟩ ?_
    simp only [← ENNReal.coe_mul, he, le_refl]

/-- For a homothetically expanding cone flow it suffices that every positive slice
is a homeomorphic image of the time-one slice. -/
theorem fattensInstantly_iff_fattensAt_one
    (h : ∀ t, 0 < t → ∃ e : X ≃ₜ X, F t = e '' F 1) :
    FattensInstantly F ↔ FattensAt F 1 := by
  have hs (t : ℝ≥0) (ht : 0 < t) : FattensAt F t ↔ FattensAt F 1 := by
    obtain ⟨e, he⟩ := h t ht
    exact fattensAt_iff_of_image ht one_pos e he
  constructor
  · rintro ⟨ε, hε, hf⟩
    obtain ⟨t, ht, hlt⟩ := exists_between hε
    exact (hs t ht).mp (hf t ht hlt)
  · exact fun hf => ⟨1, one_pos, fun t ht _ => (hs t ht).mpr hf⟩

end TauCeti.MeanCurvatureFlow
