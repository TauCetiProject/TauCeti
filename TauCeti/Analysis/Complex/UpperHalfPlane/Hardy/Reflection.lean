/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Hardy spaces of the lower half-plane

The reflected function `z ↦ conj (F (conj z))` transports Hardy membership and norm from one
half-plane to the other. Horizontal slices at opposite heights have equal norms. The point
bound in the lower half-plane uses the distance `-Im z` from the real axis.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

/-- The Hardy norm of a function on the lower half-plane, defined by reflection. -/
def lowerHalfPlaneHardyNorm (p : ℝ≥0∞) (F : ℂ → ℂ) : ℝ≥0∞ :=
  upperHalfPlaneHardyNorm p (fun z ↦ conj (F (conj z)))

/-- The Hardy norm on the lower half-plane equals the upper Hardy norm of the reflection. -/
theorem lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm (p : ℝ≥0∞) (F : ℂ → ℂ) :
    lowerHalfPlaneHardyNorm p F = upperHalfPlaneHardyNorm p (fun z ↦ conj (F (conj z))) :=
  (rfl)

/-- Lower half-plane Hardy membership, defined by reflection into the upper half-plane. -/
def MemLowerHalfPlaneHardy (p : ℝ≥0∞) (F : ℂ → ℂ) : Prop :=
  MemUpperHalfPlaneHardy p (fun z ↦ conj (F (conj z)))

/-- Lower Hardy membership is equivalent to upper Hardy membership of the reflected function. -/
theorem memLowerHalfPlaneHardy_iff_memUpperHalfPlaneHardy (p : ℝ≥0∞) (F : ℂ → ℂ) :
    MemLowerHalfPlaneHardy p F ↔ MemUpperHalfPlaneHardy p (fun z ↦ conj (F (conj z))) :=
  Iff.rfl

/-- Reflection of the lower Hardy norm gives the upper Hardy norm. -/
@[simp] theorem lowerHalfPlaneHardyNorm_conj_conj (p : ℝ≥0∞) (F : ℂ → ℂ) :
    lowerHalfPlaneHardyNorm p (fun z ↦ conj (F (conj z))) = upperHalfPlaneHardyNorm p F := by
  simp [lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm]

/-- Reflection exchanges upper and lower Hardy membership in both directions. -/
@[simp] theorem memLowerHalfPlaneHardy_conj_conj_iff (p : ℝ≥0∞) (F : ℂ → ℂ) :
    MemLowerHalfPlaneHardy p (fun z ↦ conj (F (conj z))) ↔ MemUpperHalfPlaneHardy p F := by
  rw [memLowerHalfPlaneHardy_iff_memUpperHalfPlaneHardy]
  simp

/-- A reflected horizontal slice has the same `L^p` norm as the original slice at the opposite
height. -/
theorem eLpNorm_conj_conj_add_mul_I (p : ℝ≥0∞) (F : ℂ → ℂ) (y : ℝ) :
    eLpNorm (fun x : ℝ ↦ conj (F (conj (x + y * I)))) p =
      eLpNorm (fun x : ℝ ↦ F (x + (-y : ℝ) * I)) p := by
  have he : (fun x : ℝ ↦ conj (F (conj (x + y * I)))) =
      star (fun x : ℝ ↦ F (x + (-y : ℝ) * I)) := by
    funext x
    simp [map_add, map_mul, Complex.conj_I, mul_neg, neg_mul]
  rw [he, eLpNorm_star]

variable {p : ℝ≥0∞} {F : ℂ → ℂ}

/-- The lower Hardy norm is the supremum of horizontal slice norms at negative heights. -/
theorem lowerHalfPlaneHardyNorm_def (p : ℝ≥0∞) (F : ℂ → ℂ) :
    lowerHalfPlaneHardyNorm p F =
      ⨆ (y : ℝ) (_ : y < 0), eLpNorm (fun x : ℝ ↦ F (x + y * I)) p := by
  rw [lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm, upperHalfPlaneHardyNorm_def]
  simp only [eLpNorm_conj_conj_add_mul_I]
  apply le_antisymm
  · refine iSup₂_le fun y hy ↦ ?_
    exact le_iSup₂ (f := fun (y : ℝ) (_ : y < 0) ↦
      eLpNorm (fun x : ℝ ↦ F (x + y * I)) p) (-y) (neg_neg_of_pos hy)
  · refine iSup₂_le fun y hy ↦ ?_
    simpa only [neg_neg] using le_iSup₂ (f := fun (y : ℝ) (_ : 0 < y) ↦
      eLpNorm (fun x : ℝ ↦ F (x + (-y : ℝ) * I)) p) (-y) (neg_pos.mpr hy)

private theorem conj_image_im_neg :
    (starRingEnd ℂ) '' {z : ℂ | z.im < 0} = upperHalfPlaneSet := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w.im < 0 at hw
    simpa only [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq, conj_im, neg_pos] using hw
  · intro hz
    change 0 < z.im at hz
    exact ⟨conj z, by simpa only [mem_ofPred_eq, conj_im, neg_lt_zero] using hz, conj_conj z⟩

/-- Equivalently, lower Hardy functions are holomorphic on the lower half-plane and have finite
lower Hardy norm. -/
theorem memLowerHalfPlaneHardy_iff (p : ℝ≥0∞) (F : ℂ → ℂ) :
    MemLowerHalfPlaneHardy p F ↔
      DifferentiableOn ℂ F {z : ℂ | z.im < 0} ∧ lowerHalfPlaneHardyNorm p F < ∞ := by
  rw [memLowerHalfPlaneHardy_iff_memUpperHalfPlaneHardy, memUpperHalfPlaneHardy_iff,
    lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm, ← conj_image_im_neg,
    differentiableOn_conj_conj_iff]

/-- A lower Hardy function is holomorphic on the lower half-plane. -/
theorem MemLowerHalfPlaneHardy.differentiableOn (hF : MemLowerHalfPlaneHardy p F) :
    DifferentiableOn ℂ F {z : ℂ | z.im < 0} :=
  ((memLowerHalfPlaneHardy_iff p F).mp hF).1

/-- A lower Hardy function has finite lower Hardy norm. -/
theorem MemLowerHalfPlaneHardy.lowerHalfPlaneHardyNorm_lt_top (hF : MemLowerHalfPlaneHardy p F) :
    lowerHalfPlaneHardyNorm p F < ∞ :=
  ((memLowerHalfPlaneHardy_iff p F).mp hF).2

/-- The `L^p` norm of a slice at negative height is bounded by the lower Hardy norm. -/
theorem eLpNorm_le_lowerHalfPlaneHardyNorm (p : ℝ≥0∞) {y : ℝ} (hy : y < 0) :
    eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ lowerHalfPlaneHardyNorm p F := by
  rw [lowerHalfPlaneHardyNorm_def]
  exact le_iSup₂ (f := fun (y : ℝ) (_ : y < 0) ↦ eLpNorm (fun x : ℝ ↦ F (x + y * I)) p) y hy

/-- The lower Hardy norm is at most `C` iff every negative-height slice has norm at most `C`. -/
theorem lowerHalfPlaneHardyNorm_le_iff {C : ℝ≥0∞} :
    lowerHalfPlaneHardyNorm p F ≤ C ↔
      ∀ y : ℝ, y < 0 → eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ C := by
  rw [lowerHalfPlaneHardyNorm_def, iSup₂_le_iff]

/-- A holomorphic function on the lower half-plane with a uniform finite slice bound belongs to
the lower Hardy space. -/
theorem MemLowerHalfPlaneHardy.of_eLpNorm_le (hF : DifferentiableOn ℂ F {z : ℂ | z.im < 0})
    {C : ℝ≥0∞} (hC : C < ∞) (h : ∀ y : ℝ, y < 0 → eLpNorm (fun x : ℝ ↦ F (x + y * I)) p ≤ C) :
    MemLowerHalfPlaneHardy p F :=
  (memLowerHalfPlaneHardy_iff p F).mpr ⟨hF, (lowerHalfPlaneHardyNorm_le_iff.mpr h).trans_lt hC⟩

/-- The lower Hardy norm depends only on the values on the lower half-plane. -/
theorem lowerHalfPlaneHardyNorm_congr {G : ℂ → ℂ} (h : EqOn F G {z : ℂ | z.im < 0}) :
    lowerHalfPlaneHardyNorm p F = lowerHalfPlaneHardyNorm p G := by
  rw [lowerHalfPlaneHardyNorm_def, lowerHalfPlaneHardyNorm_def]
  refine iSup_congr fun y ↦ iSup_congr fun hy ↦
    congrArg (fun g : ℝ → ℂ ↦ eLpNorm g p) (funext fun x ↦ h ?_)
  simpa using hy

/-- Agreement on the lower half-plane preserves lower Hardy membership. -/
theorem MemLowerHalfPlaneHardy.congr {G : ℂ → ℂ} (hF : MemLowerHalfPlaneHardy p F)
    (h : EqOn F G {z : ℂ | z.im < 0}) : MemLowerHalfPlaneHardy p G :=
  (memLowerHalfPlaneHardy_iff p G).mpr ⟨hF.differentiableOn.congr fun _ hz ↦ (h hz).symm,
    lowerHalfPlaneHardyNorm_congr h ▸ hF.lowerHalfPlaneHardyNorm_lt_top⟩

/-- Functions agreeing on the lower half-plane are lower Hardy functions together. -/
theorem memLowerHalfPlaneHardy_congr {G : ℂ → ℂ} (h : EqOn F G {z : ℂ | z.im < 0}) :
    MemLowerHalfPlaneHardy p F ↔ MemLowerHalfPlaneHardy p G :=
  ⟨fun hF ↦ hF.congr h, fun hG ↦ hG.congr h.symm⟩

/-- The zero function has zero lower Hardy norm. -/
@[simp] theorem lowerHalfPlaneHardyNorm_zero (p : ℝ≥0∞) : lowerHalfPlaneHardyNorm p 0 = 0 := by
  have h : (fun z : ℂ ↦ conj ((0 : ℂ → ℂ) (conj z))) = 0 := by
    funext z
    simp
  rw [lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm, h, upperHalfPlaneHardyNorm_zero]

/-- The zero function belongs to the lower Hardy space. -/
theorem memLowerHalfPlaneHardy_zero (p : ℝ≥0∞) : MemLowerHalfPlaneHardy p 0 :=
  (memLowerHalfPlaneHardy_iff p 0).mpr ⟨differentiableOn_const 0, by simp⟩

/-- On each negative-height slice the integral of the `p`th power is at most the `p`th
power of the Hardy norm. -/
theorem lintegral_rpow_eNorm_le_lowerHalfPlaneHardyNorm_rpow {p : ℝ} (hp : 0 < p) {y : ℝ}
    (hy : y < 0) :
    ∫⁻ x : ℝ, ‖F (x + y * I)‖ₑ ^ p ≤ lowerHalfPlaneHardyNorm (ENNReal.ofReal p) F ^ p := by
  have h := lintegral_rpow_eNorm_le_upperHalfPlaneHardyNorm_rpow
    (F := fun z ↦ conj (F (conj z))) hp (neg_pos.mpr hy)
  simpa [lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm, map_add, map_mul,
    Complex.conj_I, mul_neg, neg_mul] using h

/-- The lower Hardy point bound at `z` uses the height `-Im z`. -/
theorem MemLowerHalfPlaneHardy.rpow_norm_le {p : ℝ} (hp : 1 ≤ p)
    (hF : MemLowerHalfPlaneHardy (ENNReal.ofReal p) F) {z : ℂ} (hz : z.im < 0) :
    ‖F z‖ ^ p ≤
      2 * (lowerHalfPlaneHardyNorm (ENNReal.ofReal p) F).toReal ^ p / (π * (-z.im)) := by
  have hU := (memLowerHalfPlaneHardy_iff_memUpperHalfPlaneHardy _ _).mp hF
  simpa [lowerHalfPlaneHardyNorm_eq_upperHalfPlaneHardyNorm] using
    hU.rpow_norm_le hp (z := conj z) (by simpa only [conj_im, neg_pos] using hz)

/-- A nonzero constant does not belong to the lower Hardy space for `0 < p < ∞`. -/
theorem not_memLowerHalfPlaneHardy_const {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {c : ℂ}
    (hc : c ≠ 0) : ¬ MemLowerHalfPlaneHardy p (fun _ ↦ c) := by
  rw [memLowerHalfPlaneHardy_iff_memUpperHalfPlaneHardy]
  exact not_memUpperHalfPlaneHardy_const hp0 hp (by simpa using hc)

end TauCeti
