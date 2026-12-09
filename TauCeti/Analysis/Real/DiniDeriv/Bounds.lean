/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.DiniDeriv.Basic

/-!
# Bounds of Dini derivatives

The suprema and infima of the one-sided Dini derivatives on an interval equal those of its
secant slopes. These formulas are in `EReal`, so they also cover unbounded difference quotients
and empty intervals. The right supremum formulas require only lower semicontinuity, and the
right infimum formulas require only upper semicontinuity.

## References

- A. M. Bruckner, *Differentiation of Real Functions*, Chapter IV, Theorem 1.2.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Real

/-- The supremum of the lower right Dini derivative equals the supremum of secant slopes
for a lower semicontinuous function on a closed interval. -/
theorem iSup_lowerRightDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨆ x : Ico a b, lowerRightDini f x) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm ?_ (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
  · calc
      (⨆ x : Ico a b, lowerRightDini f x) ≤ ⨆ x : Ico a b, upperRightDini f x :=
        iSup_mono fun x ↦ lowerRightDini_le_upperRightDini f x
      _ = _ := iSup_upperRightDini_eq_iSup_slope hf
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ico_slope_le_lowerRightDini
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact hs.trans (le_iSup (fun t : Ico a b ↦ lowerRightDini f t)
      ⟨z, x.property.1.trans hz.1, hz.2.trans_le y.property.2⟩)

/-- The infimum of the upper right Dini derivative equals the infimum of secant slopes
for an upper semicontinuous function on a closed interval. -/
theorem iInf_upperRightDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ico a b, upperRightDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  have hneg {ι : Type} (u : ι → EReal) : -(⨆ i, u i) = ⨅ i, -u i :=
    EReal.negOrderIso.map_iSup u
  have h := congrArg Neg.neg (iSup_lowerRightDini_eq_iSup_slope hf.neg)
  simpa only [lowerRightDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    hneg, neg_neg] using h

/-- The infimum of the lower right Dini derivative equals the infimum of secant slopes
for an upper semicontinuous function on a closed interval. -/
theorem iInf_lowerRightDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ico a b, lowerRightDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  have hneg {ι : Type} (u : ι → EReal) : -(⨆ i, u i) = ⨅ i, -u i :=
    EReal.negOrderIso.map_iSup u
  have h := congrArg Neg.neg (iSup_upperRightDini_eq_iSup_slope hf.neg)
  simpa only [upperRightDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    hneg, neg_neg] using h

/-- Reflection exchanges the upper right and the negative lower left Dini derivatives. -/
@[simp] theorem upperRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini (fun t ↦ f (-t)) x = -lowerLeftDini f (-x) := by
  have hmap : map Neg.neg (𝓝[>] x) = 𝓝[<] (-x) := Filter.neg_nhdsGT
  rw [upperRightDini_def, lowerLeftDini_def, ← hmap, ← liminf_comp]
  rw [← EReal.limsup_neg]
  congr 1
  ext y
  simp only [Pi.neg_apply, Function.comp_apply, slope_def_field, ← EReal.coe_neg]
  congr 1
  rw [neg_sub_neg, ← div_neg, neg_sub]

/-- Reflection exchanges the lower right and the negative upper left Dini derivatives. -/
@[simp] theorem lowerRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini (fun t ↦ f (-t)) x = -upperLeftDini f (-x) := by
  have h := congrArg Neg.neg (upperRightDini_comp_neg (-f) x)
  simpa only [Pi.neg_apply, ← Pi.neg_def, upperRightDini_neg, lowerLeftDini_neg,
    neg_neg, neg_inj] using h

/-- Reflection exchanges the upper left and the negative lower right Dini derivatives. -/
@[simp] theorem upperLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini (fun t ↦ f (-t)) x = -lowerRightDini f (-x) := by
  have h := congrArg Neg.neg (lowerRightDini_comp_neg (fun t ↦ f (-t)) (-x))
  simpa only [neg_neg] using h.symm

/-- Reflection exchanges the lower left and the negative upper right Dini derivatives. -/
@[simp] theorem lowerLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini (fun t ↦ f (-t)) x = -upperRightDini f (-x) := by
  have h := congrArg Neg.neg (upperRightDini_comp_neg (fun t ↦ f (-t)) (-x))
  simpa only [neg_neg] using h.symm

/-- A secant of a lower semicontinuous function on `[x, y]` has slope at least the upper left
Dini derivative somewhere in `(x, y]`. -/
theorem exists_mem_Ioc_upperLeftDini_le_slope {f : ℝ → ℝ} {x y : ℝ}
    (hf : LowerSemicontinuousOn f (Icc x y)) (hxy : x < y) :
    ∃ z ∈ Ioc x y, upperLeftDini f z ≤ (slope f x y : EReal) := by
  have hg : LowerSemicontinuousOn (fun t ↦ f (-t)) (Icc (-y) (-x)) :=
    hf.comp continuous_neg.continuousOn (by intro t ht; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨z, hz, hs⟩ := exists_mem_Ico_slope_le_lowerRightDini hg (neg_lt_neg hxy)
  refine ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
  rw [lowerRightDini_comp_neg] at hs
  have hslope : slope (fun t ↦ f (-t)) (-y) (-x) = -slope f x y := by
    simp only [slope_def_field, neg_neg, neg_sub_neg, ← neg_sub (f y) (f x), neg_div]
  rw [hslope, EReal.coe_neg] at hs
  exact EReal.neg_le_neg_iff.mp hs

/-- The infimum of the lower left Dini derivative equals the infimum of secant slopes
for a lower semicontinuous function on a closed interval. -/
theorem iInf_lowerLeftDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨅ z : Ioc a b, lowerLeftDini f z) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ le_iInf fun y ↦ ?_) (le_iInf fun z ↦ ?_)
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ioc_upperLeftDini_le_slope
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact (iInf_le (fun t : Ioc a b ↦ lowerLeftDini f t)
      ⟨z, x.property.1.trans_lt hz.1, hz.2.trans y.property.2⟩).trans
        ((lowerLeftDini_le_upperLeftDini f z).trans hs)
  · rw [lowerLeftDini_def]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [Ico_mem_nhdsLT z.property.1] with t ht
    exact (iInf_le_of_le (⟨t, ht.1, ht.2.trans_le z.property.2⟩ : Ico a b)
      (iInf_le _ (⟨z, ht.2, z.property.2⟩ : Ioc t b))).trans_eq
        (congrArg (fun r : ℝ ↦ (r : EReal)) (slope_comm f t z))

/-- The infimum of the upper left Dini derivative equals the infimum of secant slopes
for a lower semicontinuous function on a closed interval. -/
theorem iInf_upperLeftDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨅ z : Ioc a b, upperLeftDini f z) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ le_iInf fun y ↦ ?_) ?_
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ioc_upperLeftDini_le_slope
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact (iInf_le (fun t : Ioc a b ↦ upperLeftDini f t)
      ⟨z, x.property.1.trans_lt hz.1, hz.2.trans y.property.2⟩).trans hs
  · rw [← iInf_lowerLeftDini_eq_iInf_slope hf]
    exact iInf_mono fun z ↦ lowerLeftDini_le_upperLeftDini f z

/-- The supremum of the upper left Dini derivative equals the supremum of secant slopes
for an upper semicontinuous function on a closed interval. -/
theorem iSup_upperLeftDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨆ z : Ioc a b, upperLeftDini f z) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  have hneg {ι : Type} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, -u i :=
    EReal.negOrderIso.map_iInf u
  have h := congrArg Neg.neg (iInf_lowerLeftDini_eq_iInf_slope hf.neg)
  simpa only [lowerLeftDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    hneg, neg_neg] using h

/-- The supremum of the lower left Dini derivative equals the supremum of secant slopes
for an upper semicontinuous function on a closed interval. -/
theorem iSup_lowerLeftDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨆ z : Ioc a b, lowerLeftDini f z) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  have hneg {ι : Type} (u : ι → EReal) : -(⨅ i, u i) = ⨆ i, -u i :=
    EReal.negOrderIso.map_iInf u
  have h := congrArg Neg.neg (iInf_upperLeftDini_eq_iInf_slope hf.neg)
  simpa only [upperLeftDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    hneg, neg_neg] using h

end TauCeti.Real
