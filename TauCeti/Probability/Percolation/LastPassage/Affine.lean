/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Semidiscrete
import Mathlib.Data.Fintype.Fin
import TauCeti.Order.SuccPred.Iterate

/-!
# Semidiscrete last passage across affine lines

A path can spend the whole time on a line of maximum slope. Splitting at an intermediate
point preserves the value precisely when each leg of positive duration can still do this.
-/

public section

open Order

namespace TauCeti.LastPassage

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [PredOrder ι]
  {j k l : ι} {x y z : ℝ}

/-- Across affine lines the passage value is elapsed time times the maximum slope
in the closed interval of available lines, independently of their intercepts. -/
theorem semidiscreteValue_affine (c b : ι → ℝ) (hxy : x ≤ y) (hlk : l ≤ k) :
    semidiscreteValue (fun i t ↦ c i * t + b i) (x, k) (y, l) =
      (Finset.Icc l k).sup' (Finset.nonempty_Icc.mpr hlk) c * (y - x) := by
  rw [semidiscreteValue_add_const (fun i t ↦ c i * t) b, semidiscreteValue_def,
    value_linear (fun j ↦ c (pred^[j] k)) hxy]
  congr 1
  simp only [← image_pred_iterate_range hlk, ← Finset.image_fin_univ, Finset.sup'_image,
    Finset.sup'_univ_eq_ciSup, Function.comp_def]

/-- Equality in composition across affine lines. Each leg must have access to the global
maximum slope unless it takes zero time. The two legs may use different maximizing lines. -/
theorem semidiscreteValue_affine_add_eq_iff (c b : ι → ℝ)
    (hxy : x ≤ y) (hyz : y ≤ z) (hlj : l ≤ j) (hjk : j ≤ k) :
    let f := fun i t ↦ c i * t + b i
    let M := (Finset.Icc l k).sup' (Finset.nonempty_Icc.mpr (hlj.trans hjk)) c
    semidiscreteValue f (x, k) (y, j) + semidiscreteValue f (y, j) (z, l) =
      semidiscreteValue f (x, k) (z, l) ↔
      (M = (Finset.Icc j k).sup' (Finset.nonempty_Icc.mpr hjk) c ∨ y = x) ∧
      (M = (Finset.Icc l j).sup' (Finset.nonempty_Icc.mpr hlj) c ∨ z = y) := by
  intro f M
  let A := (Finset.Icc j k).sup' (Finset.nonempty_Icc.mpr hjk) c
  let B := (Finset.Icc l j).sup' (Finset.nonempty_Icc.mpr hlj) c
  have hA : A ≤ M := Finset.sup'_mono c (Finset.Icc_subset_Icc hlj le_rfl) _
  have hB : B ≤ M := Finset.sup'_mono c (Finset.Icc_subset_Icc le_rfl hjk) _
  unfold f
  rw [semidiscreteValue_affine c b hxy hjk, semidiscreteValue_affine c b hyz hlj,
    semidiscreteValue_affine c b (hxy.trans hyz) (hlj.trans hjk)]
  have h : A * (y - x) + B * (z - y) = M * (z - x) ↔
      (M - A) * (y - x) + (M - B) * (z - y) = 0 := by
    constructor <;> intro he <;> linarith
  rw [h, add_eq_zero_iff_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hxy))
    (mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hyz))]
  simp only [mul_eq_zero, sub_eq_zero, A, B]

end TauCeti.LastPassage
