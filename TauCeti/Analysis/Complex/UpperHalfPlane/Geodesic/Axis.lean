/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

/-!
# Dilations along an axis and their ideal endpoints

Conjugating a dilation by a frame shifts the unit-speed parameter of the corresponding
geodesic line. A nonzero shift fixes exactly the two ideal endpoints. An element exchanging
the standard endpoints `0` and `∞` squares to the identity.

## Main results

* `conj_dilation_smul_geodesicLine` gives the signed shift along the framed axis.
* `fixedBy_dilation` and `fixedBy_conj_dilation` compute the ideal fixed points.
* `sq_eq_one_of_smul_zero_eq_infty_of_smul_infty_eq_zero` gives the square of an endpoint exchange.
-/

public section

open Matrix.SpecialLinearGroup (dilation dilation_add)
open MulAction
open TauCeti (pslS pslS_mul_self)
open scoped MatrixGroups OnePoint Pointwise

namespace TauCeti.UpperHalfPlane

/-- Conjugating a dilation by `p` shifts the signed arclength parameter on `geodesicLine p`. -/
theorem conj_dilation_smul_geodesicLine (p : PSL(2, ℝ)) (s t : ℝ) :
    (p * ↑(dilation s) * p⁻¹) • geodesicLine p t = geodesicLine p (s + t) := by
  rw [smul_geodesicLine, inv_mul_cancel_right, geodesicLine_mul_dilation]

/-- The ideal fixed points of a nontrivial dilation are `0` and `∞`. -/
theorem fixedBy_dilation {s : ℝ} (hs : s ≠ 0) :
    fixedBy (OnePoint ℝ) (↑(dilation s) : PSL(2, ℝ)) = {((0 : ℝ) : OnePoint ℝ), ∞} := by
  ext x
  rw [mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff, dilation_smul_eq_self_iff hs]

/-- The ideal fixed points of a nontrivial conjugated dilation are its axis endpoints. -/
theorem fixedBy_conj_dilation (p : PSL(2, ℝ)) {s : ℝ} (hs : s ≠ 0) :
    fixedBy (OnePoint ℝ) (p * ↑(dilation s) * p⁻¹) = {p • ((0 : ℝ) : OnePoint ℝ), p • ∞} := by
  rw [← smul_fixedBy, fixedBy_dilation hs, Set.smul_set_insert, Set.smul_set_singleton]

/-- A projective transformation exchanging the ideal points `0` and `∞` squares to the
identity. -/
theorem sq_eq_one_of_smul_zero_eq_infty_of_smul_infty_eq_zero {k : PSL(2, ℝ)}
    (h₀ : k • ((0 : ℝ) : OnePoint ℝ) = ∞) (h₁ : k • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) :
    k ^ 2 = 1 := by
  obtain ⟨s, hs⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty (k := k * pslS)
    (by rw [mul_smul, pslS_smul_zero, h₁]) (by rw [mul_smul, pslS_smul_infty, h₀])
  have hk : k = ↑(dilation s) * pslS := by
    rw [← hs, mul_assoc, pslS_mul_self, mul_one]
  calc
    k ^ 2 = (↑(dilation s) : PSL(2, ℝ)) * (pslS * ↑(dilation s) * pslS) := by
      simp only [hk, pow_two, mul_assoc]
    _ = ↑(dilation (s + -s)) := by
      rw [pslS_mul_dilation_mul_pslS, dilation_add, QuotientGroup.mk_mul]
    _ = 1 := by simp

end TauCeti.UpperHalfPlane
