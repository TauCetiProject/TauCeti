/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Compression
public import TauCeti.NoncommutativeGeometry.FredholmModule.IndexPairing

/-!
# Degenerate Fredholm modules

A Fredholm module `(H, π, F)` is *degenerate* when `F` commutes exactly with the representation
and `F² = 1`. Degenerate modules pair trivially with K-theory: the compressions of `F` defining the
index pairings are then invertible, so their indices vanish.

Only the idempotent or unit being paired is involved, so the statements assume no more than
that. The even statement (`EvenFredholmModule.indexPairing_eq_zero_of_commute`) assumes that `F`
commutes with `π(e)` and that `F² π(e) = π(e)`, at the idempotent `e` alone. The odd statement
(`FredholmModule.oddIndexPairing_eq_zero_of_commute`) assumes `F² = 1` and that `F` commutes with
`π(u)` and with `π(1)`.

## Main results

* `TauCeti.EvenFredholmModule.indexPairing_eq_zero_of_commute`,
  `TauCeti.FredholmModule.oddIndexPairing_eq_zero_of_commute`: degenerate modules pair to zero.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter IV, §1.
* N. Higson, J. Roe, *Analytic K-Homology*, Oxford Mathematical Monographs (2000), §8.2.
-/

public section

namespace TauCeti

open ContinuousLinearMap

variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `E` and `P` be commuting idempotents and let `F` commute with `E`, with `F² E = E`. If `F`
carries the range of `Q` into that of `P`, in the form `F Q = P F`, then `F (E Q) F (E P) = E P`. -/
private theorem mul_mul_mul_mul_eq {R : Type*} [Ring R] {E F P Q : R} (hE : IsIdempotentElem E)
    (hP : IsIdempotentElem P) (hEP : Commute E P) (hFE : Commute F E) (hFF : F * F * E = E)
    (hFQ : F * Q = P * F) : F * (E * Q) * F * (E * P) = E * P :=
  calc F * (E * Q) * F * (E * P) = E * (F * Q) * F * E * P := by
        rw [← mul_assoc F E Q, hFE.eq]
        simp only [mul_assoc]
    _ = E * P * (F * F * E) * P := by
        rw [hFQ]
        simp only [mul_assoc]
    _ = E * P := by
        rw [hFF, mul_assoc E P E, ← hEP.eq, ← mul_assoc, hE.eq, mul_assoc, hP.eq]

namespace EvenFredholmModule

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] (M : EvenFredholmModule A H)

/-- **Degenerate even modules pair to zero.** If the operator `F` of an even Fredholm module
commutes with `π(e)` and `F² π(e) = π(e)`, then the compression
`π(e) F π(e) : π(e) H⁺ → π(e) H⁻` is invertible, so the index pairing with the idempotent `e`
vanishes. -/
theorem indexPairing_eq_zero_of_commute {e : A} (he : IsIdempotentElem e)
    (hc : Commute M.operator (M.rep e)) (hF : M.operator * M.operator * M.rep e = M.rep e) :
    M.indexPairing e = 0 := by
  have hE := he.map M.rep
  rw [indexPairing_eq_index, indexCompression_eq_compress]
  refine index_compress_eq_zero (S := M.operator) ?_ ?_
  · have h := mul_mul_mul_mul_eq hE (isIdempotentElem_halfOneAdd ℂ M.grading_mul_grading)
      (commute_halfOneAdd ℂ (M.commute_grading_rep e)).symm hc hF
      M.operator_mul_halfOneAdd_neg_grading
    have hp := M.isIdempotentElem_rep_mul_halfOneAdd_grading he
    simpa only [← mul_def, ← mul_assoc] using
      (congrArg (fun x ↦ M.rep e * halfOneAdd ℂ M.grading * x) h).trans hp.eq
  · have h := mul_mul_mul_mul_eq hE (isIdempotentElem_halfOneAdd_neg ℂ M.grading_mul_grading)
      (commute_halfOneAdd ℂ (M.commute_grading_rep e).neg_left).symm hc hF
      M.operator_mul_halfOneAdd_grading
    have hq := M.isIdempotentElem_rep_mul_halfOneAdd_neg_grading he
    simpa only [← mul_def, ← mul_assoc] using
      (congrArg (fun x ↦ M.rep e * halfOneAdd ℂ (-M.grading) * x) h).trans hq.eq

end EvenFredholmModule

namespace FredholmModule

variable [Semiring A] [Module ℂ A] [Star A] (M : FredholmModule A H)

/-- **Degenerate modules pair to zero.** If the operator `F` of a Fredholm module squares to `1`
and commutes with `π(u)` and with `π(1)`, then the compression `P (π(u) + 1 - π(1)) P` is
invertible, so the odd index pairing with the unit `u` vanishes. -/
theorem oddIndexPairing_eq_zero_of_commute (hF : M.operator * M.operator = 1) {u : Aˣ}
    (hu : Commute M.operator (M.rep u)) (h₁ : Commute M.operator (M.rep 1)) :
    M.oddIndexPairing u = 0 := by
  have hP : IsIdempotentElem (halfOneAdd ℂ M.operator) := isIdempotentElem_halfOneAdd ℂ hF
  -- `P = (1 + F) / 2` commutes with `U = π(u) + 1 - π(1)`, hence with its inverse.
  have hPU : Commute (halfOneAdd ℂ M.operator) (M.unitizedRep u) := by
    refine commute_halfOneAdd ℂ ?_
    rw [unitizedRep_apply]
    exact hu.add_right ((Commute.one_right _).sub_right h₁)
  have hPV : Commute (halfOneAdd ℂ M.operator) (M.unitizedRep ↑u⁻¹) := by
    simpa using Commute.units_inv_right (u := Units.map M.unitizedRep u) hPU
  rw [oddIndexPairing_eq_index, oddIndexCompression_eq_compress]
  refine index_compress_eq_zero (S := M.unitizedRep ↑u⁻¹) ?_ ?_
  · simp only [← mul_def]
    rw [← mul_assoc _ (M.unitizedRep u), hPU.eq, mul_assoc (M.unitizedRep u), hP.eq,
      ← mul_assoc (M.unitizedRep ↑u⁻¹), ← map_mul, Units.inv_mul, map_one, one_mul, hP.eq]
  · simp only [← mul_def]
    rw [← mul_assoc _ (M.unitizedRep ↑u⁻¹), hPV.eq, mul_assoc (M.unitizedRep ↑u⁻¹), hP.eq,
      ← mul_assoc (M.unitizedRep u), ← map_mul, Units.mul_inv, map_one, one_mul, hP.eq]

end FredholmModule

end TauCeti
