/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The Fricke–Klein invariant and Vieta moves

For a commutative ring `R` the Fricke–Klein invariant is
`κ(x, y, z) = x² + y² + z² − x y z − 2`. This file records the invariance of `κ` under
permutations of its arguments and under the Vieta moves
`(x, y, z) ↦ (x, y, x y − z)`, `(x, y, z) ↦ (x, x z − y, z)` and
`(x, y, z) ↦ (y z − x, y, z)`, and derives the corresponding invariance of the trace of a
commutator in `SL₂(R)` under inversions, interchange and Nielsen moves.

These are the "remaining forms used downstream" listed in
`SurfaceGroupCharacterVarieties` §0.2: the Fricke identity itself is
`Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two`.

## Main results

* `TauCeti.frickeKappa`: the Fricke–Klein invariant.
* `TauCeti.frickeKappa_perm`: invariance under all permutations of the arguments.
* `TauCeti.frickeKappa_vieta_*`, `TauCeti.frickeKappa_nielsen_*`: Vieta and Nielsen moves.
* `TauCeti.trace_commutatorElement_eq_frickeKappa`: the Fricke identity written with `κ`.
* `TauCeti.trace_commutatorElement_inv_*` and `trace_commutatorElement_nielsen_*`:
  invariance of the commutator trace under inversions and Nielsen moves.
-/

public section

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- The Fricke–Klein invariant `κ(x, y, z) = x² + y² + z² − x y z − 2`. -/
def frickeKappa (x y z : R) : R := x ^ 2 + y ^ 2 + z ^ 2 - x * y * z - 2

/-- The Fricke–Klein invariant is invariant under every permutation of its arguments. -/
theorem frickeKappa_perm (v : Fin 3 → R) (σ : Equiv.Perm (Fin 3)) :
    frickeKappa (v (σ 0)) (v (σ 1)) (v (σ 2)) = frickeKappa (v 0) (v 1) (v 2) := by
  have hsq : (v (σ 0)) ^ 2 + (v (σ 1)) ^ 2 + (v (σ 2)) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [← Fin.sum_univ_three (fun i => (v (σ i)) ^ 2),
      ← Fin.sum_univ_three (fun i => (v i) ^ 2)]
    exact Fintype.sum_equiv σ _ _ (fun i => rfl)
  have hprod : (v (σ 0)) * (v (σ 1)) * (v (σ 2)) = (v 0) * (v 1) * (v 2) := by
    rw [← Fin.prod_univ_three (fun i => v (σ i)), ← Fin.prod_univ_three (fun i => v i)]
    exact Fintype.prod_equiv σ _ _ (fun i => rfl)
  simp only [frickeKappa, hsq, hprod]

/-- The Vieta move in the third coordinate: `κ(x, y, x y − z) = κ(x, y, z)`. -/
theorem frickeKappa_vieta_third (x y z : R) :
    frickeKappa x y (x * y - z) = frickeKappa x y z := by
  simp only [frickeKappa]
  ring

/-- The Vieta move in the second coordinate: `κ(x, x z − y, z) = κ(x, y, z)`. -/
theorem frickeKappa_vieta_second (x y z : R) :
    frickeKappa x (x * z - y) z = frickeKappa x y z := by
  simp only [frickeKappa]
  ring

/-- The Vieta move in the first coordinate: `κ(y z − x, y, z) = κ(x, y, z)`. -/
theorem frickeKappa_vieta_first (x y z : R) :
    frickeKappa (y * z - x) y z = frickeKappa x y z := by
  simp only [frickeKappa]
  ring

/-- The trace triple `(x, y, z) ↦ (x, z, x z − y)` of the Nielsen move
`(A, B) ↦ (A, A B)` leaves `κ` unchanged. -/
theorem frickeKappa_nielsen_right (x y z : R) :
    frickeKappa x z (x * z - y) = frickeKappa x y z := by
  simp only [frickeKappa]
  ring

/-- The trace triple `(x, y, z) ↦ (z, y, y z − x)` of the Nielsen move
`(A, B) ↦ (A B, B)` leaves `κ` unchanged. -/
theorem frickeKappa_nielsen_left (x y z : R) :
    frickeKappa z y (y * z - x) = frickeKappa x y z := by
  simp only [frickeKappa]
  ring

/-- **Fricke's commutator trace identity**, written with `frickeKappa`: for `A, B ∈ SL₂(R)`,
`tr ⁅A, B⁆ = κ(tr A, tr B, tr (A B))`. -/
theorem trace_commutatorElement_eq_frickeKappa (A B : SL(2, R)) :
    ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      frickeKappa ((A : Matrix (Fin 2) (Fin 2) R).trace)
        ((B : Matrix (Fin 2) (Fin 2) R).trace)
        (((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) := by
  rw [Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two, frickeKappa]

/-- The commutator trace is unchanged when the second argument is inverted (the Vieta move in the
third trace coordinate). -/
theorem trace_commutatorElement_inv_right (A B : SL(2, R)) :
    ((⁅A, B⁻¹⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_commutatorElement_eq_frickeKappa, trace_commutatorElement_eq_frickeKappa,
    Matrix.SpecialLinearGroup.trace_mul_inv_fin_two,
    Matrix.SpecialLinearGroup.trace_inv_fin_two B]
  exact frickeKappa_vieta_third (R := R) _ _ _

/-- The commutator trace is unchanged when the first argument is inverted. -/
theorem trace_commutatorElement_inv_left (A B : SL(2, R)) :
    ((⁅A⁻¹, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_commutatorElement_eq_frickeKappa, trace_commutatorElement_eq_frickeKappa,
    Matrix.SpecialLinearGroup.trace_inv_fin_two,
    Matrix.SpecialLinearGroup.trace_inv_mul_fin_two]
  exact frickeKappa_vieta_third (R := R) _ _ _

/-- The commutator trace is unchanged when both arguments are inverted. -/
theorem trace_commutatorElement_inv_inv (A B : SL(2, R)) :
    ((⁅A⁻¹, B⁻¹⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_commutatorElement_eq_frickeKappa, trace_commutatorElement_eq_frickeKappa,
    Matrix.SpecialLinearGroup.trace_inv_fin_two,
    Matrix.SpecialLinearGroup.trace_inv_fin_two,
    Matrix.SpecialLinearGroup.trace_inv_mul_inv_fin_two]

/-- The commutator trace is unchanged by interchanging the two arguments. -/
theorem trace_commutatorElement_swap (A B : SL(2, R)) :
    ((⁅B, A⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  have h : (⁅B, A⁆ : SL(2, R)) = (⁅A, B⁆ : SL(2, R))⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [h, Matrix.SpecialLinearGroup.trace_inv_fin_two]

/-- The commutator trace is unchanged by the Nielsen move `B ↦ A B`. -/
theorem trace_commutatorElement_nielsen_right (A B : SL(2, R)) :
    ((⁅A, A * B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_commutatorElement_eq_frickeKappa (A := A) (B := A * B),
    trace_commutatorElement_eq_frickeKappa,
    show A * (A * B) = A ^ 2 * B by rw [← mul_assoc, ← sq]]
  rw [Matrix.SpecialLinearGroup.trace_sq_mul_fin_two]
  exact frickeKappa_nielsen_right (R := R) _ _ _

/-- The commutator trace is unchanged by the Nielsen move `A ↦ A B`. -/
theorem trace_commutatorElement_nielsen_left (A B : SL(2, R)) :
    ((⁅A * B, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [trace_commutatorElement_eq_frickeKappa (A := A * B) (B := B),
    trace_commutatorElement_eq_frickeKappa,
    show A * B * B = A * B ^ 2 by rw [mul_assoc, ← sq]]
  have h : ((A * B ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((B ^ 2 * A : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
    simp only [SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm]
  have hBA : ((B * A : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
    simp only [SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm]
  rw [h, Matrix.SpecialLinearGroup.trace_sq_mul_fin_two, hBA]
  exact frickeKappa_nielsen_left (R := R) _ _ _

end TauCeti
