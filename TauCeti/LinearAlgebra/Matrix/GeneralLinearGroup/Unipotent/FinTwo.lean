/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Commute.Single
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

/-!
# Unipotent elements and their normalizers in dimension two

A nonidentity unipotent on a plane is conjugate to the standard transvection. In this basis
a normalizer acts on the transvection parameter by the ratio of the diagonal entries, and a
unipotent upper triangular matrix is a transvection. This computes the residual Frobenius
constraint for tame unipotent inertia.

We use `TauCeti.isConj_jordanGL_one_of_trace_of_det` for the normal form.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {k : Type*} [Field k] {g : GL (Fin 2) k}

/-- Every nonidentity unipotent in dimension two is conjugate over the ground field to
the standard upper transvection. -/
theorem isConj_upperRightHom_one_of_isNilpotent_sub_one
    (hg : IsNilpotent (g.val - 1)) (hne : g ≠ 1) : IsConj g (upperRightHom 1) := by
  have hns : g.val ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨a, ha⟩
    exact hne (Units.ext (Matrix.eq_one_of_isNilpotent_sub_one_of_commute_single hg
      fun i j _ ↦ ha ▸ (Matrix.scalar_commute a (Commute.all a) _).symm))
  have hc := Matrix.charpoly_add_of_commute_of_isNilpotent (Commute.one_left _) hg
  rw [add_sub_cancel, charpoly_eq_charpoly_iff_fin_two] at hc
  have hu : upperRightHom (1 : k) = TauCeti.jordanGL 1 1 := by
    simp [Units.ext_iff, upperRightHom_apply]
  rw [hu]
  exact TauCeti.isConj_jordanGL_one_of_trace_of_det hns
    (by simp [hc.1]) (by simp [hc.2])

/-- A unipotent upper triangular matrix in dimension two is an upper transvection. -/
theorem eq_upperRightHom_of_isNilpotent_sub_one {R : Type*} [CommRing R] [IsReduced R]
    {g : GL (Fin 2) R} (hg : IsNilpotent (g.val - 1)) (h : g 1 0 = 0) :
    g = upperRightHom (g 0 1) := by
  nontriviality R
  have hc := Matrix.charpoly_add_of_commute_of_isNilpotent (Commute.one_left _) hg
  rw [add_sub_cancel, charpoly_eq_charpoly_iff_fin_two] at hc
  obtain ⟨htr, hdet⟩ := hc
  rw [trace_fin_two, trace_one, Fintype.card_fin] at htr
  rw [det_fin_two, det_one, h, mul_zero, sub_zero] at hdet
  have h0 : g 0 0 = 1 := sub_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination g 0 0 * htr - hdet
  have h1 : g 1 1 = 1 := by simpa [h0] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRightHom_apply, h, h0, h1]

/-- Conjugation takes the standard transvection to the transvection with parameter `q`
exactly for upper triangular matrices of diagonal ratio `q`. -/
theorem conj_upperRightHom_one_eq_iff (g : GL (Fin 2) k) (q : k) :
    g * upperRightHom 1 * g⁻¹ = upperRightHom q ↔
      g 1 0 = 0 ∧ g 0 0 / g 1 1 = q := by
  constructor
  · intro h
    have hc : g 1 0 = 0 := by
      have he := congrArg (fun x : GL (Fin 2) k ↦ x 1 1) (mul_inv_eq_iff_eq_mul.mp h)
      simpa [upperRightHom_apply, Matrix.mul_apply, Fin.sum_univ_two] using he
    rw [upperRightHom_conj_of_upperTriangular hc, mul_one] at h
    exact ⟨hc, injective_upperRightHom h⟩
  · rintro ⟨hc, hr⟩
    rw [upperRightHom_conj_of_upperTriangular hc, mul_one, hr]

end Matrix.GeneralLinearGroup
