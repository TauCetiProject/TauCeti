/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

/-!
# Unipotent elements and their normalizers in dimension two

A nonidentity unipotent on a plane is conjugate to the standard transvection. Its order in
positive characteristic is the characteristic. In this basis the action of a normalizer on
the transvection parameter is given by the ratio of the diagonal entries. This computes
the residual Frobenius constraint for tame unipotent inertia.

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
    have hi : Function.Injective (Matrix.scalar (Fin 2) (α := k)) :=
      fun _ _ ↦ Matrix.scalar_inj.mp
    have hz : IsNilpotent (a - 1) := (IsNilpotent.map_iff hi).mp (by
      rw [map_sub, ha, map_one]
      exact hg)
    apply hne
    apply Units.ext
    rw [← ha, sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hz), map_one, Units.val_one]
  have hc := Matrix.charpoly_add_of_commute_of_isNilpotent (Commute.one_left _) hg
  rw [add_sub_cancel, charpoly_eq_charpoly_iff_fin_two] at hc
  have hu : upperRightHom (1 : k) = TauCeti.jordanGL 1 1 := by
    simp [Units.ext_iff, upperRightHom_apply]
  rw [hu]
  exact TauCeti.isConj_jordanGL_one_of_trace_of_det hns
    (by simp [hc.1]) (by simp [hc.2])

/-- The characteristic power of any unipotent on a plane is the identity. -/
theorem pow_eq_one_of_isNilpotent_sub_one {p : ℕ} [CharP k p]
    (hg : IsNilpotent (g.val - 1)) : g ^ p = 1 := by
  by_cases hne : g = 1
  · rw [hne, one_pow]
  have h := (isConj_upperRightHom_one_of_isNilpotent_sub_one hg hne).pow p
  rwa [← upperRightHom.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    AddChar.map_zero_eq_one, isConj_one_left] at h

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
