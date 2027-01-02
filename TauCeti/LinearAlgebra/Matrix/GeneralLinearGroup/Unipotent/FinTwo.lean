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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

/-!
# Unipotent elements and their normalizers in dimension two

A nonidentity unipotent on a plane is conjugate to the standard transvection. In this basis
a normalizer acts on the transvection parameter by the ratio of the diagonal entries, and a
unipotent upper triangular matrix is a transvection. This computes the residual Frobenius
constraint for tame unipotent inertia. As the transvections generate the special linear group, a
normal subgroup containing a nonidentity unipotent contains every matrix of determinant one.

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

/-- Over any field, a normal subgroup of `GL₂` containing a nonidentity unipotent contains every
matrix of determinant one. If `SL₂` is perfect, this follows from
`Subgroup.normal_iff_le_center_or_ker_det_le`; over the fields with two and three elements it is
not. -/
theorem ker_det_le_of_isNilpotent_sub_one_of_mem {N : Subgroup (GL (Fin 2) k)} [N.Normal]
    (hg : IsNilpotent (g.val - 1)) (hne : g ≠ 1) (hgN : g ∈ N) :
    (det : GL (Fin 2) k →* kˣ).ker ≤ N := by
  -- every elementary matrix is conjugate to `g`, and these generate `SL₂`
  rw [← TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain,
    TauCeti.elementarySubgroup_le_iff]
  intro i j hij a
  rcases eq_or_ne (TauCeti.transvectionUnit hij a) 1 with ha | ha
  · rw [ha]
    exact one_mem _
  have ha2 : IsNilpotent ((TauCeti.transvectionUnit hij a).val - 1) :=
    ⟨2, by rw [TauCeti.coe_transvectionUnit_eq_one_add_single, add_sub_cancel_left, pow_two,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 <| (isConj_upperRightHom_one_of_isNilpotent_sub_one hg hne).trans
    (isConj_upperRightHom_one_of_isNilpotent_sub_one ha2 ha).symm
  exact hc ▸ ‹N.Normal›.conj_mem g hgN c

/-- Over any field, a homomorphism from `GL₂` that is trivial at a matrix `!![1, y; 0, 1]` with
`y ≠ 0` is trivial at every matrix of determinant one. -/
theorem map_eq_one_of_map_upperRightHom_eq_one {M : Type*} [MulOneClass M] (f : GL (Fin 2) k →* M)
    {y : k} (hy : y ≠ 0) (h : f (upperRightHom y) = 1) (hg : g.det = 1) : f g = 1 :=
  ker_det_le_of_isNilpotent_sub_one_of_mem (N := f.ker)
    ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]⟩
    (fun h1 ↦ hy (injective_upperRightHom (h1.trans (AddChar.map_zero_eq_one _).symm))) h hg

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
