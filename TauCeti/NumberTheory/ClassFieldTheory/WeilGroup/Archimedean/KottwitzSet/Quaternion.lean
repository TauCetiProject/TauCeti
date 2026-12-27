/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.TwistedConjugacy
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# The quaternionic cocycle of the real Weil group

For the scalar cocharacter of GL₂, the lift of complex conjugation squares to
the scalar matrix at −1. We construct the resulting crossed cocycle on the whole
Weil group and compute its orbit and stabilizer on complex points.

See Kottwitz, *B(G) for all local and global fields*, §10.2.
-/

public section

noncomputable section

open Matrix
open scoped Quaternion

namespace TauCeti.ClassFieldTheory.WeilGroupReal

local notation "β" => glMapMulAut (Fin 2) ℂ Gal(ℂ/ℝ)
local notation "J" => transvectionWeylElement (A := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
local notation "S" => GeneralLinearGroup.scalar (Fin 2) (R := ℂ)

/-- The crossed cocycle for the Hamilton inner form, with scalar restriction and
the signed Weyl representative at the quaternionic generator. -/
def quaternionCocycle : CrossedCocycle ((β).comp toGalois.toMonoidHom) :=
  .ofSemidirectHom
    (lift (SemidirectProduct.inl.comp S) ⟨J, Complex.conjAe⟩
      (by
        rw [sq]
        ext1
        · change J * β Complex.conjAe J = S (-1)
          apply Units.ext
          ext i k
          fin_cases i <;> fin_cases k <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, coe_transvectionWeylElement_fin_two,
              GeneralLinearGroup.scalar]
        · ext z
          simp)
      fun z ↦ by
        ext1
        · change J * β Complex.conjAe (S z) = S (star z) * β 1 J
          rw [map_one, MulAut.one_apply, GeneralLinearGroup.scalar_commute]
          congr 1
          apply Units.ext
          ext i k
          simp [GeneralLinearGroup.scalar, Matrix.diagonal_apply]
        · simp)
    (hom_ext (by ext; simp) (by simp))

@[simp]
theorem quaternionCocycle_includeComplex (z : ℂˣ) :
    quaternionCocycle (includeComplex z) = S z := by
  simp [quaternionCocycle]

@[simp]
theorem quaternionCocycle_j : quaternionCocycle j = J := by
  simp [quaternionCocycle]

/-- A change of basis from the quaternionic cocycle amounts to one matrix
equation at the lift of conjugation, once the scalar restriction is fixed. -/
theorem eq_smul_quaternionCocycle_iff
    {c : CrossedCocycle ((β).comp toGalois.toMonoidHom)}
    (hc : ∀ z, c (includeComplex z) = S z) (P : GL (Fin 2) ℂ) :
    c = P • quaternionCocycle ↔ c j * β Complex.conjAe P = P * J := by
  refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
  · have he := CrossedCocycle.eq_smul_iff.mp h j
    rw [quaternionCocycle_j] at he
    simpa using he
  have hz (z : ℂˣ) : c (includeComplex z) = (P • quaternionCocycle) (includeComplex z) := by
    rw [eq_comm, CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, quaternionCocycle_includeComplex]
    simpa [hc] using (GeneralLinearGroup.scalar_commute z P).symm
  have hj' : c j = (P • quaternionCocycle) j := by
    rw [eq_comm, CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, quaternionCocycle_j]
    simpa using hj.symm
  apply CrossedCocycle.ext
  intro w
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · exact hz z
  · rw [c.apply_mul, CrossedCocycle.apply_mul, hz, hj']

private theorem conj_apply (P : GL (Fin 2) ℂ) :
    β Complex.conjAe P = GeneralLinearGroup.map (starRingEnd ℂ) P := by
  ext i k
  simp

/-- The scalar cocharacter determines a single orbit of crossed cocycles. -/
theorem mem_orbit_quaternionCocycle_iff
    (c : CrossedCocycle ((β).comp toGalois.toMonoidHom)) :
    c ∈ MulAction.orbit (GL (Fin 2) ℂ) quaternionCocycle ↔
      ∀ z, c (includeComplex z) = S z := by
  constructor
  · rintro ⟨P, rfl⟩ z
    rw [CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, quaternionCocycle_includeComplex]
    simpa using (GeneralLinearGroup.scalar_commute z P).symm
  intro hc
  have h : c j * β Complex.conjAe (c j) = S (-1) := by
    simpa [hc] using (c.apply_mul j j).symm
  have hm : (c j).val * (c j).val.map star = -1 := by
    rw [conj_apply] at h
    simpa [GeneralLinearGroup.val_map_apply, ← map_star_eq_map_starRingEnd,
      GeneralLinearGroup.scalar] using congrArg Units.val h
  obtain ⟨P, hP⟩ := exists_mul_map_star_eq_mul_of_mul_map_star_eq_neg_one hm
  refine ⟨P, ((eq_smul_quaternionCocycle_iff hc P).mpr ?_).symm⟩
  apply Units.ext
  rw [conj_apply, Units.val_mul, Units.val_mul, coe_transvectionWeylElement_fin_two,
    GeneralLinearGroup.val_map_apply, ← map_star_eq_map_starRingEnd]
  exact hP

/-- The full Weil cocycle has the Hamilton quaternion units as stabilizer. -/
theorem stabilizer_quaternionCocycle :
    MulAction.stabilizer (GL (Fin 2) ℂ) quaternionCocycle =
      (Units.map (Quaternion.toComplexMatrix : ℍ[ℝ] →* Matrix (Fin 2) (Fin 2) ℂ)).range := by
  rw [Quaternion.range_units_map_toComplexMatrix_eq_stabilizer]
  ext P
  rw [MulAction.mem_stabilizer_iff, eq_comm,
    eq_smul_quaternionCocycle_iff quaternionCocycle_includeComplex, quaternionCocycle_j,
    conj_apply, MonoidHom.mem_stabilizer_twistedConjAction_iff, mul_inv_eq_iff_eq_mul]
  exact eq_comm

end TauCeti.ClassFieldTheory.WeilGroupReal
