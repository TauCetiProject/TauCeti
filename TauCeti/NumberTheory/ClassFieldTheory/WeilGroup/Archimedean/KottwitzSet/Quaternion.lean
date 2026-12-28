/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.TwistedConjugacy
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ComplexConjugation
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.CrossedCocycle
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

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
open Matrix.GeneralLinearGroup (glMapMulAut_conjAe_apply)
open scoped Quaternion

namespace TauCeti.ClassFieldTheory.WeilGroupReal

local notation "β" => glMapMulAut (Fin 2) ℂ Gal(ℂ/ℝ)
local notation "J" => transvectionWeylElement (A := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
local notation "S" => GeneralLinearGroup.scalar (Fin 2) (R := ℂ)

/-- The crossed cocycle for the Hamilton inner form, with scalar restriction and
the signed Weyl representative at the quaternionic generator. -/
def quaternionCocycle : CrossedCocycle ((β).comp (toGalois : WeilGroupReal →* Gal(ℂ/ℝ))) :=
  MonoidHom.crossedCocycleOfJ β S J
    (by
      rw [glMapMulAut_conjAe_apply, map_transvectionWeylElement,
        transvectionWeylElement_fin_two_mul_self, GeneralLinearGroup.scalar_neg, map_one])
    fun z ↦ by
      have hz : Units.map (starRingEnd ℂ : ℂ →* ℂ) z = star z := Units.ext (by simp)
      rw [glMapMulAut_conjAe_apply, GeneralLinearGroup.map_scalar,
        GeneralLinearGroup.scalar_commute, hz]

@[simp]
theorem _root_.Units.quaternionCocycle_includeComplex (z : ℂˣ) :
    quaternionCocycle (includeComplex z) = S z := by
  exact MonoidHom.crossedCocycleOfJ_includeComplex ..

@[simp]
theorem quaternionCocycle_j : quaternionCocycle j = J := by
  exact MonoidHom.crossedCocycleOfJ_j ..

/-- Changing basis preserves the scalar restriction of the quaternionic cocycle. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_quaternionCocycle_includeComplex
    (P : GL (Fin 2) ℂ) (z : ℂˣ) :
    (P • quaternionCocycle) (includeComplex z) = S z := by
  rw [CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, Units.quaternionCocycle_includeComplex]
  simpa using (GeneralLinearGroup.scalar_commute z P).symm

/-- A change of basis from the quaternionic cocycle amounts to one matrix
equation at the lift of conjugation, once the scalar restriction is fixed. -/
theorem eq_smul_quaternionCocycle_iff
    {c : CrossedCocycle ((β).comp (toGalois : WeilGroupReal →* Gal(ℂ/ℝ)))}
    (hc : ∀ z, c (includeComplex z) = S z) (P : GL (Fin 2) ℂ) :
    c = P • quaternionCocycle ↔ c j * β Complex.conjAe P = P * J := by
  refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
  · have he := CrossedCocycle.eq_smul_iff.mp h j
    rw [quaternionCocycle_j] at he
    simpa using he
  apply crossedCocycle_ext fun z ↦ (hc z).trans (P.smul_quaternionCocycle_includeComplex z).symm
  rw [eq_comm, CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, quaternionCocycle_j]
  simpa using hj.symm

/-- The scalar cocharacter determines a single orbit of crossed cocycles. -/
theorem mem_orbit_quaternionCocycle_iff
    (c : CrossedCocycle ((β).comp (toGalois : WeilGroupReal →* Gal(ℂ/ℝ)))) :
    c ∈ MulAction.orbit (GL (Fin 2) ℂ) quaternionCocycle ↔
      ∀ z, c (includeComplex z) = S z := by
  constructor
  · rintro ⟨P, rfl⟩ z
    exact P.smul_quaternionCocycle_includeComplex z
  intro hc
  have h : c j * β Complex.conjAe (c j) = S (-1) := by
    exact (crossedCocycle_apply_j_mul_conj_apply_j c).trans (hc _)
  have hm : (c j).val * (c j).val.map star = -1 := by
    rw [glMapMulAut_conjAe_apply] at h
    simpa [GeneralLinearGroup.val_map_apply, ← map_star_eq_map_starRingEnd,
      GeneralLinearGroup.scalar] using congrArg Units.val h
  obtain ⟨P, hP⟩ := exists_mul_map_star_eq_mul_of_mul_map_star_eq_neg_one hm
  refine ⟨P, ((eq_smul_quaternionCocycle_iff hc P).mpr ?_).symm⟩
  apply Units.ext
  rw [glMapMulAut_conjAe_apply, Units.val_mul, Units.val_mul, coe_transvectionWeylElement_fin_two,
    GeneralLinearGroup.val_map_apply, ← map_star_eq_map_starRingEnd]
  exact hP

/-- The full Weil cocycle has the Hamilton quaternion units as stabilizer. -/
theorem stabilizer_quaternionCocycle :
    MulAction.stabilizer (GL (Fin 2) ℂ) quaternionCocycle =
      (Units.map (Quaternion.toComplexMatrix : ℍ[ℝ] →* Matrix (Fin 2) (Fin 2) ℂ)).range := by
  rw [Quaternion.range_units_map_toComplexMatrix_eq_stabilizer]
  ext P
  rw [MulAction.mem_stabilizer_iff, eq_comm,
    eq_smul_quaternionCocycle_iff Units.quaternionCocycle_includeComplex, quaternionCocycle_j,
    glMapMulAut_conjAe_apply, MonoidHom.mem_stabilizer_twistedConjAction_iff, mul_inv_eq_iff_eq_mul]
  exact eq_comm

end TauCeti.ClassFieldTheory.WeilGroupReal
