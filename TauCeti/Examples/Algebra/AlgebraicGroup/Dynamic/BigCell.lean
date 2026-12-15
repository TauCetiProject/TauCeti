/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Bruhat
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Dynamic big-cell examples

A central cocharacter has trivial dynamic unipotent subgroup and full opposite parabolic.
For the simple coroot of `SL₂`, the product of the upper unitriangular subgroup with
the lower triangular subgroup has image cut out by invertibility of the lower right entry.
-/

public section

open Matrix WithConv
open TauCeti.Cocharacter

namespace TauCeti.Examples

section Central

variable {R H A : Type*} [CommRing R] [CommRing H] [CommRing A]
  [HopfAlgebra R H] [Algebra R A]

example (l : H →ₐc[R] LaurentPolynomial R)
    (h : ∀ g : WithConv (H →ₐ[R] LaurentPolynomial A),
      Commute (genericPoint A l) g) :
    unipotent A l = ⊥ ∧ parabolic A l.oppositeCocharacter = ⊤ := by
  have hz : levi A l = ⊤ := by
    apply top_unique
    intro g _
    rw [mem_levi_iff, conjugate_apply, (h _).mul_inv_cancel]
  have hp : parabolic A l.oppositeCocharacter = ⊤ := by
    rw [← levi_oppositeCocharacter (A := A) l] at hz
    exact top_unique ((le_of_eq hz.symm).trans levi_le_parabolic)
  have hdisjoint := l.disjoint_unipotent_parabolic_opposite A
  rw [disjoint_iff, hp, inf_top_eq] at hdisjoint
  exact ⟨hdisjoint, hp⟩

end Central

section SL2

variable (R : Type*) [CommRing R]

private noncomputable abbrev sl2Coroot :=
  SpecialLinear.simpleCorootCocharacter 1 R (0 : Fin 1)

private theorem sl2Coroot_comp_coordinateMap :
    (sl2Coroot R).comp (SpecialLinear.coordinateMap R 2).hom =
      GeneralLinear.weightCocharacter (R := R) ![1, -1] := by
  apply genericPoint_injective
  rw [← mapDomain_genericPoint, genericPoint_eq_pointsHom, genericPoint_eq_pointsHom]
  apply (GeneralLinear.pointsMulEquiv (R := R) (A := LaurentPolynomial R) 2).injective
  rw [BialgHom.mapDomain_apply, ← SpecialLinear.toGL_pointsMulEquiv,
    SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter,
    Matrix.SpecialLinearGroup.toGL_diag2nUnit,
    GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter]
  congr 1
  funext i
  fin_cases i <;> simp [GeneralLinear.weightDiagonalUnits_apply]

private theorem sl2OppositeCoroot_comp_coordinateMap :
    (sl2Coroot R).oppositeCocharacter.comp (SpecialLinear.coordinateMap R 2).hom =
      GeneralLinear.weightCocharacter (R := R) ![-1, 1] := by
  have h : (sl2Coroot R).oppositeCocharacter.comp (SpecialLinear.coordinateMap R 2).hom =
      ((sl2Coroot R).comp (SpecialLinear.coordinateMap R 2).hom).oppositeCocharacter := by
    simp only [BialgHom.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, BialgHom.comp_assoc]
  rw [h, sl2Coroot_comp_coordinateMap, ← BialgHom.powCocharacter_neg_one,
    GeneralLinear.powCocharacter_weightCocharacter]
  congr 1
  funext i
  fin_cases i <;> norm_num

variable {R} {A : Type*} [CommRing A] [Algebra R A]

private theorem sl2Coroot_mem_unipotent
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    g ∈ unipotent A (sl2Coroot R) ↔
      ∃ b : A, (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g).val = !![1, b; 0, 1] := by
  rw [BialgHom.mem_unipotent_iff_of_surjective (SpecialLinear.coordinateMap R 2).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _) (sl2Coroot R) g,
    sl2Coroot_comp_coordinateMap, GeneralLinear.Dynamic.mem_unipotent_weightCocharacter_iff,
    BialgHom.mapDomain_apply, ← SpecialLinear.toGL_pointsMulEquiv,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g).val 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h₂ 0 0 rfl
    · rfl
    · exact h₁ (i := 1) (j := 0) (by norm_num)
    · simpa using h₂ 1 1 rfl
  · rintro ⟨b, hb⟩
    rw [hb]
    exact ⟨fun {i j} ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩

private theorem sl2OppositeCoroot_mem_parabolic
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    g ∈ parabolic A (sl2Coroot R).oppositeCocharacter ↔
      (SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g).val 0 1 = 0 := by
  rw [BialgHom.mem_parabolic_iff_of_surjective (SpecialLinear.coordinateMap R 2).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _) (sl2Coroot R).oppositeCocharacter g,
    sl2OppositeCoroot_comp_coordinateMap, GeneralLinear.Dynamic.mem_parabolic_weightCocharacter_iff,
    BialgHom.mapDomain_apply, ← SpecialLinear.toGL_pointsMulEquiv,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  simp only [Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]
  refine ⟨fun h ↦ h (i := 0) (j := 1) (by norm_num), fun h {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · norm_num
  · exact fun _ ↦ h
  · norm_num
  · norm_num

private theorem sl2_matrix_factorization (M : Matrix.SpecialLinearGroup (Fin 2) A) :
    (∃ (b : A) (P : Matrix.SpecialLinearGroup (Fin 2) A),
        P.val 0 1 = 0 ∧ !![1, b; 0, 1] * P.val = M.val) ↔ IsUnit (M.val 1 1) := by
  constructor
  · rintro ⟨b, P, hP, h⟩
    have h₁₁ : P.val 1 1 = M.val 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
    have hdet := P.property
    rw [Matrix.det_fin_two, hP, zero_mul, sub_zero] at hdet
    exact h₁₁ ▸ IsUnit.of_mul_eq_one_right _ hdet
  · intro hM
    -- Right multiplication by the Weyl representative moves the lower right entry into
    -- the lower left position, where the normalized Bruhat factorization applies.
    let w : Matrix.SpecialLinearGroup (Fin 2) A := (ModularGroup.S : _)
    have hw : w.val = !![0, -1; 1, 0] :=
      TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S
    have hwInv : (w⁻¹).val = !![0, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hw, Matrix.adjugate_fin_two_of]
      simp
    have hwM : (M * w).val 1 0 = M.val 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, hw, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨⟨b, B⟩, hb⟩ := (SL2Borel.exists_bruhat_iff (M * w)).mpr (hwM.symm ▸ hM)
    let P := w * (B : Matrix.SpecialLinearGroup (Fin 2) A) * w⁻¹
    have hB : ((B : Matrix.SpecialLinearGroup (Fin 2) A).val) 1 0 = 0 :=
      SL2Borel.mem_iff.mp B.property
    refine ⟨b, P, ?_, ?_⟩
    · simp [P, Matrix.SpecialLinearGroup.coe_mul, hw, hwInv, Matrix.mul_apply,
        Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, hB]
    · have hfactor : (SL2Borel.mk 1 b : Matrix.SpecialLinearGroup (Fin 2) A) * P = M := by
        apply mul_right_cancel (b := w)
        simpa [P, mul_assoc, SL2Borel.bruhat_def, w] using hb
      simpa [Matrix.SpecialLinearGroup.coe_mul, SL2Borel.coe_mk] using
        congrArg Subtype.val hfactor

/-- For the simple coroot of `SL₂`, a point is in the product of the dynamic unipotent
subgroup and the opposite parabolic exactly when its lower right entry is a unit. -/
theorem exists_unipotent_mul_opposite_parabolic_eq_iff_isUnit_lowerRight
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    (∃ u ∈ unipotent A (SpecialLinear.simpleCorootCocharacter 1 R 0),
        ∃ p ∈ parabolic A (SpecialLinear.simpleCorootCocharacter 1 R 0).oppositeCocharacter,
          u * p = g) ↔
      IsUnit ((SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g).val 1 1) := by
  rw [← sl2_matrix_factorization]
  constructor
  · rintro ⟨u, hu, p, hp, rfl⟩
    obtain ⟨b, hb⟩ := (sl2Coroot_mem_unipotent u).mp hu
    refine ⟨b, SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 p,
      (sl2OppositeCoroot_mem_parabolic p).mp hp, ?_⟩
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hb]
  · rintro ⟨b, P, hP, hM⟩
    let e := SpecialLinear.pointsMulEquiv (R := R) (A := A) 2
    let U : Matrix.SpecialLinearGroup (Fin 2) A := ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    have hu : (e (e.symm U)).val = !![1, b; 0, 1] :=
      congrArg Subtype.val (e.apply_symm_apply U)
    have hp : (e (e.symm P)).val 0 1 = 0 := by rwa [e.apply_symm_apply]
    refine ⟨e.symm U, (sl2Coroot_mem_unipotent _).mpr ⟨b, hu⟩,
      e.symm P, (sl2OppositeCoroot_mem_parabolic _).mpr hp, ?_⟩
    apply e.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact Subtype.ext hM

end SL2

end TauCeti.Examples
