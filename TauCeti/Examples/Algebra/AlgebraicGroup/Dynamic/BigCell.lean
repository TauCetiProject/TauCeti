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
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Bruhat

/-!
# Dynamic big-cell examples

A central cocharacter has trivial dynamic unipotent subgroup and full opposite parabolic.
So its dynamic big cell is the whole group. For the simple coroot of `SL₂`, the product of the
upper unitriangular subgroup with the lower triangular subgroup has image cut out by invertibility
of the lower right entry. The inverse of that entry is a function on the cell that does not extend
to `SL₂`.
-/

public section

open Matrix WithConv
open TauCeti.Cocharacter

universe u

namespace TauCeti.Examples

section Central

variable {R H : Type u} {A : Type*} [CommRing R] [CommRing H] [CommRing A]
  [HopfAlgebra R H] [Algebra R A]

/-- A central cocharacter has trivial dynamic unipotent subgroup and full opposite parabolic. -/
theorem unipotent_eq_bot_and_parabolic_oppositeCocharacter_eq_top_of_forall_commute
    (l : H →ₐc[R] LaurentPolynomial R)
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
  have hdisjoint := disjoint_unipotent_parabolic_oppositeCocharacter (A := A) l
  rw [disjoint_iff, hp, inf_top_eq] at hdisjoint
  exact ⟨hdisjoint, hp⟩

/-- For a central cocharacter the dynamic big cell is the whole group. -/
example (l : H →ₐc[R] LaurentPolynomial R)
    (h : ∀ g : WithConv (H →ₐ[R] LaurentPolynomial H), Commute (genericPoint H l) g) :
    Function.Bijective l.bigCellCoordinateMap := by
  -- The universal point lies in the opposite parabolic, which is therefore defined by zero.
  have hJ : ∀ x ∈ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal,
      AlgHom.id R H x = 0 := by
    have hid : toConv (AlgHom.id R H) ∈ parabolic H l.oppositeCocharacter := by
      rw [(unipotent_eq_bot_and_parabolic_oppositeCocharacter_eq_top_of_forall_commute l h).2]
      trivial
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hid
    exact hid
  have hI : ∀ x ∈ l.unipotentDefiningHopfIdeal.toIdeal,
      ((Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H)) x = 0 := fun x hx ↦ by
    simp [l.unipotentDefiningHopfIdeal.counit_eq_zero hx]
  -- The factorization `g = 1 * g` of the universal point gives an inverse.
  let f := Algebra.TensorProduct.lift (Ideal.Quotient.liftₐ _ _ hI) (Ideal.Quotient.liftₐ _ _ hJ)
    fun _ _ ↦ Commute.all _ _
  have hf : f.comp l.bigCellCoordinateMap = AlgHom.id R H := by
    have hu : (f.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ R _) =
        (Algebra.ofId R H).comp (Bialgebra.counitAlgHom R H) := by
      rw [Algebra.TensorProduct.lift_comp_includeLeft, Ideal.Quotient.liftₐ_comp]
    have hp : (f.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ R _) =
        AlgHom.id R H := by ext; simp [f]
    apply toConv_injective
    rw [BialgHom.toConv_comp_bigCellCoordinateMap, hu, hp]
    exact one_mul _
  have hf' : l.bigCellCoordinateMap.comp f = AlgHom.id R _ :=
    l.comp_bigCellCoordinateMap_injective _ (by
      simp only [AlgHom.comp_assoc, hf, AlgHom.comp_id, AlgHom.id_comp])
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun hf),
    Function.RightInverse.surjective (DFunLike.congr_fun hf')⟩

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

/-- For the simple coroot of `SL₂`, a point is in the product of the dynamic unipotent
subgroup and the opposite parabolic exactly when its lower right entry is a unit. -/
theorem exists_unipotent_mul_parabolic_oppositeCocharacter_eq_iff_isUnit_lowerRight
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    (∃ u ∈ unipotent A (SpecialLinear.simpleCorootCocharacter 1 R 0),
        ∃ p ∈ parabolic A (SpecialLinear.simpleCorootCocharacter 1 R 0).oppositeCocharacter,
          u * p = g) ↔
      IsUnit ((SpecialLinear.pointsMulEquiv (R := R) (A := A) 2 g).val 1 1) := by
  rw [← SL2Borel.exists_upperUnipotent_mul_lowerTriangular_eq_iff_isUnit]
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

/-- For the simple coroot of `SL₂` over a field, the inverse `1 / d` of the lower right entry `d` is
a function on the dynamic big cell that does not extend to `SL₂`. -/
example (k : Type u) [Field k] :
    let ι := (SpecialLinear.simpleCorootCocharacter 1 k 0).bigCellCoordinateMap
    let d := (GeneralLinear.genericMatrix k 2).map (SpecialLinear.coordinateMap k 2).hom 1 1
    ∃ a, ι d * a = 1 ∧ a ∉ ι.range := by
  intro ι d
  -- The entry `d` is invertible on the cell, since the universal point of the cell is a product.
  have hunit : IsUnit (ι d) := by
    have h := (exists_unipotent_mul_parabolic_oppositeCocharacter_eq_iff_isUnit_lowerRight
      (R := k) (toConv ι)).mp ⟨_, ?_, _, ?_, (BialgHom.toConv_comp_bigCellCoordinateMap
        (SpecialLinear.simpleCorootCocharacter 1 k 0) (AlgHom.id k _)).symm⟩
    · rwa [SpecialLinear.coe_pointsMulEquiv_apply] at h
    · rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal,
        CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx)]
    · rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
        CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
      intro x hx
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hx)]
  obtain ⟨a, ha⟩ := hunit.exists_right_inv
  refine ⟨a, ha, ?_⟩
  rintro ⟨h, rfl⟩
  have : ConnectedSpace (PrimeSpectrum (SpecialLinear.coordinateHopfAlgebra k 2)) :=
    (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra
      k 2).connectedSpace
  have : Algebra.Smooth k (SpecialLinear.coordinateHopfAlgebra k (1 + 1)) :=
    SpecialLinear.instSmoothCoordinateHopfAlgebra k 2
  have hinj : Function.Injective ι := by
    have := BialgHom.injective_map_unipotent_parabolic_oppositeCocharacter_comp_comul
      (SpecialLinear.simpleCorootCocharacter 1 k 0)
    rwa [← BialgHom.bigCellCoordinateMap_toLinearMap] at this
  have hd : d * h = 1 := hinj (by rw [map_mul, map_one]; exact ha)
  -- The entry `d` vanishes at a matrix representing the nontrivial Weyl group element.
  let w : Matrix.SpecialLinearGroup (Fin 2) k := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩
  have hw := SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix k 2 w 1 1
  have h₁ := congrArg ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm w).ofConv hd
  rw [map_mul, map_one, hw] at h₁
  simp [w] at h₁

end SL2

end TauCeti.Examples
