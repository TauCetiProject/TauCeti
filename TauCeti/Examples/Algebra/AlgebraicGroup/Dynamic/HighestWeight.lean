/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Simple
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.GL2.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.OffDiagonal
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport

/-!
# Highest weights for `GL₂`

This file checks the highest weight theory of `BialgHom.IsHighestWeight` on `GL₂` with its diagonal
torus and the cocharacter `t ↦ diag(t, 1)`. The dynamic parabolic subgroup is the group of upper
triangular matrices. The weights of the standard representation are `(1, 0)` and `(0, 1)`, and its
only highest weight is `(1, 0)`. The determinant has the highest weight `(1, 1)`.
-/

public section

open TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.Examples

section GL2

universe u

variable (R : Type u) [CommRing R]

open GeneralLinear

/-- The coordinate map of the diagonal torus of `GL₂`. -/
noncomputable abbrev gl2Torus :
    coordinateHopfAlgebra R 2 →ₐc[R] MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :=
  (diagonalTorusCoordinateMap (R := R) (N := 2)).hom

/-- The cocharacter `t ↦ diag(t, 1)` of the diagonal torus of `GL₂`. -/
noncomputable abbrev gl2Cocharacter : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) →* Multiplicative ℤ :=
  SplitTorus.cocharEquiv.symm fun i ↦ ![1, 0] i.down

/-- The character `diag(t₀, t₁) ↦ t₀ ^ a * t₁ ^ b` of the diagonal torus of `GL₂`. -/
noncomputable def gl2Weight (a b : ℤ) : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) :=
  SplitTorus.weightCharacter fun i ↦ ![a, b] i.down

/-- The exponents of the character `diag(t₀, t₁) ↦ t₀ ^ a * t₁ ^ b` are `(a, b)`. -/
@[simp]
theorem toAdd_gl2Weight_apply (a b : ℤ) (i : ULift.{u} (Fin 2)) :
    Multiplicative.toAdd (gl2Weight a b) i = ![a, b] i.down := by
  simp [gl2Weight, SplitTorus.weightCharacter_def]

/-- The cocharacter `t ↦ diag(t, 1)` of the diagonal torus is the dynamic cocharacter of `GL₂`. -/
theorem cocharacter_gl2Cocharacter :
    (gl2Torus R).cocharacter gl2Cocharacter = Dynamic.GL2.dynamicCocharacter := by
  rw [Dynamic.GL2.dynamicCocharacter_eq_weightCocharacter,
    cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm ![1, 0]]
  congr 1
  funext a
  fin_cases a <;> simp

/-- The dynamic parabolic subgroup of `t ↦ diag(t, 1)` is the group of upper triangular
matrices. -/
theorem mem_parabolic_gl2Cocharacter_iff {A : Type*} [CommRing A] [Algebra R A]
    (g : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) :
    g ∈ parabolic A ((gl2Torus R).cocharacter gl2Cocharacter) ↔
      pointsMulEquiv 2 g ∈ GL2Borel A := by
  rw [cocharacter_gl2Cocharacter, Dynamic.GL2.mem_dynamicParabolic_iff]

/-- The centralizer of `t ↦ diag(t, 1)` in `GL₂` is the diagonal torus. -/
theorem mem_leviDefiningHopfIdeal_gl2Cocharacter (h : coordinateHopfAlgebra R 2)
    (hh : gl2Torus R h = 0) :
    h ∈ leviDefiningHopfIdeal ((gl2Torus R).cocharacter gl2Cocharacter) := by
  rw [cocharacter_gl2Cocharacter, Dynamic.GL2.dynamicCocharacter_eq_weightCocharacter,
    Dynamic.leviDefiningHopfIdeal_weightCocharacter,
    ← diagonalTorusDefiningIdeal_eq_weightLeviDefiningHopfIdeal R _
      (UpperTriangular.weights_injective 2),
    mem_diagonalTorusDefiningIdeal]
  exact hh

/-- The weights `(1, 0)` and `(0, 1)` are the weights of the standard basis vectors. -/
private theorem weightCharacter_single (i : Fin 2) :
    (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1) :
      Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) = ![gl2Weight 1 0, gl2Weight 0 1] i := by
  apply Multiplicative.toAdd.injective
  ext ⟨j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- The restriction of the matrix entries of `GL₂` to the diagonal torus. -/
private theorem gl2Torus_genericMatrix_apply (i j : Fin 2) :
    gl2Torus R (genericMatrix R 2 i j) =
      if i = j then MonoidAlgebra.single (![gl2Weight 1 0, gl2Weight 0 1] i) 1 else 0 := by
  rw [genericMatrix_apply, ← weightCharacter_single]
  exact diagonalTorusCoordinateMap_X i j

section Standard

attribute [local instance] standardComodule

/-- The weights of the standard representation of `GL₂` are `(1, 0)` and `(0, 1)`. -/
theorem weightSpace_standardComodule_ne_bot_iff [Nontrivial R]
    (x : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
    weightSpace (Fin 2 → R) (gl2Torus R).toCoalgHom x ≠ ⊥ ↔
      x = gl2Weight 1 0 ∨ x = gl2Weight 0 1 := by
  have hb (i : Fin 2) : Pi.basisFun R (Fin 2) i ∈ weightSpace (Fin 2 → R) (gl2Torus R).toCoalgHom
      (![gl2Weight 1 0, gl2Weight 0 1] i) := by
    rw [Pi.basisFun_apply, ← weightCharacter_single]
    exact single_mem_weightSpace_diagonalTorus i
  constructor
  · intro hx
    let _ : Comodule R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) (Fin 2 → R) :=
      Comodule.Corestrict (gl2Torus R).toCoalgHom
    simp only [weightSpace_eq_comoduleWeightSpace] at hb hx
    have h := (Pi.basisFun R (Fin 2)).hasWeightsIn (S := {gl2Weight 1 0, gl2Weight 0 1}) hb
      (by simp [Fin.forall_fin_two])
    exact Comodule.hasWeightsIn_iff_subset.mp h hx
  · rintro (rfl | rfl)
    · exact (Submodule.ne_bot_iff _).mpr ⟨_, hb 0, (Pi.basisFun R (Fin 2)).ne_zero 0⟩
    · exact (Submodule.ne_bot_iff _).mpr ⟨_, hb 1, (Pi.basisFun R (Fin 2)).ne_zero 1⟩

/-- The first standard basis vector is a highest weight vector of weight `(1, 0)` of the standard
representation of `GL₂`. -/
theorem isHighestWeightVector_standardComodule [Nontrivial R] :
    (gl2Torus R).IsHighestWeightVector gl2Cocharacter (gl2Weight 1 0)
      (Pi.single 0 1 : Fin 2 → R) := by
  have hv : (Pi.single 0 1 : Fin 2 → R) ∈
      weightSpace (Fin 2 → R) (gl2Torus R).toCoalgHom (gl2Weight 1 0) := by
    have h := weightCharacter_single 0
    rw [Matrix.cons_val_zero] at h
    exact h ▸ single_mem_weightSpace_diagonalTorus 0
  -- The weights `(1, 0)` and `(0, 1)` pair with the cocharacter to `1` and `0`.
  have hpair (i : Fin 2) :
      pairing (![gl2Weight 1 0, gl2Weight 0 1] i) gl2Cocharacter.{u} = ![1, 0] i := by
    rw [← weightCharacter_single, pairing_def, ← SplitTorus.cocharEquiv_apply,
      Equiv.apply_symm_apply]
  refine ⟨by simp, hv, (gl2Torus R).lTensor_coact_eq_tmul_one_of_forall_pairing_le gl2Cocharacter
    (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh) hv fun y hy ↦ ?_⟩
  obtain rfl | rfl := (weightSpace_standardComodule_ne_bot_iff R y).mp hy
  · exact le_rfl
  · exact (hpair 1).trans_le (zero_le_one.trans_eq (hpair 0).symm)

/-- The standard representation of `GL₂` has the highest weight `(1, 0)` and no other. -/
theorem isHighestWeight_standardComodule_iff (k : Type u) [Field k]
    (x : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
    (gl2Torus k).IsHighestWeight gl2Cocharacter (Fin 2 → k) x ↔ x = gl2Weight 1 0 := by
  have h := (isHighestWeightVector_standardComodule k).isHighestWeight
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h⟩
  exact (BialgHom.existsUnique_isHighestWeight (Fin 2 → k)
    (mem_leviDefiningHopfIdeal_gl2Cocharacter k)).unique hx h

end Standard

/-- The determinant character of `GL₂` has the highest weight `(1, 1)` and no other. -/
theorem isHighestWeight_determinant_iff [Nontrivial R]
    (x : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :
    letI : Comodule R (coordinateHopfAlgebra R 2) R := Comodule.groupLike (determinantGroupLike R 2)
    (gl2Torus R).IsHighestWeight gl2Cocharacter R x ↔ x = gl2Weight 1 1 := by
  let _ : Comodule R (coordinateHopfAlgebra R 2) R := Comodule.groupLike (determinantGroupLike R 2)
  have hcoact (c : R) : Comodule.coact c =
      c ⊗ₜ[R] (determinantGroupLike R 2 : coordinateHopfAlgebra R 2) :=
    Comodule.groupLike_coact_apply _ c
  -- On the diagonal torus, the determinant is the character `(1, 1)`.
  have hweight (c : R) : c ∈ weightSpace R (gl2Torus R).toCoalgHom (gl2Weight 1 1) := by
    have hdet : gl2Torus R (determinantGroupLike R 2 : coordinateHopfAlgebra R 2) =
        MonoidAlgebra.single (gl2Weight 1 1) 1 := by
      have hw : gl2Weight.{u} 1 1 = gl2Weight 1 0 * gl2Weight 0 1 := by
        apply Multiplicative.toAdd.injective
        ext ⟨j⟩
        fin_cases j <;> simp
      simp only [← det_genericMatrix, Matrix.det_fin_two, map_sub, map_mul,
        gl2Torus_genericMatrix_apply]
      simp [hw, MonoidAlgebra.single_mul_single]
    rw [mem_weightSpace, hcoact, TensorProduct.map_tmul]
    exact congrArg (c ⊗ₜ[R] ·) hdet
  -- So `(1, 1)` is the only weight, and in particular the greatest.
  have huniq {y : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)} {c : R} (hc₀ : c ≠ 0)
      (hc : c ∈ weightSpace R (gl2Torus R).toCoalgHom y) : y = gl2Weight 1 1 :=
    eq_of_mem_weightSpace hc₀ hc (hweight c)
  have h : (gl2Torus R).IsHighestWeightVector gl2Cocharacter (gl2Weight 1 1) (1 : R) := by
    refine ⟨one_ne_zero, hweight 1,
      (gl2Torus R).lTensor_coact_eq_tmul_one_of_forall_pairing_le gl2Cocharacter
        (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh) (hweight 1) fun y hy ↦ ?_⟩
    obtain ⟨c, hc, hc₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    rw [huniq hc₀ hc]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h.isHighestWeight⟩
  obtain ⟨c, hc⟩ := BialgHom.isHighestWeight_iff.mp hx
  exact huniq hc.ne_zero hc.mem_weightSpace

end GL2

end TauCeti.Examples
