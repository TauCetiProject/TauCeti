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
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# Highest weights for a torus and for `GL₂`

Two checks of the highest weight theory of `BialgHom.IsHighestWeight`.

* For a diagonalizable group `G = D(X)` and any cocharacter, the dynamic unipotent subgroup is
  trivial, every nonzero weight vector is a highest weight vector, and the simple representations
  are the characters: they are the lines on which `G` acts through an element of `X`.
* For `GL₂` with its diagonal torus and the cocharacter `t ↦ diag(t, 1)`, the dynamic parabolic
  subgroup is the group of upper triangular matrices. The weights of the standard representation are
  `(1, 0)` and `(0, 1)`, and its only highest weight is `(1, 0)`. The determinant has the highest
  weight `(1, 1)`.
-/

public section

open TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace TauCeti.Examples

/-! ### Diagonalizable groups -/

section Diagonalizable

variable {R X V : Type*} [CommRing R] [CommGroup X] [AddCommMonoid V] [Module R V]
  [Comodule R (MonoidAlgebra R X) V]

/-- A vector has the weight `x` for the group `D(X)` itself when `D(X)` acts on it through `x`. -/
private theorem mem_weightSpace_id_iff {x : X} {v : V} :
    v ∈ weightSpace V (BialgHom.id R (MonoidAlgebra R X)).toCoalgHom x ↔
      Comodule.coact v = v ⊗ₜ[R] (MonoidAlgebra.single x 1 : MonoidAlgebra R X) := by
  have h : (BialgHom.id R (MonoidAlgebra R X)).toCoalgHom.toLinearMap = LinearMap.id := rfl
  rw [mem_weightSpace, h, TensorProduct.map_id, LinearMap.id_apply]

/-- For a diagonalizable group `D(X)` and any cocharacter `ψ`, the highest weight vectors are the
nonzero weight vectors, because the dynamic unipotent subgroup of `ψ` is trivial. -/
theorem isHighestWeightVector_id_iff (ψ : X →* Multiplicative ℤ) {x : X} {v : V} :
    (BialgHom.id R (MonoidAlgebra R X)).IsHighestWeightVector ψ x v ↔
      v ≠ 0 ∧ Comodule.coact v = v ⊗ₜ[R] (MonoidAlgebra.single x 1 : MonoidAlgebra R X) := by
  refine ⟨fun h ↦ ⟨h.ne_zero, mem_weightSpace_id_iff.mp h.mem_weightSpace⟩,
    fun ⟨h₀, h⟩ ↦ ⟨h₀, mem_weightSpace_id_iff.mpr h, ?_⟩⟩
  have hx : (MonoidAlgebra.single x 1 - 1 : MonoidAlgebra R X) ∈
      ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal := by
    rw [HopfIdeal.mem_toIdeal, BialgHom.unipotentDefiningHopfIdeal_eq_augmentation]
    simp [HopfIdeal.mem_augmentation]
  rw [h, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq.mpr hx, map_one]

end Diagonalizable

section Characters

variable {k X L : Type*} [Field k] [CommGroup X] [AddCommGroup L] [Module k L]
  [Comodule k (MonoidAlgebra k X) L]

/-- **The simple representations of a diagonalizable group are the characters.** A representation
`L` of `D(X)` over a field is simple exactly when it is a line on which `D(X)` acts through a
character `x : X`. -/
theorem isSimpleOrder_subcomodule_iff_finrank_eq_one :
    IsSimpleOrder (Subcomodule k (MonoidAlgebra k X) L) ↔ Module.finrank k L = 1 ∧
      ∃ x : X, ∀ v : L,
        Comodule.coact v = v ⊗ₜ[k] (MonoidAlgebra.single x 1 : MonoidAlgebra k X) := by
  constructor
  · intro _
    have := Comodule.nontrivial_of_isSimpleOrder (R := k) (C := MonoidAlgebra k X) (M := L)
    obtain ⟨x, hx⟩ :=
      (BialgHom.id k (MonoidAlgebra k X)).exists_isHighestWeight (1 : X →* Multiplicative ℤ) L
    obtain ⟨v, hv⟩ := BialgHom.isHighestWeight_iff.mp hx
    obtain ⟨hv₀, hv⟩ := (isHighestWeightVector_id_iff _).mp hv
    -- The vectors of weight `x` form a nonzero subcomodule, which is everything.
    have htop : Comodule.weightSubcomodule k X L x = ⊤ := by
      refine (eq_bot_or_eq_top _).resolve_left fun h ↦ hv₀ ?_
      have hx : v ∈ Comodule.weightSubcomodule k X L x :=
        Comodule.mem_weightSubcomodule.mpr (Comodule.mem_weightSpace.mpr hv)
      rwa [h, Subcomodule.mem_bot] at hx
    refine ⟨finrank_eq_one v hv₀ fun w ↦ ?_, x, fun w ↦ Comodule.mem_weightSpace.mp
      (Comodule.mem_weightSubcomodule.mp (htop ▸ Subcomodule.mem_top w))⟩
    -- The subcomodule that `v` generates is the line of `v`, and it is everything as well.
    have hw : w ∈ Subcomodule.cyclic k (MonoidAlgebra k X) v := by
      rw [Subcomodule.cyclic_eq_top_of_ne_zero hv₀]
      exact Subcomodule.mem_top w
    obtain ⟨φ, rfl⟩ := Subcomodule.mem_cyclic.mp hw
    exact ⟨φ (MonoidAlgebra.single x 1), by
      rw [Comodule.coactComponent_apply, hv, LinearMap.tensorComponent_tmul]⟩
  · rintro ⟨h, -⟩
    have := Module.nontrivial_of_finrank_eq_succ h
    have : IsSimpleModule k L := isSimpleModule_iff_finrank_eq_one.mpr h
    have : Nontrivial (Subcomodule k (MonoidAlgebra k X) L) := by
      obtain ⟨v, hv⟩ := exists_ne (0 : L)
      exact ⟨⊥, ⊤, fun h ↦ hv (Subcomodule.mem_bot.mp (h ▸ Subcomodule.mem_top v))⟩
    exact ⟨fun N ↦ (eq_bot_or_eq_top N.toSubmodule).imp
      (fun h ↦ SetLike.ext fun v ↦ by
        rw [← Subcomodule.mem_toSubmodule, h, Submodule.mem_bot, Subcomodule.mem_bot])
      fun h ↦ SetLike.ext fun v ↦ by
        simp [← Subcomodule.mem_toSubmodule, h]⟩

end Characters

/-! ### The general linear group of rank two -/

section GL2

universe u

variable (R : Type u) [CommRing R]

open GeneralLinear

/-- The coordinate map of the diagonal torus of `GL₂`. -/
noncomputable abbrev gl2Torus :
    coordinateHopfAlgebra R 2 →ₐc[R] MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) :=
  (diagonalTorusCoordinateMap (R := R) (N := 2)).hom

/-- The cocharacter `t ↦ diag(t, 1)` of the diagonal torus of `GL₂`. -/
noncomputable def gl2Cocharacter : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) →* Multiplicative ℤ :=
  SplitTorus.cocharEquiv.symm fun i ↦ ![1, 0] i.down

/-- The character `diag(t₀, t₁) ↦ t₀ ^ a * t₁ ^ b` of the diagonal torus of `GL₂`. -/
noncomputable def gl2Weight (a b : ℤ) : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) :=
  SplitTorus.weightCharacter fun i ↦ ![a, b] i.down

/-- The cocharacter `t ↦ diag(t, 1)` of the diagonal torus is the dynamic cocharacter of `GL₂`. -/
theorem cocharacter_gl2Cocharacter :
    (gl2Torus R).cocharacter gl2Cocharacter = Dynamic.GL2.dynamicCocharacter := by
  rw [gl2Torus, cocharacter_diagonalTorusCoordinateMap,
    Dynamic.GL2.dynamicCocharacter_eq_weightCocharacter]
  congr 1
  funext a
  rw [← SplitTorus.cocharEquiv_apply, gl2Cocharacter, Equiv.apply_symm_apply]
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

/-- On the dynamic unipotent subgroup of `t ↦ diag(t, 1)`, the matrix entries other than the upper
right one are those of the identity matrix. -/
private theorem mk_genericMatrix_apply {i j : Fin 2} (hij : (i, j) ≠ (0, 1)) :
    Ideal.Quotient.mkₐ R
        ((gl2Torus R).cocharacter gl2Cocharacter).unipotentDefiningHopfIdeal.toIdeal
        (genericMatrix R 2 i j) = if i = j then 1 else 0 := by
  have hw : UpperTriangular.weights 2 i ≤ UpperTriangular.weights 2 j := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmem : genericMatrix R 2 i j - (1 : Matrix (Fin 2) (Fin 2) (coordinateHopfAlgebra R 2)) i j ∈
      ((gl2Torus R).cocharacter gl2Cocharacter).unipotentDefiningHopfIdeal.toIdeal := by
    rw [cocharacter_gl2Cocharacter, Dynamic.GL2.dynamicCocharacter_eq_weightCocharacter,
      Dynamic.unipotentDefiningHopfIdeal_weightCocharacter,
      weightUnipotentDefiningHopfIdeal_toIdeal]
    exact Ideal.subset_span (sub_one_apply_mem_weightUnipotentRelationSet R _ hw)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq.mpr hmem, Matrix.one_apply]
  split_ifs <;> simp

/-- The weights `(1, 0)` and `(0, 1)` are the weights of the standard basis vectors. -/
private theorem weightCharacter_single (i : Fin 2) :
    (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1) :
      Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) = ![gl2Weight 1 0, gl2Weight 0 1] i := by
  apply Multiplicative.toAdd.injective
  ext ⟨j⟩
  fin_cases i <;> fin_cases j <;> simp [gl2Weight]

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
    rw [(Pi.basisFun R (Fin 2)).comoduleWeightSpace_eq_span ![gl2Weight 1 0, gl2Weight 0 1] hb,
      Ne, Submodule.span_eq_bot] at hx
    push Not at hx
    obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := hx
    subst hi
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact (Submodule.ne_bot_iff _).mpr ⟨_, hb 0, (Pi.basisFun R (Fin 2)).ne_zero 0⟩
    · exact (Submodule.ne_bot_iff _).mpr ⟨_, hb 1, (Pi.basisFun R (Fin 2)).ne_zero 1⟩

/-- The first standard basis vector is a highest weight vector of weight `(1, 0)` of the standard
representation of `GL₂`. -/
theorem isHighestWeightVector_standardComodule [Nontrivial R] :
    (gl2Torus R).IsHighestWeightVector gl2Cocharacter (gl2Weight 1 0)
      (Pi.single 0 1 : Fin 2 → R) := by
  refine ⟨by simp, ?_, ?_⟩
  · have h := weightCharacter_single 0
    rw [Matrix.cons_val_zero] at h
    exact h ▸ single_mem_weightSpace_diagonalTorus 0
  · rw [standardComodule_coact, standardCoact_apply_basisFun, map_sum, Fin.sum_univ_two]
    simp only [← genericMatrix_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    rw [mk_genericMatrix_apply R (by simp), mk_genericMatrix_apply R (by simp)]
    simp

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
        fin_cases j <;> simp [gl2Weight]
      rw [← det_genericMatrix, Matrix.det_fin_two, map_sub, map_mul, map_mul,
        gl2Torus_genericMatrix_apply, gl2Torus_genericMatrix_apply, gl2Torus_genericMatrix_apply,
        gl2Torus_genericMatrix_apply]
      simp [hw, MonoidAlgebra.single_mul_single]
    rw [mem_weightSpace, hcoact, TensorProduct.map_tmul]
    exact congrArg (c ⊗ₜ[R] ·) hdet
  have h : (gl2Torus R).IsHighestWeightVector gl2Cocharacter (gl2Weight 1 1) (1 : R) := by
    refine ⟨one_ne_zero, hweight 1, ?_⟩
    rw [hcoact, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, ← det_genericMatrix,
      Matrix.det_fin_two, map_sub, map_mul, map_mul, mk_genericMatrix_apply R (by simp),
      mk_genericMatrix_apply R (by simp), mk_genericMatrix_apply R (i := 1) (j := 0) (by simp)]
    simp
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h.isHighestWeight⟩
  obtain ⟨c, hc⟩ := BialgHom.isHighestWeight_iff.mp hx
  exact eq_of_mem_weightSpace hc.ne_zero hc.mem_weightSpace (hweight c)

end GL2

end TauCeti.Examples
