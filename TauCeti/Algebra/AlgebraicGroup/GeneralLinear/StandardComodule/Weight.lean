/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

/-!
# Weights of the standard representation of `GL_n`

The diagonal torus of `GL_n` acts on the standard basis vector `e_l` of `kⁿ` through its `l`-th
coordinate character: `e_l` lies in the weight space of the character `e_l`.

## Main declarations

* `TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`: the standard basis vector `e_l`
  has the diagonal-torus weight `e_l`.
* `TauCeti.GeneralLinear.eq_monoidAlgebraBaseChange_diagonalCoordinateMap_iff`: a homomorphism
  `D(X) → GL_n` is the diagonal one with weights `wt` exactly when `e_l` has weight `wt l`, for
  every `l`.
* `TauCeti.GeneralLinear.single_mem_cocharacterWeightSpace_weightCocharacter`: the standard basis
  vector `e_i` has weight `w i` for the weight cocharacter `t ↦ diag(t ^ w 0, ..., t ^ w (n - 1))`.
* `TauCeti.GeneralLinear.weightFiltration_weightCocharacter`: the step at `a` of the weight
  filtration for this cocharacter is spanned by the `e_i` with `w i ≥ a`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [CommRing k] {n : ℕ}

attribute [local instance] standardComodule

/-- The standard basis vector `e_l` of `kⁿ` has the diagonal-torus weight `e_l`. -/
theorem single_mem_weightSpace_diagonalTorus (l : Fin n) :
    (Pi.single l 1 : Fin n → k) ∈ DiagonalizableGroup.weightSpace (Fin n → k)
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (Multiplicative.ofAdd (Finsupp.single (ULift.up l) 1)) := by
  -- `diagonalTorusCoordinateMap_X` is stated for the bialgebra map; the weight space applies the
  -- same map through its underlying coalgebra map.
  have hX (i : Fin n) :
      (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom.toLinearMap
          (coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n (MvPolynomial.X (i, l)))) =
        if i = l then
          MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1
        else 0 :=
    diagonalTorusCoordinateMap_X i l
  rw [DiagonalizableGroup.mem_weightSpace, standardComodule_coact, standardCoact_apply_basisFun,
    map_sum, Finset.sum_eq_single l]
  · simp only [TensorProduct.map_tmul, LinearMap.id_apply, hX, ↓reduceIte]
  · intro i _ hil
    simp only [TensorProduct.map_tmul, hX, hil, ↓reduceIte, TensorProduct.tmul_zero]
  · simp

section Diagonal

attribute [local instance] Comodule.baseChange

variable {E : Type u} {L : Type*} [CommRing E] [CommRing L] [Algebra E L] {X : Type*} [CommGroup X]

/-- The matrix over `L[X]` of a homomorphism `ν : D(X) → GL_n` over `L` is diagonal with entries the
characters `wt j` exactly when the `j`-th standard basis vector has weight `wt j` for `ν`. -/
private theorem pointToGeneralLinear_eq_diagonal_iff
    (ν : L ⊗[E] coordinateHopfAlgebra E n →ₐc[L] MonoidAlgebra L X) (wt : Fin n → X) :
    (pointToGeneralLinear n (toConv ((AlgHom.liftEquiv E L _ _).symm
        (ν : _ →ₐ[L] MonoidAlgebra L X))) : Matrix (Fin n) (Fin n) (MonoidAlgebra L X)) =
      Matrix.diagonal (fun j ↦ MonoidAlgebra.single (wt j) 1) ↔
    ∀ j, 1 ⊗ₜ Pi.single j 1 ∈
      DiagonalizableGroup.weightSpace (L ⊗[E] (Fin n → E)) ν.toCoalgHom (wt j) := by
  set f := (AlgHom.liftEquiv E L (coordinateHopfAlgebra E n) (MonoidAlgebra L X)).symm
    (ν : L ⊗[E] coordinateHopfAlgebra E n →ₐ[L] MonoidAlgebra L X)
  have hf : AlgHom.liftEquiv E L (coordinateHopfAlgebra E n) (MonoidAlgebra L X) f = ν :=
    Equiv.apply_symm_apply _ _
  let ε := TensorProduct.piScalarRight E (MonoidAlgebra L X) (MonoidAlgebra L X) (Fin n)
  have hε (j : Fin n) : ε (1 ⊗ₜ Pi.single j 1) = Pi.single j 1 :=
    (LinearEquiv.symm_apply_eq _).1 (TensorProduct.piScalarRight_symm_single ..) |>.symm
  rw [Matrix.ext_col_iff]
  refine forall_congr' fun j ↦ ?_
  -- Both sides say that `ν` acts on the `j`-th basis vector by the scalar `[wt j]`.
  have hact := Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff (K := L) f
    (MonoidAlgebra.single (wt j) 1) (1 ⊗ₜ[E] (Pi.single j 1 : Fin n → E))
  simp only [hf, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at hact
  rw [DiagonalizableGroup.mem_weightSpace_iff_endOfPoint]
  refine Iff.trans ?_ hact.symm
  -- In coordinates, `ν` maps the `j`-th basis vector to the `j`-th column of its matrix.
  have hcol : ε (Comodule.endOfPoint (Fin n → E) f (1 ⊗ₜ Pi.single j 1)) =
      (pointToGeneralLinear n (toConv f) : Matrix (Fin n) (Fin n) (MonoidAlgebra L X)).col j := by
    simpa [ε, hε, -TensorProduct.piScalarRight_apply] using LinearMap.congr_fun
      (piScalarRight_comp_endOfPoint E n (toConv f)) (1 ⊗ₜ[E] (Pi.single j 1 : Fin n → E))
  rw [← ε.injective.eq_iff, map_smul, hε, hcol]
  refine Eq.congr_right (funext fun k ↦ ?_)
  by_cases hkj : k = j <;> simp [hkj]

/-- **A homomorphism `ν : D(X) → GL_n` over a commutative `E`-algebra `L` is the diagonal one with
weights `wt` if and only if the `j`-th standard basis vector has weight `wt j` for `ν`**, for every
`j`. The diagonal homomorphism is the base change of the one over `E`. -/
theorem eq_monoidAlgebraBaseChange_diagonalCoordinateMap_iff
    {ν : L ⊗[E] coordinateHopfAlgebra E n →ₐc[L] MonoidAlgebra L X} {wt : Fin n → X} :
    ν = (DiagonalizableGroup.diagonalCoordinateMap
        (Pi.basisFun E (Fin n)) wt).monoidAlgebraBaseChange L ↔
      ∀ j, 1 ⊗ₜ Pi.single j 1 ∈
        DiagonalizableGroup.weightSpace (L ⊗[E] (Fin n → E)) ν.toCoalgHom (wt j) := by
  set D := DiagonalizableGroup.diagonalCoordinateMap (Pi.basisFun E (Fin n)) wt
  -- A homomorphism `D(X) → GL_n` over `L` is determined by its matrix over `L[X]`.
  let M (ν : L ⊗[E] coordinateHopfAlgebra E n →ₐc[L] MonoidAlgebra L X) :
      Matrix.GeneralLinearGroup (Fin n) (MonoidAlgebra L X) :=
    pointToGeneralLinear n (toConv ((AlgHom.liftEquiv E L _ _).symm (ν : _ →ₐ[L] _)))
  have hM : Function.Injective M := by
    simp only [M, ← pointsMulEquiv_apply]
    exact (pointsMulEquiv n).injective.comp <| toConv_injective.comp <|
      (AlgHom.liftEquiv E L _ _).symm.injective.comp BialgHom.coe_toAlgHom_injective
  -- The matrix of the diagonal homomorphism.
  have hD : (M (D.monoidAlgebraBaseChange L) : Matrix (Fin n) (Fin n) (MonoidAlgebra L X)) =
      Matrix.diagonal fun j ↦ MonoidAlgebra.single (wt j) 1 := by
    have hlift : (AlgHom.liftEquiv E L _ _).symm (D.monoidAlgebraBaseChange L : _ →ₐ[L] _) =
        (MonoidAlgebra.mapAlgHom X (Algebra.ofId E L)).comp D.toAlgHom :=
      AlgHom.ext fun x ↦ by simp
    simpa [M, hlift] using DiagonalizableGroup.pointToGeneralLinear_comp_diagonalCoordinateMap
      (Pi.basisFun E (Fin n)) wt (toConv (MonoidAlgebra.mapAlgHom X (Algebra.ofId E L)))
  rw [← pointToGeneralLinear_eq_diagonal_iff, ← hD, Units.val_inj]
  exact hM.eq_iff.symm

end Diagonal

/-- The `i`-th standard basis vector has weight `w i` for the weight cocharacter with weights
`w`. -/
theorem single_mem_cocharacterWeightSpace_weightCocharacter (w : Fin n → ℤ) (i : Fin n) :
    (Pi.single i 1 : Fin n → k) ∈
      (weightCocharacter (R := k) w).cocharacterWeightSpace (Fin n → k) (w i) := by
  rw [BialgHom.mem_cocharacterWeightSpace, standardComodule_coact, standardCoact_apply_basisFun]
  simp [weightCocharacter_apply_X, TensorProduct.tmul_ite]

/-- The projection to the weight `m` for the weight cocharacter with weights `w` keeps the
coordinates `i` with `w i = m` and replaces the others by zero. -/
theorem cocharacterWeightProj_weightCocharacter_apply (w : Fin n → ℤ) (m : ℤ) (v : Fin n → k)
    (i : Fin n) :
    (weightCocharacter (R := k) w).cocharacterWeightProj (Fin n → k) m v i =
      if w i = m then v i else 0 := by
  have h (j : Fin n) : (weightCocharacter (R := k) w).cocharacterWeightProj (Fin n → k) m
      (Pi.single j 1) = if w j = m then Pi.single j 1 else 0 := by
    split_ifs with hj
    · exact BialgHom.cocharacterWeightProj_of_mem _
        (hj ▸ single_mem_cocharacterWeightSpace_weightCocharacter w j)
    · exact BialgHom.cocharacterWeightProj_of_mem_of_ne _ (Ne.symm hj)
        (single_mem_cocharacterWeightSpace_weightCocharacter w j)
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), map_smul, h]
  · split_ifs <;> simp
  · rw [map_smul, h]
    split_ifs <;> simp [hj.symm]

/-- The step at `a` of the weight filtration of the standard representation, for the weight
cocharacter with weights `w`, is spanned by the standard basis vectors `e_i` with `w i ≥ a`. -/
theorem weightFiltration_weightCocharacter (w : Fin n → ℤ) (a : ℤ) :
    (weightCocharacter (R := k) w).weightFiltration (Fin n → k) a =
      Submodule.span k ((fun i ↦ Pi.single i 1) '' {i | a ≤ w i}) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases le_or_gt a (w i) with hi | hi
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h := congrFun ((BialgHom.mem_weightFiltration_iff _).mp hv (w i) hi) i
      rw [cocharacterWeightProj_weightCocharacter_apply, ite_eq_left rfl, Pi.zero_apply] at h
      rw [h, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact BialgHom.cocharacterWeightSpace_le_weightFiltration _ _ hi
      (single_mem_cocharacterWeightSpace_weightCocharacter w i)

end TauCeti.GeneralLinear
