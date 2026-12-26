/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# Weights of the standard representation of `GL_n`

The diagonal torus of `GL_n` acts on the standard basis vector `e_l` of `kⁿ` through its `l`-th
coordinate character: `e_l` lies in the weight space of the character `e_l`.

## Main declarations

* `TauCeti.GeneralLinear.single_mem_weightSpace_diagonalTorus`: the standard basis vector `e_l`
  has the diagonal-torus weight `e_l`.
* `TauCeti.GeneralLinear.single_mem_cocharacterWeightSpace_weightCocharacter`: the standard basis
  vector `e_i` has weight `w i` for the weight cocharacter `t ↦ diag(t ^ w 0, ..., t ^ w (n - 1))`.
* `TauCeti.GeneralLinear.weightFiltration_weightCocharacter`: the step at `a` of the weight
  filtration for this cocharacter is spanned by the `e_i` with `w i ≥ a`.
-/

public section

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
