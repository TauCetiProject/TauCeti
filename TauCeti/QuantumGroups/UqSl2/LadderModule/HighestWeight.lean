/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.QuantumGroups.UqSl2.HighestWeight

/-!
# Highest-weight vectors as multiplicity spaces

At a generic parameter, evaluation at the highest vector identifies maps from a signed ladder
module `L_m^ε` to a finite-dimensional native quantum-group module `V` with the vectors of
`V` of weight `ε q^m` killed by the raising generator `E`. Thus multiplicities can be computed
using vectors rather than module maps. No decomposition of the target is chosen or assumed. The
evaluation map itself exists at every nonzero parameter and for an arbitrary target module.

The highest-vector construction follows A. Virelizier, *Quantum groups*, Section 3.3,
Proposition 3.7, p. 12, and the normalization of Section 4.1, p. 13. The signed family uses
`lift`, `hom_ext`, and `TauCeti.UqSl2.f_pow_succ_smul_eq_zero_of_highest_weight_vector`
from Tau Ceti's native ladder and highest-weight theory.
-/

public noncomputable section

namespace TauCeti.UqSl2.LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {m : ℕ} {ε : ℤˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V]
  [IsScalarTower ℂ (UqSl2 q) V]

/-- Evaluation at the highest vector `v₀`, as a complex-linear map from module maps
`L_m^ε → V` to the vectors of `V` of weight `ε q^m` killed by `E`. This map needs neither a
generic parameter nor a finite-dimensional target. -/
def highestWeightEvaluation :
    (LadderModule q m ε →ₗ[UqSl2 q] V) →ₗ[ℂ]
      ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker) :=
  LinearMap.codRestrict _ (LinearMap.applyₗ' ℂ (vec q m ε 0)) fun φ ↦ by
    constructor
    · exact map_weightSpace_le φ _
        (Submodule.mem_map_of_mem (mem_weightSpace_iff.mpr (by simp)))
    · apply LinearMap.mem_ker.mpr
      simp only [Algebra.lsmul_coe, LinearMap.applyₗ'_apply_apply]
      rw [← φ.map_smul]
      simp

/-- Evaluation reads the image of the highest ladder vector. -/
@[simp]
theorem highestWeightEvaluation_apply (φ : LadderModule q m ε →ₗ[UqSl2 q] V) :
    (highestWeightEvaluation φ : V) = φ (vec q m ε 0) := (rfl)

/-- At a generic parameter, for finite-dimensional `V`, evaluation at the highest vector is a
linear equivalence from module maps `L_m^ε → V` to the vectors of weight `ε q^m` killed by `E`. -/
def highestWeightEquiv (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V] :
    (LadderModule q m ε →ₗ[UqSl2 q] V) ≃ₗ[ℂ]
      ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker) :=
  LinearEquiv.ofBijective highestWeightEvaluation ⟨by
    intro φ ψ h
    exact hom_ext (quantumFactorial_ne_zero hq _) (congrArg Subtype.val h), by
    intro v
    have he : e q • (v : V) = 0 := v.property.2
    refine ⟨lift hq v.property.1 he
      (f_pow_succ_smul_eq_zero_of_highest_weight_vector hq v.property.1 he), ?_⟩
    apply Subtype.ext
    exact lift_vec_zero hq _ _ _⟩

/-- The equivalence evaluates a module map at the highest vector. -/
@[simp]
theorem highestWeightEquiv_apply (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V]
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) :
    (highestWeightEquiv hq φ : V) = φ (vec q m ε 0) := (rfl)

/-- The module map determined by a highest-weight vector sends the highest vector to it. -/
@[simp]
theorem highestWeightEquiv_symm_apply_vec_zero (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (v : ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker)) :
    (highestWeightEquiv hq).symm v (vec q m ε 0) = (v : V) := by
  exact congrArg Subtype.val ((highestWeightEquiv hq).apply_symm_apply v)

/-- The inverse highest-weight equivalence is the canonical ladder lift of the given vector. -/
theorem highestWeightEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (v : ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker)) :
    (highestWeightEquiv hq).symm v =
      lift hq v.property.1 v.property.2
        (f_pow_succ_smul_eq_zero_of_highest_weight_vector hq v.property.1 v.property.2) := by
  apply hom_ext (quantumFactorial_ne_zero hq _)
  exact (highestWeightEquiv_symm_apply_vec_zero hq v).trans
    (lift_vec_zero hq v.property.1 v.property.2
      (f_pow_succ_smul_eq_zero_of_highest_weight_vector hq v.property.1 v.property.2)).symm

/-- The inverse highest-weight equivalence sends `v_j` to the normalized lowering string of the
given highest-weight vector. -/
theorem highestWeightEquiv_symm_apply_vec (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (v : ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker)) (j : ℕ) :
    (highestWeightEquiv hq).symm v (vec q m ε j) =
      (quantumFactorial q j)⁻¹ • f q ^ j • (v : V) := by
  rw [highestWeightEquiv_symm_apply]
  exact lift_vec hq v.property.1 v.property.2
    (f_pow_succ_smul_eq_zero_of_highest_weight_vector hq v.property.1 v.property.2) j

end TauCeti.UqSl2.LadderModule
