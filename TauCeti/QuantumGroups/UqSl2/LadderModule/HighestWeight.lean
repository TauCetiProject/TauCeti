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

Evaluation at the highest vector identifies maps from a signed ladder module to a
finite-dimensional native quantum-group module with the intersection of its highest weight
space and the kernel of the raising generator. Thus multiplicities can be computed using
vectors rather than module maps. No decomposition of the target is chosen or assumed.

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

/-- Evaluation at the highest vector as a linear map into the highest-weight space killed by
`E`. This map needs neither a generic parameter nor a finite-dimensional target. -/
def highestWeightEvaluation :
    (LadderModule q m ε →ₗ[UqSl2 q] V) →ₗ[ℂ]
      ↥(weightSpace q V (ε * q ^ m) ⊓ (Algebra.lsmul ℂ ℂ V (e q)).ker) where
  toFun φ := ⟨φ (vec q m ε 0), by
    constructor
    · apply mem_weightSpace_iff.mpr
      rw [← φ.map_smul]
      simp only [k_smul_vec, mul_zero, sub_zero, zpow_natCast]
      exact LinearMapClass.map_smul_of_tower φ _ _
    · apply LinearMap.mem_ker.mpr
      simp only [Algebra.lsmul_coe]
      rw [← φ.map_smul]
      simp⟩
  map_add' _ _ := Subtype.ext (by rfl)
  map_smul' _ _ := Subtype.ext (by rfl)

/-- Evaluation reads the image of the highest ladder vector. -/
@[simp]
theorem highestWeightEvaluation_apply (φ : LadderModule q m ε →ₗ[UqSl2 q] V) :
    (highestWeightEvaluation φ : V) = φ (vec q m ε 0) := (rfl)

/-- Evaluation at the highest vector gives a vector-space isomorphism from the ladder
multiplicity space. The lowering-string bound follows from finite dimensionality. -/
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

end TauCeti.UqSl2.LadderModule
