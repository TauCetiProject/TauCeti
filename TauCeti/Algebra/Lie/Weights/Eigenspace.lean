/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Dimension
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Eigenspace dimensions from Cartan weights

For an element of a splitting Cartan subalgebra, the eigenspace at a scalar is the direct sum
of the weight spaces whose weights take that value. Thus its dimension is the sum of the
corresponding weight multiplicities. On the adjoint module every nonzero root space is a line,
whereas the zero root space is the Cartan subalgebra. Consequently the dimension of an adjoint
eigenspace is the number of roots taking that value, plus the rank in degree zero.

This root-counting formula includes nonregular elements: roots vanishing at the element
contribute to the zero eigenspace in addition to the Cartan subalgebra. It applies also at zero,
where the whole Lie algebra is the zero eigenspace.

## References

* W. A. de Graaf, *Computing with nilpotent orbits in simple Lie algebras of exceptional type*,
  §2: dimensions of the graded pieces from root values.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

open scoped Classical in
/-- The multiplicity of an eigenvalue of a Cartan element is the sum of the multiplicities of
all weights taking that value. -/
theorem finrank_eigenspace_toEnd_cartan_eq_sum
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (h : H) (μ : K) :
    finrank K ((toEnd K H M h).eigenspace μ) =
      ∑ χ : Weight K H M with χ h = μ, finrank K (genWeightSpace M χ) := by
  classical
  rw [← genWeightSpaceOf_eq_eigenspace, genWeightSpaceOf_eq_iSup_genWeightSpace,
    iSup_subtype', LieSubmodule.iSup_toSubmodule]
  rw [finrank_iSup_eq_sum_finrank_of_iSupIndep
    (V := fun χ : {χ : Weight K H M // χ h = μ} ↦
      (genWeightSpace M (χ.val : H → K)).toSubmodule)
    ((isInternal_genWeightSpace K H M).submodule_iSupIndep.comp Subtype.val_injective)]
  simp only [LieSubmodule.finrank_toSubmodule]
  exact (Finset.sum_subtype (Finset.univ.filter fun χ : Weight K H M ↦ χ h = μ)
    (fun χ ↦ Finset.mem_filter_univ χ) (fun χ ↦ finrank K (genWeightSpace M χ))).symm

end TauCeti

namespace LieSubalgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

open scoped Classical in
/-- The adjoint eigenspace of a Cartan element counts the roots taking that value, with the
Cartan dimension added at zero. Roots vanishing at the element are counted even in degree zero.
No regularity or nonzero hypothesis on the Cartan element is required. -/
theorem finrank_ad_eigenspace_eq_card_root (h : H) (μ : K) :
    finrank K ((ad K L (h : L)).eigenspace μ) =
      (if μ = 0 then finrank K H else 0) +
        (H.root.filter fun α ↦ α h = μ).card := by
  classical
  have hsum := TauCeti.finrank_eigenspace_toEnd_cartan_eq_sum (M := L) h μ
  rw [Finset.sum_filter, ← Finset.sum_compl_add_sum H.root] at hsum
  have hzero :
      (∑ χ ∈ H.rootᶜ, if χ h = μ then finrank K (genWeightSpace L χ) else 0) =
        if μ = 0 then finrank K H else 0 := by
    calc
      _ = ∑ χ ∈ H.rootᶜ, if μ = 0 then finrank K (genWeightSpace L χ) else 0 := by
        apply Finset.sum_congr rfl
        intro χ hχ
        have hχ0 : (χ : H → K) = 0 := by simpa using hχ
        simp [hχ0, eq_comm]
      _ = _ := by
        by_cases hμ : μ = 0
        · simp only [hμ, ↓reduceIte]
          exact H.sum_finrank_rootSpace_compl_root
        · simp only [hμ, ↓reduceIte, Finset.sum_const_zero]
  have hroot :
      (∑ χ ∈ H.root, if χ h = μ then finrank K (genWeightSpace L χ) else 0) =
        (H.root.filter fun α ↦ α h = μ).card := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_congr rfl fun χ hχ ↦
      IsKilling.finrank_rootSpace_eq_one χ
        (H.isNonZero_coe_root ⟨χ, (Finset.mem_filter.mp hχ).1⟩),
      Finset.sum_const, smul_eq_mul, mul_one]
  exact hsum.trans (congrArg₂ (· + ·) hzero hroot)

end LieSubalgebra

namespace RootPairing.Base

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

open scoped Classical in
/-- If the simple-root values of a Cartan element are integral labels, its integer adjoint
multiplicities count the dot products of the simple-root coefficient columns with those labels.
This formula includes the Cartan contribution at zero. -/
theorem finrank_ad_eigenspace_eq_card_rootCoefficients (b : (IsKilling.rootSystem H).Base)
    (h : H) (a : b.support → ℤ) (ha : ∀ i : b.support, (i : Weight K H L) h = (a i : K))
    (m : ℤ) :
    finrank K ((ad K L (h : L)).eigenspace (m : K)) =
      (if m = 0 then finrank K H else 0) +
        (Finset.univ.filter fun α : H.root ↦ ∑ i, b.rootCoefficients α i * a i = m).card := by
  classical
  have heval (α : H.root) :
      (α : Weight K H L) h = ((∑ i, b.rootCoefficients α i * a i : ℤ) : K) := by
    have hα := congrArg (fun f : Dual K H ↦ f h) (b.sum_rootCoefficients_smul_root α)
    simpa [ha, Int.cast_sum, Int.cast_mul] using hα.symm
  rw [H.finrank_ad_eigenspace_eq_card_root]
  simp only [Int.cast_eq_zero]
  congr 1
  apply Finset.card_bij
    (fun χ hχ ↦ (⟨χ, (Finset.mem_filter.mp hχ).1⟩ : H.root))
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Int.cast_injective (α := K)
    exact (heval ⟨χ, (Finset.mem_filter.mp hχ).1⟩).symm.trans (Finset.mem_filter.mp hχ).2
  · intro χ hχ ψ hψ heq
    exact congrArg Subtype.val heq
  · intro α hα
    refine ⟨α.val, Finset.mem_filter.mpr ⟨α.property, ?_⟩, rfl⟩
    rw [heval α, (Finset.mem_filter.mp hα).2]

end RootPairing.Base
