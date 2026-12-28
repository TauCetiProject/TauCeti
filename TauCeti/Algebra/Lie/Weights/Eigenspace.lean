/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Dimension
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
-- Proof-only: a Killing Lie algebra is finite over the base ring.
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic

/-!
# Eigenspace dimensions from Cartan weights

Let `L` have non-degenerate Killing form over a characteristic-zero field, with a splitting
Cartan subalgebra `H`. Elements of `H` act semisimply on finite-dimensional `L`-modules, so
generalized and honest eigenspaces coincide; for the adjoint module this is
`TauCeti.genWeightSpaceOf_eq_eigenspace_ad`. The eigenspace at a scalar is therefore the direct
sum of the weight spaces whose weights take that value, and its dimension is the sum of their
multiplicities. On the adjoint module every nonzero root space is a line,
whereas the zero root space is the Cartan subalgebra. Consequently the dimension of an adjoint
eigenspace is the number of roots taking that value, plus the rank in degree zero.

This root-counting formula includes nonregular elements: roots vanishing at the element
contribute to the zero eigenspace in addition to the Cartan subalgebra. It applies also at zero,
where the whole Lie algebra is the zero eigenspace.

When the simple roots take integer labels at a Cartan element, the multiplicity at an integer
`m` counts the roots whose simple-root coefficient column has dot product `m` with the labels,
with `dim H` added at `m = 0`. This is
`RootPairing.Base.finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_rootCoefficients`.
When moreover the simple roots are numbered so that the Cartan matrix is the standard one of a
Dynkin type, these multiplicities are the adjoint root profile of the labels, computed in the pinned
root datum of that type (`RootPairing.Base.finrank_ad_eigenspace_eq_adjointRootProfile`).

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

/-- The generalized eigenspace of `ad h` at a scalar, for `h` in the Cartan subalgebra `H`, is an
honest eigenspace. This is `TauCeti.genWeightSpaceOf_eq_eigenspace` on the adjoint module, with
`ad h` in place of the action of `H` on `L`. It is not a `simp` lemma, because that lemma already
rewrites the left-hand side. -/
theorem genWeightSpaceOf_eq_eigenspace_ad (μ : K) (h : H) :
    (genWeightSpaceOf L μ h).toSubmodule = (ad K L (h : L)).eigenspace μ := by
  have := finite_of_isKilling (R := K) (L := L)
  rw [genWeightSpaceOf_eq_eigenspace, H.toEnd_eq (M := L), ad_eq_toEnd]

open scoped Classical in
/-- The multiplicity of an eigenvalue of a Cartan element is the sum of the multiplicities of
all weights taking that value. -/
theorem finrank_eigenspace_toEnd_cartan_eq_sum
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (h : H) (μ : K) :
    finrank K ((toEnd K H M h).eigenspace μ) =
      ∑ χ : Weight K H M with χ h = μ, finrank K (genWeightSpace M χ) := by
  rw [← genWeightSpaceOf_eq_eigenspace, LieSubmodule.finrank_toSubmodule,
    finrank_genWeightSpaceOf_eq_sum]

end TauCeti

namespace LieSubalgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

open scoped Classical in
/-- The adjoint eigenspace of a Cartan element counts the roots taking that value, with the
Cartan dimension added at zero. Roots vanishing at the element are counted even in degree zero.
No regularity or nonzero hypothesis on the Cartan element is required. -/
theorem finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_root (h : H) (μ : K) :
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
    exact H.sum_finrank_rootSpace_of_subset_root (Finset.filter_subset _ _)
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
theorem finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_rootCoefficients
    (b : (IsKilling.rootSystem H).Base) (h : H) (a : b.support → ℤ)
    (ha : ∀ i : b.support, (i : Weight K H L) h = (a i : K)) (m : ℤ) :
    finrank K ((ad K L (h : L)).eigenspace (m : K)) =
      (if m = 0 then finrank K H else 0) +
        (Finset.univ.filter fun α : H.root ↦ ∑ i, b.rootCoefficients α i * a i = m).card := by
  classical
  have heval (α : H.root) :
      (α : Weight K H L) h = ((∑ i, b.rootCoefficients α i * a i : ℤ) : K) := by
    have hα := congrArg (fun f : Dual K H ↦ f h) (b.sum_rootCoefficients_smul_root α)
    simpa [ha, Int.cast_sum, Int.cast_mul] using hα.symm
  rw [H.finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_root]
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

/-- **The adjoint multiplicities of a Cartan element are a root profile.** Let `σ` number the simple
roots of a base so that the Cartan matrix is the Bourbaki-numbered one of the Dynkin type `t`. If
the simple root numbered `i` takes the integer value `a i` at `h`, then the dimension of the
eigenspace of `ad h` at an integer `m` is the multiplicity of `m` in the adjoint root profile of
the labels `a`. -/
theorem finrank_ad_eigenspace_eq_adjointRootProfile (b : (IsKilling.rootSystem H).Base)
    {t : TauCeti.DynkinType} (ht : t.Valid) (σ : b.support ≃ Fin t.rank)
    (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j)) (h : H) (a : Fin t.rank → ℤ)
    (ha : ∀ i : b.support, (i : Weight K H L) h = (a (σ i) : K)) (m : ℤ) :
    finrank K ((ad K L (h : L)).eigenspace (m : K)) = t.adjointRootProfile ht a m := by
  classical
  have hrank : finrank K H = t.rank := by
    rw [← Subspace.dual_finrank_eq, finrank_eq_card_basis b.toWeightBasis, Fintype.card_congr σ,
      Fintype.card_fin]
  have := t.isReduced_simplyConnectedRootDatum ht
  let τ := σ.trans (t.simpleSupportEquivSimplyConnectedBase ht)
  have hτ (i j) : (t.simplyConnectedBase ht).cartanMatrix (τ i) (τ j) = b.cartanMatrix i j := by
    rw [hσ]
    exact t.cartanMatrix_simplyConnectedBase_apply ht (σ i) (σ j)
  rw [b.finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_rootCoefficients h (a ∘ σ) ha,
    t.adjointRootProfile_apply, hrank]
  congr 1
  refine Finset.card_equiv (b.indexEquivOfCartanMatrixEq _ τ hτ) fun α ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    TauCeti.DynkinType.simpleRootCoefficients_apply]
  rw [b.rootCoefficients_indexEquivOfCartanMatrixEq, ← σ.sum_comp]
  simp [τ]

end RootPairing.Base
