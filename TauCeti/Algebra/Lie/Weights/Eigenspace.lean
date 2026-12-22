/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.Algebra.Lie.Weights.Dimension
public import TauCeti.LinearAlgebra.RootSystem.AdjointProfile
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Eigenspace dimensions from Cartan weights

Let `L` have non-degenerate Killing form over a characteristic-zero field, with a splitting
Cartan subalgebra `H`. Elements of `H` act semisimply on finite-dimensional `L`-modules, so
generalized and honest eigenspaces coincide. The eigenspace at a scalar is therefore the direct
sum of the weight spaces whose weights take that value, and its dimension is the sum of their
multiplicities. On the adjoint module every nonzero root space is a line,
whereas the zero root space is the Cartan subalgebra. Consequently the dimension of an adjoint
eigenspace is the number of roots taking that value, plus the rank in degree zero.

This root-counting formula includes nonregular elements: roots vanishing at the element
contribute to the zero eigenspace in addition to the Cartan subalgebra. It applies also at zero,
where the whole Lie algebra is the zero eigenspace.

When the simple roots take integer labels `a` at a Cartan element `h`, the multiplicity at an
integer `m` counts the roots whose simple-root coefficient column has dot product `m` with the
labels, with `dim H` added at `m = 0`: it is the adjoint root profile `D(a)_m`
(`RootPairing.Base.finrank_ad_eigenspace_eq_adjointProfile`). Summing over the degrees `j ≤ i`,
the dimensions of the weight filtration of `h` on `L` are the cumulative profile
(`RootPairing.Base.finrank_weightFiltration_eq_finsum_adjointProfile`).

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

open Finset

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **The adjoint eigenspace dimensions of a Cartan element are its adjoint root profile.** If the
simple roots take integer values `a` at `h ∈ H`, then the eigenspace of `ad h` at an integer `m`
has dimension `D(a)_m`: the number of roots on which the labels take the value `m`, plus the rank
when `m = 0`. -/
theorem finrank_ad_eigenspace_eq_adjointProfile
    (b : (IsKilling.rootSystem H).Base) (h : H) (a : b.support → ℤ)
    (ha : ∀ i : b.support, (i : Weight K H L) h = (a i : K)) (m : ℤ) :
    finrank K ((ad K L (h : L)).eigenspace (m : K)) = b.adjointProfile a m := by
  classical
  have heval (α : H.root) :
      (α : Weight K H L) h = ((∑ i, b.rootCoefficients α i * a i : ℤ) : K) := by
    have hα := congrArg (fun f : Dual K H ↦ f h) (b.sum_rootCoefficients_smul_root α)
    simpa [ha, Int.cast_sum, Int.cast_mul] using hα.symm
  have hrank : finrank K H = #b.support := by
    simpa using Module.finrank_eq_card_basis b.toWeightBasis
  rw [H.finrank_ad_eigenspace_eq_ite_finrank_cartan_add_card_root, adjointProfile_apply, hrank]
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

/-- **The adjoint weight filtration of a Cartan element is the cumulative adjoint root profile.**
If the simple roots take integer values `a` at `h ∈ H`, the `i`-th step of the weight filtration of
`h` on `L` has dimension `∑_(j ≤ i) D(a)_j`. -/
theorem finrank_weightFiltration_eq_finsum_adjointProfile
    (b : (IsKilling.rootSystem H).Base) (h : H) (a : b.support → ℤ)
    (ha : ∀ i : b.support, (i : Weight K H L) h = (a i : K)) (i : ℤ) :
    finrank K (TauCeti.weightFiltration K (h : L) L i) =
      ∑ᶠ j ∈ Set.Iic i, b.adjointProfile a j := by
  have had : toEnd K L L (h : L) = ad K L (h : L) := LinearMap.ext fun y ↦ by
    rw [LieModule.toEnd_apply_apply, ad_apply]
  rw [TauCeti.finrank_weightFiltration_eq_finsum, had]
  exact finsum_congr fun j ↦ finsum_congr fun _ ↦ b.finrank_ad_eigenspace_eq_adjointProfile h a ha j

end RootPairing.Base
