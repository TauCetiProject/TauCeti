/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Weights of subspaces stable under the Lie algebra of a split torus

Let a split torus `T` map to an affine group `G` over a field of characteristic zero. Some tangent
vector `t` of `T` separates the finitely many characters occurring in `Lie G`, so the weight spaces
of `T` on `Lie G` are the eigenspaces of `ad t`. Hence a subspace of `Lie G` which is stable under
brackets with the tangent vectors of `T` is the sum of its intersections with the weight spaces.

The subspace need not be the Lie algebra of a subgroup containing the image of `T`, which is the
case treated in `TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.ClosedSubgroup`: the result
applies, for instance, to the Lie algebra of a subgroup normalized by `T`.

## Main declarations

* `Derivation.eq_iSup_inf_adjointWeightSpace_of_forall_lie_mem`: the weight decomposition of a
  subspace stable under the Lie algebra of a split torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open Module TauCeti

namespace Derivation

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {σ : Type*}

attribute [local instance] adjointComodule

/-- **A subspace of the Lie algebra stable under brackets with the tangent vectors of a split torus
is the sum of its intersections with the adjoint weight spaces**, in characteristic zero. -/
theorem eq_iSup_inf_adjointWeightSpace_of_forall_lie_mem
    (π : H →ₐc[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ)))
    {S : Submodule k (Dual k (Bialgebra.CotangentSpace k H))}
    (hS : ∀ e, ∀ x ∈ S, ⁅cotangentDualLieEquiv.symm (derivationComp (B := k) π e), x⁆ ∈ S) :
    S = ⨆ α, S ⊓ adjointWeightSpace π α := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let _ := Classical.decEq (Multiplicative (σ →₀ ℤ))
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  obtain ⟨e, he⟩ :=
    ((finite_nontrivialAdjointWeights π).insert 1).exists_splitTorus_derivation_injOn (K := k)
  let f := LieAlgebra.ad k (Dual k (Bialgebra.CotangentSpace k H))
    (cotangentDualLieEquiv.symm (derivationComp (B := k) π e))
  let c (α : Multiplicative (σ →₀ ℤ)) : k := Bialgebra.CounitAlgebra.algEquivSelf k
    (MonoidAlgebra k (Multiplicative (σ →₀ ℤ))) k (e (MonoidAlgebra.single α 1))
  have hbot {α} (hα : α ∉ insert 1 (nontrivialAdjointWeights π)) : adjointWeightSpace π α = ⊥ := by
    rw [Set.mem_insert_iff, not_or] at hα
    exact adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hα.1 hα.2
  have hle (α) : adjointWeightSpace π α ≤ f.eigenspace (c α) := fun x hx ↦
    End.mem_eigenspace_iff.mpr
      (lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx)
  have htop : ⨆ α, adjointWeightSpace π α = ⊤ :=
    (isInternal_adjointWeightSpace π).submodule_iSup_eq_top
  have hf : ⨆ μ, f.eigenspace μ = ⊤ :=
    top_le_iff.mp (htop.ge.trans (iSup_le fun α ↦ (hle α).trans (le_iSup f.eigenspace (c α))))
  refine (Submodule.eq_iSup_inf_genEigenspace 1 (f := f) (hS e) hf).le.trans (iSup_le fun μ ↦ ?_)
  by_cases hμ : ∃ α ∈ insert 1 (nontrivialAdjointWeights π), c α = μ
  · -- An eigenvalue attained at a weight `α` has eigenspace `𝔤_α`, since `e` separates the weights.
    obtain ⟨α, hα, rfl⟩ := hμ
    refine le_iSup_of_le α (inf_le_inf_left S (le_of_eq ?_))
    rw [adjointWeightSpace_eq_weightSpace,
      DiagonalizableGroup.weightSpace_eq_eigenspace_differential_of_injOn _ π e
        (fun β hβ ↦ (adjointWeightSpace_eq_weightSpace π β).symm.trans (hbot hβ)) he hα]
    exact congrArg (End.eigenspace · (c α))
      (LinearMap.ext fun x ↦ (differential_adjointComodule _ x).symm)
  · -- Any other eigenspace is zero, since the weight spaces already span.
    have h : (⊤ : Submodule k _) ≤ ⨆ ν, ⨆ _ : ν ≠ μ, f.eigenspace ν := by
      refine htop.ge.trans (iSup_le fun α ↦ ?_)
      by_cases hα : α ∈ insert 1 (nontrivialAdjointWeights π)
      · exact (hle α).trans (le_iSup₂_of_le (c α) (fun h ↦ hμ ⟨α, hα, h⟩) le_rfl)
      · exact (hbot hα).trans_le bot_le
    have h' : f.eigenspace μ = ⊥ := by
      simpa only [top_le_iff.mp h, disjoint_top] using f.eigenspaces_iSupIndep μ
    exact inf_le_right.trans (h'.trans_le bot_le)

end Derivation
