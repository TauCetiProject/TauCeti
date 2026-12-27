/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Operator

/-!
# Spectral coordinates of the operator of a compact form pair

When a Hilbert basis of the ambient space consists of images of variational eigenvectors,
the represented operator is a diagonal partial map in that basis. The equality
`TauCeti.CompactFormPair.closedFormOperator_eq_diagonalPMap` gives the operator's expansion,
graph-norm Parseval identity and finite-span core through the diagonal API. The domain
criterion `TauCeti.CompactFormPair.mem_operatorDomainV_iff_summable` uses the squares of the
eigenvalues, whereas the form-domain criterion uses their first powers.

Compactness ensures that each bounded interval meets only finitely many eigenvalues, so the
spectrum is the set of eigenvalues. The results allow arbitrary index types and include
finite-dimensional and zero-dimensional ambient spaces.

The diagonalization uses `LinearPMap.IsFormalAdjoint.eq_diagonalPMap`, the closed symmetric
operator version of the eigenbasis criterion for a diagonal operator.
-/

public section

open LinearPMap
open scoped InnerProductSpace

namespace TauCeti.CompactFormPair

variable {𝕜 V H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}
  {b : HilbertBasis ι 𝕜 H} {u : ι → V} {lam : ι → ℝ}
  (hb : ∀ i, P.inclusion (u i) = b i) (heq : ∀ i, u i ∈ P.formEigenspace (lam i))

include hb heq

/-- The operator of a compact form pair acts as the diagonal partial map with coefficients
`λ i` in any Hilbert basis of images of variational eigenvectors. The equality includes the
operator domains. -/
theorem closedFormOperator_eq_diagonalPMap [CompleteSpace V] :
    ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form =
      b.diagonalPMap (fun i ↦ (lam i : 𝕜)) := by
  obtain ⟨α, hα⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  apply (ContinuousLinearMap.isFormalAdjoint_closedFormOperator _ _ _ _ P.hermitian).eq_diagonalPMap
    (ContinuousLinearMap.isClosed_closedFormOperator _ _ _ _ hα)
  intro i
  have hi : b i ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).domain := hb i ▸ inclusion_mem_domain_closedFormOperator_iff.2
        (formEigenspace_le_operatorDomainV _ (heq i))
  exact ⟨hi, (closedFormOperator_apply_eq_smul_iff ⟨b i, hi⟩).2 ⟨u i, heq i, hb i⟩⟩

/-- A vector of the form domain belongs to the operator domain if and only if its Fourier
coefficients in the ambient eigenbasis are square-summable after multiplication by the
eigenvalues. -/
theorem mem_operatorDomainV_iff_summable [CompleteSpace V] {w : V} :
    w ∈ P.operatorDomainV ↔ Summable fun i ↦ lam i ^ 2 * ‖⟪b i, P.inclusion w⟫_𝕜‖ ^ 2 := by
  rw [← inclusion_mem_domain_closedFormOperator_iff, closedFormOperator_eq_diagonalPMap hb heq,
    b.mem_diagonalPMap_domain_iff]
  simp only [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- The span of the ambient eigenbasis vectors is a core for the represented operator. -/
theorem hasCore_closedFormOperator_span_range [CompleteSpace V] :
    (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).HasCore (Submodule.span 𝕜 (Set.range b)) := by
  rw [closedFormOperator_eq_diagonalPMap hb heq]
  exact b.hasCore_diagonalPMap _

/-- The spectrum of the represented operator is precisely the set of variational eigenvalues
in the given Hilbert basis. -/
theorem spectrum_closedFormOperator [CompleteSpace V] :
    (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form).spectrum =
      Set.range (fun i ↦ (lam i : 𝕜)) := by
  rw [closedFormOperator_eq_diagonalPMap hb heq, b.spectrum_diagonalPMap]
  apply Set.Subset.antisymm ?_ subset_closure
  intro z hz
  -- Eigenvalues with real part above this cutoff cannot approach z.
  let low := (fun i ↦ (lam i : 𝕜)) '' {i | lam i ≤ RCLike.re z + 1}
  have hlow : IsClosed low := by
    have hon : Orthonormal 𝕜 (fun i ↦ P.inclusion (u i)) := by
      simpa only [hb] using b.orthonormal
    exact ((finite_setOf_eigenvalue_le
      (linearIndependent_of_orthonormal_inclusion hon) heq _).image _).isClosed
  have hclosed : IsClosed (low ∪ {w : 𝕜 | RCLike.re z + 1 ≤ RCLike.re w}) :=
    hlow.union (isClosed_le continuous_const RCLike.continuous_re)
  have hsubset : Set.range (fun i ↦ (lam i : 𝕜)) ⊆
      low ∪ {w : 𝕜 | RCLike.re z + 1 ≤ RCLike.re w} := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : lam i ≤ RCLike.re z + 1
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, RCLike.ofReal_re] using (le_of_not_ge hi))
  rcases closure_minimal hsubset hclosed hz with hzlow | hzhigh
  · exact Set.image_subset_range _ _ hzlow
  · exact ((lt_add_one (RCLike.re z)).not_ge hzhigh).elim

/-- The represented operator has a bounded resolvent at `z` exactly when no basis eigenvalue
equals `z`. -/
theorem mem_continuousResolventSet_iff [CompleteSpace V] {z : 𝕜} :
    z ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).continuousResolventSet ↔ ∀ i, z ≠ (lam i : 𝕜) := by
  apply not_iff_not.mp
  rw [← LinearPMap.mem_spectrum_iff, spectrum_closedFormOperator hb heq]
  simp [eq_comm]

end TauCeti.CompactFormPair
