/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Reindex
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.PurePoint
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Linear isometries with simple pure point spectrum

Let `U` be a linear isometry of a Hilbert space `H` over `𝕜 = ℝ` or `ℂ` whose eigenvectors span a
dense subspace (`LinearIsometry.purePointSubspace U = ⊤`) and whose eigenvalues are simple: every
eigenspace of `U` for an eigenvalue is a line. Choosing a unit vector in each eigenspace gives a
Hilbert basis of `H` indexed by the eigenvalues of `U`, in which `U` is diagonal
(`LinearIsometry.exists_hilbertBasis_apply_eq_smul`): eigenvectors for distinct eigenvalues are
orthogonal, and each eigenspace is spanned by its chosen vector.

Two such isometries are therefore classified by their eigenvalues. If `U` and `U'` have the same
eigenvalues, the unitary carrying the eigenbasis of `U` to that of `U'` intertwines them; conversely
a unitary intertwining two endomorphisms carries eigenvectors to eigenvectors, so they have the
same eigenvalues. Hence `V U = U' V` for some linear isometric equivalence `V : H ≃ₗᵢ[𝕜] H'`
exactly when `U` and `U'` have the same eigenvalues
(`LinearIsometry.exists_linearIsometryEquiv_iff_eigenvalues_eq`).

For the Koopman operator of an ergodic measure-preserving map with discrete spectrum, the
eigenvalues are simple, and this is the spectral form of the Halmos–von Neumann theorem
(`TauCeti.koopman_linearIsometryEquiv_iff_eigenvalues_eq`).

## References

* P. R. Halmos and J. von Neumann, *Operator methods in classical mechanics. II*, Ann. of Math.
  (2) **43** (1942), 332–350.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, §3.3.
-/

public section

open Module Module.End
open scoped InnerProductSpace

namespace LinearIsometry

variable {𝕜 H H' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] (U : H →ₗᵢ[𝕜] H) (U' : H' →ₗᵢ[𝕜] H')

/-- **An eigenbasis indexed by the eigenvalues.** A linear isometry of a Hilbert space whose
eigenvectors span a dense subspace and whose eigenvalues are simple has a Hilbert basis consisting
of one eigenvector for each eigenvalue. -/
theorem exists_hilbertBasis_apply_eq_smul [CompleteSpace H] (hU : U.purePointSubspace = ⊤)
    (hs : ∀ c, HasEigenvalue U.toLinearMap c → finrank 𝕜 (eigenspace U.toLinearMap c) = 1) :
    ∃ b : HilbertBasis {c : 𝕜 // HasEigenvalue U.toLinearMap c} 𝕜 H,
      ∀ c, U (b c) = (c : 𝕜) • b c := by
  -- In each eigenspace choose a unit vector; it spans the eigenspace, which is a line.
  have hv (c : {c : 𝕜 // HasEigenvalue U.toLinearMap c}) : ∃ v : H,
      v ∈ eigenspace U.toLinearMap c ∧ ‖v‖ = 1 ∧ eigenspace U.toLinearMap c ≤ 𝕜 ∙ v := by
    obtain ⟨w, hw, hw0⟩ := c.property.exists_hasEigenvector
    refine ⟨(‖w‖⁻¹ : 𝕜) • w, Submodule.smul_mem _ _ hw, norm_smul_inv_norm hw0, ?_⟩
    rw [Submodule.span_singleton_smul_eq (by simpa using hw0)]
    exact (eq_span_singleton_of_mem_of_finrank_eq_one (hs c c.property) hw hw0).le
  choose v hvE hv1 hvspan using hv
  have hon : Orthonormal 𝕜 v := ⟨hv1, fun i j hij ↦
    U.orthogonalFamily_eigenspaces (Subtype.coe_injective.ne hij) ⟨v i, hvE i⟩ ⟨v j, hvE j⟩⟩
  -- The span of the chosen vectors contains every eigenspace, so it is dense.
  have hsp : ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
    rw [← hU, purePointSubspace_def]
    refine Submodule.topologicalClosure_mono (iSup_le fun c ↦ ?_)
    by_cases hc : HasEigenvalue U.toLinearMap c
    · exact (hvspan ⟨c, hc⟩).trans (Submodule.span_mono (Set.singleton_subset_iff.2
        (Set.mem_range_self _)))
    · rw [hasEigenvalue_iff, not_not] at hc
      simp [hc]
  refine ⟨HilbertBasis.mk hon hsp, fun c ↦ ?_⟩
  rw [HilbertBasis.coe_mk]
  exact mem_eigenspace_iff.1 (hvE c)

/-- **Classification of linear isometries with simple pure point spectrum.** Two linear
isometries of Hilbert spaces whose eigenvectors span dense subspaces and whose eigenvalues are
simple are unitarily equivalent exactly when they have the same eigenvalues. -/
theorem exists_linearIsometryEquiv_iff_eigenvalues_eq [CompleteSpace H] [CompleteSpace H']
    (hU : U.purePointSubspace = ⊤) (hU' : U'.purePointSubspace = ⊤)
    (hs : ∀ c, HasEigenvalue U.toLinearMap c → finrank 𝕜 (eigenspace U.toLinearMap c) = 1)
    (hs' : ∀ c, HasEigenvalue U'.toLinearMap c → finrank 𝕜 (eigenspace U'.toLinearMap c) = 1) :
    (∃ V : H ≃ₗᵢ[𝕜] H', ∀ f, V (U f) = U' (V f)) ↔
      {c | HasEigenvalue U.toLinearMap c} = {c | HasEigenvalue U'.toLinearMap c} := by
  refine ⟨fun ⟨V, hV⟩ ↦ Set.ext fun c ↦
    TauCeti.hasEigenvalue_iff_of_intertwine (e := V.toLinearEquiv) hV c, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := U.exists_hilbertBasis_apply_eq_smul hU hs
  obtain ⟨b', hb'⟩ := U'.exists_hilbertBasis_apply_eq_smul hU' hs'
  -- Carry the eigenbasis of `U` to the eigenbasis of `U'` with the same eigenvalues.
  set e := Equiv.subtypeEquivRight (Set.ext_iff.1 h)
  refine ⟨b.equiv b' e, fun f ↦ ?_⟩
  have key : (b.equiv b' e : H →L[𝕜] H').comp U.toContinuousLinearMap =
      U'.toContinuousLinearMap.comp (b.equiv b' e : H →L[𝕜] H') :=
    b.ext_continuousLinearMap fun c ↦ by
      simp [hb, hb', e]
  exact DFunLike.congr_fun key f

end LinearIsometry
