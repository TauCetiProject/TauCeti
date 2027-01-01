/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Compact operators commuting with orthogonal projections

Let `V i` be pairwise orthogonal subspaces of an inner product space `H`, and let `T` be a compact
operator on `H` that commutes with the orthogonal projections to them. An eigenvector `v` of `T` for
a nonzero eigenvalue has only finitely many nonzero components in the `V i`: they are pairwise
orthogonal vectors of the same eigenspace of `T`, which is finite dimensional. Hence `v` is a finite
sum of its components if it lies in the closure of the sum of the `V i`.

This gives a criterion for a subspace `A` of `H` to be the *algebraic* direct sum of its
intersections with the `V i`, when `H` is only the Hilbert sum of the `V i`.

## Main results

* `IsCompactOperator.finite_setOf_starProjection_apply_ne_zero`: an eigenvector, for a nonzero
  eigenvalue, of a compact operator that commutes with the projections has finitely many nonzero
  components.
* `IsCompactOperator.exists_eq_sum_starProjection`: such a vector is the sum of finitely many of its
  components, if it lies in the closure of the sum of the subspaces.
* `OrthogonalFamily.isInternal_submoduleOf`: if the projections preserve `A`, and every vector of
  `A` is fixed by a compact operator that commutes with them, then `A` is the algebraic direct sum
  of its intersections with the subspaces.
-/

public section

open Module

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]

/-- Let `v` be an eigenvector, for a nonzero eigenvalue, of a compact operator that commutes with
the orthogonal projections to pairwise orthogonal subspaces. Then only finitely many of these
subspaces are not orthogonal to `v`. -/
theorem IsCompactOperator.finite_setOf_starProjection_apply_ne_zero {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : ∀ i, Commute (V i).starProjection T) {c : 𝕜} (hc : c ≠ 0)
    {v : H} (hv : T v = c • v)
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) :
    {i | (V i).starProjection v ≠ 0}.Finite := by
  -- The components of `v` are pairwise orthogonal vectors of an eigenspace of `T`.
  have := hTc.finiteDimensional_eigenspace hc
  have hmem (i : ι) : (V i).starProjection v ∈ End.eigenspace (T : End 𝕜 H) c := by
    rw [End.mem_eigenspace_iff]
    simpa [hv] using congr($(hT i) v).symm
  have hli : LinearIndependent 𝕜 fun i : {i | (V i).starProjection v ≠ 0} ↦
      (⟨(V i).starProjection v, hmem i⟩ : End.eigenspace (T : End 𝕜 H) c) :=
    .of_comp (Submodule.subtype _) <| linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i ↦ i.property) fun i j hij ↦ (hV.isOrtho (Subtype.coe_injective.ne hij)).inner_eq
        ((V i).starProjection_apply_mem v) ((V j).starProjection_apply_mem v)
  exact Set.finite_coe_iff.1 hli.finite

/-- **Eigenvectors of compact operators are finite sums of their components.** Let `v` be an
eigenvector, for a nonzero eigenvalue, of a compact operator that commutes with the orthogonal
projections to pairwise orthogonal subspaces. If `v` lies in the closure of the sum of these
subspaces, then it is the sum of finitely many of its projections to them. -/
theorem IsCompactOperator.exists_eq_sum_starProjection {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hT : ∀ i, Commute (V i).starProjection T) {c : 𝕜} (hc : c ≠ 0)
    {v : H} (hv : T v = c • v)
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ)
    (hmem : v ∈ (⨆ i, V i).topologicalClosure) :
    ∃ s : Finset ι, v = ∑ i ∈ s, (V i).starProjection v :=
  have hfin := hTc.finite_setOf_starProjection_apply_ne_zero hT hc hv hV
  ⟨hfin.toFinset, (hV.hasSum_starProjection hmem).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ by simpa using hi)⟩

/-- **From Hilbert sums to algebraic direct sums.** Let `V i` be pairwise orthogonal subspaces, and
let `A` be a subspace of the closure of their sum that is preserved by the orthogonal projections to
the `V i`. Suppose that every vector of `A` is fixed by a compact operator that commutes with these
projections. Then `A` is the algebraic direct sum of the intersections `A ∩ V i`. -/
theorem OrthogonalFamily.isInternal_submoduleOf [DecidableEq ι]
    (hV : OrthogonalFamily 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) {A : Submodule 𝕜 H}
    (hAV : A ≤ (⨆ i, V i).topologicalClosure) (hA : ∀ i, ∀ v ∈ A, (V i).starProjection v ∈ A)
    (hfix : ∀ v ∈ A, ∃ T : H →L[𝕜] H,
      IsCompactOperator T ∧ (∀ i, Commute (V i).starProjection T) ∧ T v = v) :
    DirectSum.IsInternal fun i ↦ (V i).submoduleOf A := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨OrthogonalFamily.independent (𝕜 := 𝕜) (.of_pairwise fun i j hij ↦
      Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy ↦ (hV.isOrtho hij).inner_eq hx hy),
    eq_top_iff.2 fun ⟨v, hv⟩ _ ↦ ?_⟩
  obtain ⟨T, hTc, hT, hTv⟩ := hfix v hv
  obtain ⟨s, hs⟩ := hTc.exists_eq_sum_starProjection hT one_ne_zero (by rw [hTv, one_smul]) hV
    (hAV hv)
  have hv' : (⟨v, hv⟩ : A) = ∑ i ∈ s, ⟨(V i).starProjection v, hA i v hv⟩ :=
    Subtype.ext (by simpa using hs)
  rw [hv']
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i ((V i).starProjection_apply_mem v)
