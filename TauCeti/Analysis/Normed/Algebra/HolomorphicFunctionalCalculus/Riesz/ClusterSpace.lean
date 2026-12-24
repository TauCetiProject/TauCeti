/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.SpectralPart
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Gap
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Clusters of eigenvalues and their invariant subspaces

The *cluster space* `T.clusterSpace U` of a continuous linear operator `T` and a set `U` of scalars
is the sum of the generalized eigenspaces of `T` for its spectral values in `U`. When an operator is
perturbed, an eigenvalue of algebraic multiplicity `m` may split into a cluster of up to `m`
eigenvalues, and it is the cluster space, not the eigenspace of a single one of them, that stays
close to the original generalized eigenspace. It is invariant under every operator commuting with
`T` (`Commute.clusterSpace_mem_invtSubmodule`), in particular under `T` itself.

On a complex Banach space, if the frontier of `U` misses the spectrum of `T` and the Riesz
idempotent of the part of the spectrum in `U` has finite rank, then its range is the cluster space
(`ContinuousLinearMap.range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace`). In this case the
gap between the cluster spaces of `T` and of a nearby operator `S` is at most a constant times the
norm of `T - S` on the cluster space of `T`
(`ContinuousLinearMap.exists_eventually_gap_clusterSpace_le`).

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.3.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  Theorem 48.1.
-/

public section

open Filter Module.End Set TauCeti Topology

namespace ContinuousLinearMap

section Basic

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]

/-- The cluster space of `T` for a set `U` of scalars: the sum of the generalized eigenspaces of
`T` for its spectral values in `U`. -/
noncomputable def clusterSpace (T : E →L[𝕜] E) (U : Set 𝕜) : Submodule 𝕜 E :=
  ⨆ ν ∈ spectrum 𝕜 T ∩ U, maxGenEigenspace (T : E →ₗ[𝕜] E) ν

variable (T : E →L[𝕜] E) {U V : Set 𝕜}

theorem clusterSpace_def (U : Set 𝕜) :
    T.clusterSpace U = ⨆ ν ∈ spectrum 𝕜 T ∩ U, maxGenEigenspace (T : E →ₗ[𝕜] E) ν := (rfl)

variable {T}

/-- The generalized eigenspaces for the scalars in `U` lie in the cluster space of `U`. -/
theorem maxGenEigenspace_le_clusterSpace {ν : 𝕜} (hν : ν ∈ U) :
    maxGenEigenspace (T : E →ₗ[𝕜] E) ν ≤ T.clusterSpace U := by
  by_cases h : ν ∈ spectrum 𝕜 T
  · exact le_biSup (maxGenEigenspace (T : E →ₗ[𝕜] E)) (show ν ∈ spectrum 𝕜 T ∩ U from ⟨h, hν⟩)
  · exact (T.maxGenEigenspace_eq_bot_of_notMem_spectrum h).trans_le bot_le

/-- A subspace contains the cluster space of `U` exactly when it contains the generalized
eigenspaces for all scalars in `U`. -/
theorem clusterSpace_le_iff {G : Submodule 𝕜 E} :
    T.clusterSpace U ≤ G ↔ ∀ ν ∈ U, maxGenEigenspace (T : E →ₗ[𝕜] E) ν ≤ G :=
  ⟨fun h _ hν ↦ (maxGenEigenspace_le_clusterSpace hν).trans h,
    fun h ↦ iSup₂_le fun ν hν ↦ h ν hν.2⟩

/-- The vectors of the cluster space of `U` are the finite sums of generalized eigenvectors for
scalars in `U`. -/
theorem mem_clusterSpace_iff {x : E} :
    x ∈ T.clusterSpace U ↔ ∃ f : 𝕜 →₀ E, (f.support : Set 𝕜) ⊆ U ∧
      (∀ ν, f ν ∈ maxGenEigenspace (T : E →ₗ[𝕜] E) ν) ∧ f.sum (fun _ y ↦ y) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [clusterSpace_def, Submodule.mem_iSup_iff_exists_finsupp] at hx
    obtain ⟨f, hf, hfx⟩ := hx
    have hle (ν : 𝕜) : ⨆ _ : ν ∈ spectrum 𝕜 T ∩ U, maxGenEigenspace (T : E →ₗ[𝕜] E) ν ≤
        maxGenEigenspace (T : E →ₗ[𝕜] E) ν := iSup_const_le
    refine ⟨f, fun ν hν ↦ ?_, fun ν ↦ hle ν (hf ν), hfx⟩
    by_contra hνU
    have h := hf ν
    rw [iSup_neg fun h ↦ hνU h.2, Submodule.mem_bot] at h
    exact Finsupp.mem_support_iff.1 hν h
  · rintro ⟨f, hfU, hf, rfl⟩
    exact Submodule.sum_mem _ fun ν hν ↦ maxGenEigenspace_le_clusterSpace (hfU hν) (hf ν)

@[gcongr]
theorem clusterSpace_mono (h : U ⊆ V) : T.clusterSpace U ≤ T.clusterSpace V :=
  clusterSpace_le_iff.2 fun _ hν ↦ maxGenEigenspace_le_clusterSpace (h hν)

variable (T) in
/-- The cluster space of a union is the sum of the cluster spaces. -/
theorem clusterSpace_union (U V : Set 𝕜) :
    T.clusterSpace (U ∪ V) = T.clusterSpace U ⊔ T.clusterSpace V := by
  simp only [clusterSpace_def, inter_union_distrib_left, iSup_union]

/-- The cluster spaces of `T` are invariant under every operator commuting with `T`, in particular
under `T` itself. -/
theorem _root_.Commute.clusterSpace_mem_invtSubmodule {S : E →L[𝕜] E} (h : Commute S T)
    (U : Set 𝕜) : T.clusterSpace U ∈ invtSubmodule (S : E →ₗ[𝕜] E) := by
  rw [mem_invtSubmodule, clusterSpace_le_iff]
  exact fun ν hν x hx ↦ maxGenEigenspace_le_clusterSpace hν
    (mapsTo_maxGenEigenspace_of_comm (h.symm.map toLinearMapRingHom) ν hx)

variable (T) in
@[simp]
theorem clusterSpace_empty : T.clusterSpace ∅ = ⊥ := by
  simp [clusterSpace_def]

/-- If `μ` is the only spectral value of `T` in `U`, the cluster space of `U` is the generalized
eigenspace for `μ`. -/
theorem clusterSpace_eq_maxGenEigenspace {μ : 𝕜} (h : spectrum 𝕜 T ∩ U = {μ}) :
    T.clusterSpace U = maxGenEigenspace (T : E →ₗ[𝕜] E) μ := by
  simp [clusterSpace_def, h]

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E} {U : Set ℂ}

/-- If the frontier of `U` misses the spectrum of `T` and the Riesz idempotent of the part of the
spectrum in `U` has finite rank, then its range is the cluster space of `U`. -/
theorem range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace
    (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).range] :
    (rieszIdempotent T (spectrumClopensOf T U)).range = T.clusterSpace U := by
  rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace, image_coe_spectrumClopensOf h,
    clusterSpace_def]

/-- **The gap between cluster spaces.** Let the frontier of `U` miss the spectrum of a bounded
operator `T` on a complex Banach space, and let the Riesz idempotent of the part of the spectrum in
`U` have finite rank. For all operators `S` near `T` in norm, the gap between the cluster spaces of
`T` and `S` for `U` is at most a constant times the norm of `T - S` on the cluster space of `T`. -/
theorem exists_eventually_gap_clusterSpace_le (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).range] :
    ∃ c : ℝ, ∀ᶠ S in 𝓝 T, (T.clusterSpace U).gap (S.clusterSpace U) ≤
      c * ‖(T - S) ∘L (T.clusterSpace U).subtypeL‖ := by
  obtain ⟨c, hc⟩ := exists_eventually_gap_range_rieszIdempotent_le h
  refine ⟨c, ?_⟩
  filter_upwards [hc, spectrum.eventually_disjoint_of_isClosed isClosed_frontier h,
    eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumClopensOf h]
    with S hS hσ ⟨e⟩
  have := e.toLinearEquiv.finiteDimensional
  rwa [range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace h,
    range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace hσ] at hS

end ContinuousLinearMap
