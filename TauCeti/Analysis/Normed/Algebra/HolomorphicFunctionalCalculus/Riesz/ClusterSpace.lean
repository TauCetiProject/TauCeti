/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.SpectralPart
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
public import TauCeti.LinearAlgebra.Eigenspace.ClusterSpace
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Gap
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Cluster spaces and Riesz idempotents

The cluster space `T.clusterSpace U` of a continuous linear operator `T` and a set `U` of scalars is
the sum of the generalized eigenspaces of `T` for its spectral values in `U`; it is defined in
`TauCeti.LinearAlgebra.Eigenspace.ClusterSpace`.

On a complex Banach space, if the frontier of `U` misses the spectrum of `T` and the Riesz
idempotent of the part of the spectrum in `U` has finite rank, then its range is the cluster space
(`ContinuousLinearMap.range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace`). In the same way a
finite-dimensional kernel is the cluster space of the complement of `U`
(`ContinuousLinearMap.ker_rieszIdempotent_spectrumClopensOf_eq_clusterSpace_compl`). If the Riesz
idempotent has finite rank, the gap between the cluster spaces of `T` and of a nearby operator `S`
is at most a constant times the norm of `T - S` on the cluster space of `T`
(`ContinuousLinearMap.exists_eventually_gap_clusterSpace_le`).

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.3.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  Theorem 48.1.
-/

public section

open Filter TauCeti Topology

namespace ContinuousLinearMap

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

/-- If the frontier of `U` misses the spectrum of `T` and the Riesz idempotent of the part of the
spectrum in `U` has finite-dimensional kernel, then its kernel is the cluster space of the
complement of `U`. -/
theorem ker_rieszIdempotent_spectrumClopensOf_eq_clusterSpace_compl
    (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).ker] :
    (rieszIdempotent T (spectrumClopensOf T U)).ker = T.clusterSpace Uᶜ := by
  have hk := ker_rieszIdempotent T (spectrumClopensOf T U)
  rw [← spectrumClopensOf_compl h] at hk
  have : FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T Uᶜ)).range := hk ▸ ‹_›
  rw [hk, range_rieszIdempotent_spectrumClopensOf_eq_clusterSpace ((frontier_compl U).symm ▸ h)]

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
