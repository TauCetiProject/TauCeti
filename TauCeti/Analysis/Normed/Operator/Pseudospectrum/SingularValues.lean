/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Normed.Operator.Pseudospectrum.Basic

/-!
# Pseudospectra and least singular values

The least singular value of the shifted matrix gives a membership test for the Euclidean
pseudospectrum, including at eigenvalues where the shift is singular. We first identify the
threshold on an arbitrary nonzero finite-dimensional inner product space using
`LinearMap.isLeast_minimalStretch`. In dimension zero the pseudospectrum is empty, while
the minimal stretch is zero, so a positive tolerance would give a false positive.

Reference: L. N. Trefethen and M. Embree, *Spectra and Pseudospectra* (2005), (2.10), p. 17.
-/

public section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A point belongs to the pseudospectrum exactly when the minimal stretch of the
shifted operator is strictly below the tolerance. -/
theorem ContinuousLinearMap.mem_pseudospectrum_iff_minimalStretch_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Nontrivial E] (T : E →L[𝕜] E) (ε : ℝ) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔ (z • (1 : E →L[𝕜] E) - T).toLinearMap.minimalStretch < ε := by
  rw [T.pseudospectrum_eq_setOf_exists_norm_eq_one]
  have h := (z • (1 : E →L[𝕜] E) - T).toLinearMap.isLeast_minimalStretch
  constructor
  · rintro ⟨v, hv, hlt⟩
    exact lt_of_le_of_lt (h.2 ⟨v, by simpa using hv, rfl⟩) (by simpa using hlt)
  · intro hlt
    obtain ⟨v, hv, heq⟩ := h.1
    exact ⟨v, by simpa using hv, by simpa using heq.trans_lt hlt⟩

/-- Euclidean pseudospectrum membership is tested by the last singular value of
`z • 1 - A`, indexed from zero. -/
theorem Matrix.mem_pseudospectrum_toEuclideanCLM_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι 𝕜) (ε : ℝ) (z : 𝕜) :
    z ∈ (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).pseudospectrum ε ↔
      (z • (1 : Matrix ι ι 𝕜) - A).toEuclideanLin.singularValues (Fintype.card ι - 1) < ε := by
  rw [ContinuousLinearMap.mem_pseudospectrum_iff_minimalStretch_lt,
    LinearMap.minimalStretch_def, finrank_euclideanSpace,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_sub, map_smul, map_one]
