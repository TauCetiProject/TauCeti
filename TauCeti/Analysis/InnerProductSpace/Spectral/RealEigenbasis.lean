/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Real eigenvalues in a Hilbert eigenbasis

The compact spectral theorem supplies eigenvalues in the scalar field. For symmetric
operators the eigenvalues are real, so one can sum and compare them in ℝ even when
the Hilbert space is complex.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {T : E →L[𝕜] E}

/-- A compact symmetric operator admits a Hilbert eigenbasis with real eigenvalues,
including a basis for its kernel. -/
theorem exists_hilbertBasis_apply_eq_ofReal_smul (hT : IsCompactOperator T)
    (hT' : (T : E →ₗ[𝕜] E).IsSymmetric) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E) (μ : s → ℝ),
      ∀ i, T (b i) = (μ i : 𝕜) • b i := by
  obtain ⟨s, b, ν, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hT hT'
  refine ⟨s, b, fun i ↦ RCLike.re (ν i), fun i ↦ ?_⟩
  rw [hb, RCLike.conj_eq_iff_re.mp (hT'.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))]
  exact (hev i).apply_eq_smul

end ContinuousLinearMap
