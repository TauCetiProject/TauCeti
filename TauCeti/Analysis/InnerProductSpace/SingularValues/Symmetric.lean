/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Singular values of a symmetric operator

Sorting an orthonormal eigenbasis by decreasing absolute eigenvalue gives a singular basis.
Thus `LinearMap.IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues` identifies the
singular values with the absolute eigenvalues, including multiplicities.
-/

public section

open Module (finrank)

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Singular values of a symmetric operator.** Up to order, the singular values of a symmetric
operator are the absolute values of its eigenvalues. -/
theorem IsSymmetric.exists_perm_singularValues_eq_abs_eigenvalues {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, T.singularValues i = |hT.eigenvalues hn (π i)| := by
  -- In an eigenbasis `T` is diagonal; list its entries by decreasing absolute value.
  let π := Tuple.sortDesc fun i ↦ |hT.eigenvalues hn i|
  refine ⟨π, fun i ↦ ?_⟩
  have h := Matrix.singularValues_toLin_diagonal (hT.eigenvectorBasis hn)
    (RCLike.ofReal ∘ hT.eigenvalues hn) π
    (by simpa only [Function.comp_def, RCLike.norm_ofReal] using
      Tuple.antitone_sortDesc fun i ↦ |hT.eigenvalues hn i|) i
  rwa [← hT.toMatrix_eigenvectorBasis hn, Matrix.toLin_toMatrix, Function.comp_apply,
    RCLike.norm_ofReal] at h

end LinearMap
