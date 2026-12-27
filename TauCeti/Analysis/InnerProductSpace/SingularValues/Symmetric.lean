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
  -- List the eigenvalues by decreasing absolute value.
  let π := Tuple.sortDesc fun i ↦ |hT.eigenvalues hn i|
  refine ⟨π, fun i ↦ ?_⟩
  have hsq := T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    ((hT.eigenvectorBasis hn).reindex π.symm) (μ := fun k ↦ hT.eigenvalues hn (π k) ^ 2)
    (fun a b hab ↦ by
      simpa only [sq_abs, Function.comp_apply] using pow_le_pow_left₀ (abs_nonneg _)
        (Tuple.antitone_sortDesc (fun i ↦ |hT.eigenvalues hn i|) hab) 2)
    (fun k ↦ by
      simp [hT.adjoint_eq, smul_smul, sq]) i
  rw [← abs_of_nonneg (T.singularValues_nonneg i)]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

end LinearMap
