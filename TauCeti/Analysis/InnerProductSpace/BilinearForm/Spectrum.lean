/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.BilinearForm.End

/-!
# Eigenbasis evaluation for real bilinear forms

Raising an index identifies a symmetric bilinear form with a symmetric endomorphism. Evaluating
the form on an eigenvector in the first argument scales its inner product with the second argument
by the corresponding eigenvalue.
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace LinearMap.IsSymmetric

/-- A bilinear form evaluated on an eigenvector of its associated symmetric endomorphism. -/
theorem bilinForm_apply_eigenvectorBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E}
    (h : (bilinFormToEnd B).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n)
    (v : E) :
    B (h.eigenvectorBasis hn i) v = h.eigenvalues hn i * ⟪h.eigenvectorBasis hn i, v⟫_ℝ := by
  rw [← B.inner_bilinFormToEnd_left, h.apply_eigenvectorBasis, real_inner_smul_left,
    RCLike.ofReal_real_eq_id, id_eq]

end LinearMap.IsSymmetric
