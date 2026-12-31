/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic

/-!
# The sign-block diagonal subalgebra and conjugate transpose

Conjugate transpose preserves the subalgebra of complex matrices that have zero entries
between indices of different signs.
-/

public section

open Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- The conjugate transpose of a matrix block diagonal for `ε` is block diagonal for `ε`. -/
theorem conjTranspose_mem_blockDiagonalSubalgebra {b : Matrix ι ι ℂ}
    (hb : b ∈ blockDiagonalSubalgebra ε) : bᴴ ∈ blockDiagonalSubalgebra ε := by
  simp only [mem_blockDiagonalSubalgebra_iff_apply_eq_zero] at hb ⊢
  exact fun i j hij ↦ by simp [hb j i hij.symm]

end TauCeti.Fock
