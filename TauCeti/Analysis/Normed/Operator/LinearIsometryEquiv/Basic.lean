/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The inverse of the identity linear isometric equivalence

Mathlib's `LinearIsometryEquiv` API has no simp lemma for the inverse of the identity, although the
corresponding lemmas exist for linear and continuous linear equivalences. This file supplies it.
-/

public section

namespace LinearIsometryEquiv

variable {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]

/-- The inverse of the identity linear isometric equivalence is the identity. -/
@[simp]
theorem refl_symm : (LinearIsometryEquiv.refl R E).symm = .refl R E := by
  ext x
  rw [symm_apply_eq]
  simp

end LinearIsometryEquiv
