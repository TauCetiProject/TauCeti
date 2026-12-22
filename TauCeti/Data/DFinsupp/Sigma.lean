/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.DFinsupp.Sigma

/-!
# Simp lemmas for `DFinsupp.sigmaCurryEquiv`

Provides `@[simp]` evaluation lemmas `DFinsupp.sigmaCurryEquiv_apply` and
`DFinsupp.sigmaCurryEquiv_symm_apply` identifying `DFinsupp.sigmaCurryEquiv` and its inverse with
`DFinsupp.sigmaCurry` and `DFinsupp.sigmaUncurry`.
-/

public section

namespace DFinsupp

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} {δ : ∀ i, α i → Type*} [∀ i j, Zero (δ i j)]

/-- Evaluating `DFinsupp.sigmaCurryEquiv` gives `DFinsupp.sigmaCurry`. -/
@[simp]
theorem sigmaCurryEquiv_apply (f : Π₀ i : Σ i, α i, δ i.fst i.snd) :
    sigmaCurryEquiv f = sigmaCurry f :=
  (rfl)

/-- Evaluating `DFinsupp.sigmaCurryEquiv.symm` gives `DFinsupp.sigmaUncurry`. -/
@[simp]
theorem sigmaCurryEquiv_symm_apply (f : Π₀ i, Π₀ j : α i, δ i j) :
    sigmaCurryEquiv.symm f = sigmaUncurry f :=
  (rfl)

end DFinsupp
