/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.FractionField
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Formal étaleness of the p-adic algebraic closure over the p-adic integers
-/

public section

namespace PadicAlgCl

variable (p : ℕ) [Fact p.Prime]

/-- The algebraic closure of `ℚ_p` is formally étale over `ℤ_p` by localization and separability. -/
theorem formallyEtale_padicInt : Algebra.FormallyEtale ℤ_[p] (PadicAlgCl p) :=
  have : Algebra.FormallyEtale ℤ_[p] ℚ_[p] := .of_isLocalization (nonZeroDivisors ℤ_[p])
  have : Algebra.FormallyEtale ℚ_[p] (PadicAlgCl p) := .of_isSeparable _ _
  .comp ℤ_[p] ℚ_[p] (PadicAlgCl p)

end PadicAlgCl
