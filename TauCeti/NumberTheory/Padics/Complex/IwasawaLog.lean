/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.IwasawaLog.Decomposition

/-!
# The Iwasawa logarithm on the p-adic complex numbers

Density transfers admissible pairs from the algebraic closure to its completion.
This gives the branch of the logarithm vanishing at `p` on all of `ℂ_[p]`, including
arguments outside the convergence disc of the logarithm series.
It commutes with continuous field endomorphisms (`TauCeti.localIwasawaLog_map_of_continuous`).

Use `TauCeti.localIwasawaLog p ℂ_[p]` for this branch. For its restriction to finite extensions,
import `TauCeti.NumberTheory.LocalField.IwasawaLog.Basic` and use
`TauCeti.IsIwasawaLog.map_algHom_of_finiteDimensional`.

See H. Furusho, *p-adic multiple zeta values I*, §2.1, for the normalization of branches.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- Every nonzero p-adic complex number admits an Iwasawa decomposition. -/
theorem hasIwasawaDecomposition_padicComplex : HasIwasawaDecomposition p ℂ_[p] :=
  hasIwasawaDecomposition_completion_of_isAlgebraic p (PadicAlgCl p)

/-- There is exactly one logarithm on the p-adic complex numbers normalized to vanish
at zero and at `p` and agreeing with the logarithm series on principal units. -/
theorem existsUnique_isIwasawaLog_padicComplex :
    ∃! L : ℂ_[p] → ℂ_[p], IsIwasawaLog p L :=
  existsUnique_isIwasawaLog (hasIwasawaDecomposition_padicComplex p)

/-- Continuous field endomorphisms of `ℂ_[p]` commute with the normalized logarithm. -/
theorem localIwasawaLog_map_of_continuous {G : Type*} [FunLike G ℂ_[p] ℂ_[p]]
    [RingHomClass G ℂ_[p] ℂ_[p]] (σ : G) (hσ : Continuous σ) (x : ℂ_[p]) :
    localIwasawaLog p ℂ_[p] (σ x) = σ (localIwasawaLog p ℂ_[p] x) := by
  have h := hasIwasawaDecomposition_padicComplex p
  have hL := isIwasawaLog_localIwasawaLog h
  exact (hL.map_of_continuous hL h σ hσ x).symm

end TauCeti
