/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Conjugation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Complex conjugation of Whittaker functions

Conjugating both parameters and the argument conjugates the value of Whittaker's functions.
For the principal branches we exclude the negative real axis, where conjugation exchanges
the two shores of the cut. On the logarithmic plane there is no restriction.

These identities relate the two choices of sign in the Whittaker representations of Coulomb
waves. They use the conjugation laws for the regularized hypergeometric series
(`Complex.regularizedHGFun_map_conj`) and Tricomi's function (`Complex.kummerU_conj`,
`Complex.kummerULog_conj`).
-/

public section

open scoped ComplexConjugate Real

namespace Complex

/-- Whittaker's `M` commutes with conjugation off the negative real axis. -/
theorem whittakerM_conj (κ μ : ℂ) {z : ℂ} (hz : z.arg ≠ π) :
    whittakerM (conj κ) (conj μ) (conj z) = conj (whittakerM κ μ z) := by
  simp [map_ofNat, whittakerM_def, ← regularizedHGFun_map_conj, ← Gamma_conj, ← exp_conj,
    conj_cpow _ _ hz]

/-- Whittaker's `W` commutes with conjugation off the negative real axis. -/
theorem whittakerW_conj (κ μ : ℂ) {z : ℂ} (hz : z.arg ≠ π) :
    whittakerW (conj κ) (conj μ) (conj z) = conj (whittakerW κ μ z) := by
  simp [map_ofNat, whittakerW_def, ← kummerU_conj _ _ hz, ← exp_conj, conj_cpow _ _ hz]

/-- On the logarithmic plane, conjugation of Whittaker's `W` holds on every sheet. -/
theorem whittakerWLog_conj (κ μ w : ℂ) :
    whittakerWLog (conj κ) (conj μ) (conj w) = conj (whittakerWLog κ μ w) := by
  simp [map_ofNat, whittakerWLog_def, ← kummerULog_conj, ← exp_conj]

end Complex
