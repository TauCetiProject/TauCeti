/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.Killing.CompactIdeal.NoCompactFactors
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.NoCompactFactors
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic

/-!
# `𝔰𝔩_n(ℝ)` has no compact factors

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔩_{r+1}(ℝ)` and the trace-zero diagonal matrices `𝔞`, no
nonzero skew-symmetric matrix commutes with `𝔞`, so `𝔰𝔩_{r+1}(ℝ)` has no compact factors
(`LieEquiv.IsCartanInvolution.hasNoCompactFactors`).

## Main results

* `TauCeti.hasNoCompactFactors_sl`: `𝔰𝔩_{r+1}(ℝ)` has no compact factors.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear

namespace TauCeti

/-- `𝔰𝔩_{r+1}(ℝ)` has no compact factors. For `r = 0` it is the zero Lie algebra, which has no
simple ideals. -/
theorem hasNoCompactFactors_sl (r : ℕ) : HasNoCompactFactors ℝ (sl (Fin (r + 1)) ℝ) :=
  isCartanInvolution_cartanInvolution.hasNoCompactFactors specialLinearDiagonal_le_cartanP
    restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal

end TauCeti
