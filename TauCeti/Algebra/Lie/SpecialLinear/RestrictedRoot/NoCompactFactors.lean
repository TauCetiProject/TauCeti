/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.Killing.CompactIdeal.NoCompactFactors
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.NoCompactFactors
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing
import TauCeti.Algebra.Lie.SpecialLinear.Reindex
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic

/-!
# `𝔰𝔩_n(ℝ)` has no compact factors

For the Cartan involution `θ X = -Xᵀ` of `𝔰𝔩_{r+1}(ℝ)` and the trace-zero diagonal matrices `𝔞`, no
nonzero skew-symmetric matrix commutes with `𝔞`, so `𝔰𝔩_{r+1}(ℝ)` has no compact factors
(`LieEquiv.IsCartanInvolution.hasNoCompactFactors`). Reindexing
(`LieAlgebra.SpecialLinear.map_reindexLieEquiv_sl`) gives the same for `𝔰𝔩(n, ℝ)` with any finite
index type `n`.

## Main results

* `TauCeti.hasNoCompactFactors_sl`: `𝔰𝔩(n, ℝ)` has no compact factors.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- `𝔰𝔩(n, ℝ)` has no compact factors. For `n` with at most one element it is the zero Lie algebra,
which has no simple ideals. -/
@[simp]
theorem hasNoCompactFactors_sl (n : Type*) [Fintype n] [DecidableEq n] :
    HasNoCompactFactors ℝ (sl n ℝ) := by
  cases isEmpty_or_nonempty n
  · exact hasNoCompactFactors_of_subsingleton
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := n))
  let e : n ≃ Fin (r + 1) := (Fintype.equivFin n).trans (finCongr hr)
  refine (((sl n ℝ).equivMapOfInjective _ (reindexLieEquiv e).injective).trans
    (LieEquiv.ofEq _ _ (by rw [map_reindexLieEquiv_sl]))).hasNoCompactFactors_iff.mpr ?_
  exact isCartanInvolution_cartanInvolution.hasNoCompactFactors specialLinearDiagonal_le_cartanP
    restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal

end TauCeti
