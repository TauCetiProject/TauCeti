/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic

/-!
# Regular elements under semiring actions

The action of a group on a semiring transports right-regular elements to right-regular
elements. We record the resulting nonvanishing of a product with a nonzero left factor.
-/

/-- A translate of a right-regular element cannot annihilate a nonzero left factor. -/
public theorem mul_smul_ne_zero_of_isRightRegular {G S : Type*} [Group G] [Semiring S]
    [MulSemiringAction G S] (g : G) {c x : S} (hc : IsRightRegular c) (hx : x ≠ 0) :
    x * g • c ≠ 0 := by
  intro h
  have heq : (g⁻¹ • x) * c = 0 * c := by
    simpa [smul_mul', smul_smul] using congrArg (g⁻¹ • ·) h
  exact hx ((smul_eq_zero_iff_eq _).mp (hc heq))
