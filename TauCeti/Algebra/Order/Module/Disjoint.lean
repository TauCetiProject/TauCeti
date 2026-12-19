/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Disjoint positive parts in ordered modules -/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module 𝕜 E] [PosSMulMono 𝕜 E]

/-- Two positive parts are disjoint when each subtracts a multiple of the other base
point and the product of those multiples is at least one. -/
theorem posPart_sub_smul_inf_posPart_sub_smul_eq_zero {a b : E} (hb : 0 ≤ b) {c d : 𝕜} (hc : 0 ≤ c)
    (hcd : 1 ≤ c * d) : (b - c • a)⁺ ⊓ (a - d • b)⁺ = 0 := by
  set r := (b - c • a) ⊓ (a - d • b)
  have hpq : r ≤ 0 := by
    have h1 : r + c • r ≤ (b - c • a) + c • (a - d • b) :=
      add_le_add inf_le_left (smul_le_smul_of_nonneg_left inf_le_right hc)
    have h2 : (b - c • a) + c • (a - d • b) = (1 - c * d) • b := by
      module
    have h3 : (1 - c * d) • b ≤ 0 := smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcd) hb
    have h4 : (1 + c) • r ≤ 0 := by rw [add_smul, one_smul]; exact h1.trans (h2 ▸ h3)
    exact le_of_smul_le_smul_left (by rwa [smul_zero]) (by positivity : 0 < 1 + c)
  -- A lattice-ordered additive group extends its existing lattice to a distributive lattice.
  let : DistribLattice E := AddCommGroup.toDistribLattice E
  rw [posPart_def, posPart_def, ← sup_inf_right]
  exact sup_eq_right.2 hpq

end TauCeti
