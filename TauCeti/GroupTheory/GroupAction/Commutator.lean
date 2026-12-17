/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commutator

/-!
# Commutators acting on a map by scalars

Let a group `G` act on a type `X`, and let `K` act on a type `Y` by commuting scalar actions,
`a • b • y = b • a • y`. If `g` and `h` transform a map `L : X → Y` by scalars,
`L (g • x) = z_g • L x` and `L (h • x) = z_h • L x`, then their commutator fixes it:
`L (⁅g, h⁆ • x) = L x`. Applying the two laws to `g h g⁻¹ h⁻¹ • x` gives
`z_g • z_h • L (g⁻¹ • h⁻¹ • x)`; swapping the two scalars and applying the laws backwards to
`g • g⁻¹` and `h • h⁻¹` returns `L x`. No inverse scalars are needed.

## Main results

* `TauCeti.apply_commutatorElement_smul_of_eq_smul`: a commutator of elements transforming a map by
  scalars fixes it.

## References

Extracted from the proof of `New.Space.Splitting.zeroTerm_omega` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open scoped commutatorElement

namespace TauCeti

variable {G X Y K : Type*} [Group G] [MulAction G X] [SMul K Y] [SMulCommClass K K Y]

/-- Let `K` act on `Y` by commuting scalar actions. If `g` and `h` transform a map `L : X → Y` by
scalars, `L (g • x) = z_g • L x` and `L (h • x) = z_h • L x`, then the commutator `⁅g, h⁆` fixes
it: `L (⁅g, h⁆ • x) = L x`. -/
theorem apply_commutatorElement_smul_of_eq_smul {L : X → Y} {g h : G} {zg zh : K}
    (hg : ∀ x, L (g • x) = zg • L x) (hh : ∀ x, L (h • x) = zh • L x) (x : X) :
    L (⁅g, h⁆ • x) = L x := by
  simp only [commutatorElement_def, mul_smul, hg, hh]
  -- `z_g • z_h • L (g⁻¹ • h⁻¹ • x)`: swap the scalars and undo `g` and `h`
  rw [smul_comm, ← hg, smul_inv_smul, ← hh, smul_inv_smul]

end TauCeti
