/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# `p`-th power classes of units of `ZMod p`

For a prime `p` every element `c` of `𝔽_p` satisfies `c ^ p = c`, so every unit of `𝔽_p` is a
`p`-th power and the power-class group `𝔽_pˣ ⧸ (𝔽_pˣ)ᵖ` is trivial
(`TauCeti.subsingleton_powerClassQuotient_units_zmod`).
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- Every unit of `𝔽_p` is a `p`-th power, as `c ^ p = c`. -/
instance subsingleton_powerClassQuotient_units_zmod :
    Subsingleton (powerClassQuotient (ZMod p)ˣ p) := by
  refine subsingleton_of_forall_eq 1 fun a ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff x).2
    ((mem_powerSubgroup_iff p).2 ⟨x, Units.ext (by simp [ZMod.pow_card])⟩)

end TauCeti
