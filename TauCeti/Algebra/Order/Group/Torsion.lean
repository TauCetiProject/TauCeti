/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.GroupTheory.Torsion
import TauCeti.GroupTheory.QuotientGroup.Torsion

/-!
# Torsion quotients of linearly ordered groups

If `H` is a subgroup of a linearly ordered commutative group `G` and `G ⧸ H` is torsion, then
every class of `G ⧸ H` contains an element `≤ 1` (`Subgroup.exists_le_one_mk_eq_of_isMulTorsion`).
-/

public section

namespace Subgroup

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] {H : Subgroup G}

/-- **Every class of a torsion quotient contains an element `≤ 1`.** If `G ⧸ H` is torsion, then
every class of `G ⧸ H` has a representative `δ ≤ 1`. -/
theorem exists_le_one_mk_eq_of_isMulTorsion (ht : IsMulTorsion (G ⧸ H)) (g : G) :
    ∃ δ : G, δ ≤ 1 ∧ (δ : G ⧸ H) = g := by
  rcases le_total g 1 with hg | hg
  · exact ⟨g, hg, rfl⟩
  -- Otherwise `g ^ n` lies in `H` for some `n ≥ 1`, and `g / g ^ n ≤ 1`.
  obtain ⟨n, hn, hgn⟩ := QuotientGroup.isMulTorsion_iff_exists_pow_mem.1 ht g
  refine ⟨g * (g ^ n)⁻¹, ?_, QuotientGroup.mk_mul_of_mem g (inv_mem hgn)⟩
  simpa using le_self_pow hg hn.ne'

end Subgroup
