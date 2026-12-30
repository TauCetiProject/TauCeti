/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Restrictions of a homomorphism to subgroups

Let `g : G →* H` be a homomorphism and let `A ≤ G` and `B ≤ H` be subgroups. A homomorphism
`f : A →* B` is the restriction of `g` when `B.subtype.comp f = g.comp A.subtype`. This file
collects consequences of this equation.

## Main results

* `Subgroup.le_comap_of_subtype_comp_eq`: if `g` has a restriction `A →* B`, it maps `A` into `B`.
* `Subgroup.inclusion_comp_eq_comp_inclusion`: the restrictions of `g` to smaller and to larger
  subgroups are compatible with the inclusions.
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] {g : G →* H} {A A' : Subgroup G} {B B' : Subgroup H}
  {f : A →* B} {f' : A' →* B'}

/-- If a homomorphism `A →* B` is the restriction of `g`, then `g` maps `A` into `B`. -/
@[to_additive /-- If a homomorphism `A →+ B` is the restriction of `g`, then `g` maps `A` into
`B`. -/]
theorem le_comap_of_subtype_comp_eq (hf : B.subtype.comp f = g.comp A.subtype) :
    A ≤ B.comap g := by
  simpa only [range_subtype] using MonoidHom.range_le_comap_range_of_comp_eq hf.symm

/-- For `A ≤ A'` and `B ≤ B'`, the restrictions `A →* B` and `A' →* B'` of one homomorphism commute
with the inclusions. -/
@[to_additive /-- For `A ≤ A'` and `B ≤ B'`, the restrictions `A →+ B` and `A' →+ B'` of one
homomorphism commute with the inclusions. -/]
theorem inclusion_comp_eq_comp_inclusion (hf : B.subtype.comp f = g.comp A.subtype)
    (hf' : B'.subtype.comp f' = g.comp A'.subtype) (hA : A ≤ A') (hB : B ≤ B') :
    (inclusion hB).comp f = f'.comp (inclusion hA) := by
  rw [← MonoidHom.cancel_left B'.subtype_injective, ← MonoidHom.comp_assoc,
    ← MonoidHom.comp_assoc, subtype_comp_inclusion, hf', hf, MonoidHom.comp_assoc,
    subtype_comp_inclusion]

end Subgroup
