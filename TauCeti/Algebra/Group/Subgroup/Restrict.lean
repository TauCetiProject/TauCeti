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
* `Subgroup.comp_eq_comp_of_subtype_comp_eq`: the restrictions of the homomorphisms in a commutative
  square form a commutative square.
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] {g : G →* H} {A : Subgroup G} {B : Subgroup H}
  {f : A →* B}

/-- If a homomorphism `A →* B` is the restriction of `g`, then `g` maps `A` into `B`. -/
@[to_additive /-- If a homomorphism `A →+ B` is the restriction of `g`, then `g` maps `A` into
`B`. -/]
theorem le_comap_of_subtype_comp_eq (hf : B.subtype.comp f = g.comp A.subtype) :
    A ≤ B.comap g := by
  simpa only [range_subtype] using MonoidHom.range_le_comap_range_of_comp_eq hf.symm

/-- The restrictions of the four homomorphisms in a commutative square to subgroups form a
commutative square. -/
@[to_additive /-- The restrictions of the four homomorphisms in a commutative square to subgroups
form a commutative square. -/]
theorem comp_eq_comp_of_subtype_comp_eq {G' H' : Type*} [Group G'] [Group H'] {g' : G' →* H'}
    {u : G →* G'} {v : H →* H'} {A' : Subgroup G'} {B' : Subgroup H'} {f' : A' →* B'}
    {u' : A →* A'} {v' : B →* B'} (h : v.comp g = g'.comp u)
    (hf : B.subtype.comp f = g.comp A.subtype) (hf' : B'.subtype.comp f' = g'.comp A'.subtype)
    (hu : A'.subtype.comp u' = u.comp A.subtype) (hv : B'.subtype.comp v' = v.comp B.subtype) :
    v'.comp f = f'.comp u' := by
  rw [← MonoidHom.cancel_left B'.subtype_injective, ← MonoidHom.comp_assoc, hv,
    MonoidHom.comp_assoc, hf, ← MonoidHom.comp_assoc, h, MonoidHom.comp_assoc, ← hu,
    ← MonoidHom.comp_assoc, ← hf', MonoidHom.comp_assoc]

end Subgroup
