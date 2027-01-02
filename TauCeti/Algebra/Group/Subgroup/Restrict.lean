/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Restrictions of a homomorphism to subgroups

Let `g : G →* H` be a homomorphism and let `A ≤ G` and `B ≤ H` be subgroups. A homomorphism
`f : A →* B` is the restriction of `g` when `B.subtype.comp f = g.comp A.subtype`. This file
collects consequences of this equation. It also determines when the restriction
`g.subgroupComap B : B.comap g →* B` is surjective.

## Main results

* `Subgroup.le_comap_of_subtype_comp_eq`: if `g` has a restriction `A →* B`, it maps `A` into `B`.
* `Subgroup.comp_eq_comp_of_subtype_comp_eq`: the restrictions of the homomorphisms in a commutative
  square form a commutative square.
* `MonoidHom.subgroupComap_surjective_iff`: `g` restricts to a surjection from the preimage of `B`
  onto `B` exactly when its range contains `B`.
-/

public section

/-- A homomorphism restricts to a surjection from the preimage of a subgroup `B` onto `B` exactly
when its range contains `B`. -/
@[to_additive /-- An additive homomorphism restricts to a surjection from the preimage of an
additive subgroup `B` onto `B` exactly when its range contains `B`. -/]
theorem MonoidHom.subgroupComap_surjective_iff {G H : Type*} [Group G] [Group H] {g : G →* H}
    {B : Subgroup H} : Function.Surjective (g.subgroupComap B) ↔ B ≤ g.range := by
  refine ⟨fun h b hb ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h ⟨b, hb⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · obtain ⟨a, ha⟩ := h b.property
    exact ⟨⟨a, Subgroup.mem_comap.2 (ha ▸ b.property)⟩, Subtype.ext ha⟩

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
  refine MonoidHom.ext fun x ↦ B'.subtype_injective ?_
  calc B'.subtype (v' (f x)) = v (B.subtype (f x)) := DFunLike.congr_fun hv (f x)
    _ = v (g x) := congrArg v (DFunLike.congr_fun hf x)
    _ = g' (u x) := DFunLike.congr_fun h (x : G)
    _ = g' (A'.subtype (u' x)) := congrArg g' (DFunLike.congr_fun hu x).symm
    _ = B'.subtype (f' (u' x)) := (DFunLike.congr_fun hf' (u' x)).symm

end Subgroup
