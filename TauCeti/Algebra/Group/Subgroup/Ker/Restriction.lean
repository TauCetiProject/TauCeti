/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Ambient kernels of homomorphisms on subgroups

Restricting the domain to a smaller subgroup intersects the ambient kernel with that subgroup.
For the trivial homomorphism, the ambient kernel is the whole domain subgroup.
-/

public section

variable {G : Type*} [Group G]

/-- The ambient kernel of a homomorphism restricted to a smaller subgroup is the intersection of
its original ambient kernel with the smaller subgroup. -/
theorem MonoidHom.map_ker_comp_inclusion {A : Type*} [MulOneClass A] {J K : Subgroup G}
    (f : K →* A) (hle : J ≤ K) :
    (f.comp (Subgroup.inclusion hle)).ker.map J.subtype = f.ker.map K.subtype ⊓ J := by
  have hker : (f.comp (Subgroup.inclusion hle)).ker = (f.ker.map K.subtype).subgroupOf J := by
    ext j
    simpa only [mem_ker, comp_apply, Subgroup.mem_subgroupOf, Subgroup.subtype_apply,
      Subgroup.coe_inclusion] using
      (Subgroup.mem_map_iff_mem K.subtype_injective (K := f.ker)
        (x := Subgroup.inclusion hle j)).symm
  rw [hker, Subgroup.subgroupOf_map_subtype]

/-- The kernel of the trivial homomorphism on a subgroup, viewed in the ambient group, is the
subgroup itself. -/
theorem Subgroup.map_ker_one_subtype {A : Type*} [MulOneClass A] (K : Subgroup G) :
    (1 : K →* A).ker.map K.subtype = K := by
  rw [MonoidHom.ker_one, Subgroup.map_top, Subgroup.range_subtype]
