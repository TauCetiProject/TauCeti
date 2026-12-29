/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Homomorphisms that are trivial on the kernel of a split surjection

Let `f : G → H` be a homomorphism of groups with a section `s`. A homomorphism `g` out of `G` that
is trivial on the kernel of `f` is determined by its values on the section: `g x = g (s (f x))`.

## Main results

* `MonoidHom.apply_eq_apply_section_of_ker_le`: the formula. There is an additive version.
-/

public section

namespace MonoidHom

/-- If `f : G → H` has a section `s` and `g` is trivial on the kernel of `f`, then
`g x = g (s (f x))`. The section is not assumed to be a homomorphism. -/
@[to_additive /-- If `f : G → H` has a section `s` and `g` is trivial on the kernel of `f`, then
`g x = g (s (f x))`. The section is not assumed to be a homomorphism. -/]
theorem apply_eq_apply_section_of_ker_le {G H B : Type*} [Group G] [MulOneClass H] [MulOneClass B]
    {f : G →* H} {s : H → G} (hs : Function.RightInverse s f) {g : G →* B} (h : f.ker ≤ g.ker)
    (x : G) : g x = g (s (f x)) := by
  have hx : x / s (f x) ∈ f.ker := f.div_mem_ker_iff.2 (hs (f x)).symm
  conv_lhs => rw [← div_mul_cancel x (s (f x)), map_mul, mem_ker.1 (h hx), one_mul]

end MonoidHom
