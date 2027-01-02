/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Images of subalgebras under a group action

Let a group `G` act on an algebra `A` by algebra automorphisms. This file describes the elements of
the image of a subalgebra of `A` under the action of an element of `G`. An example is the image of a
subalgebra under conjugation by a unit of `A`, where the group is `ConjAct Aˣ`.

Mathlib has the corresponding lemma for subrings, `Subring.mem_pointwise_smul_iff_inv_smul_mem`. Its
action on subalgebras, `Subalgebra.pointwiseMulAction`, is defined for semirings `G` only, so the
image is written here as `S.map (MulSemiringAction.toAlgHom R A g)`.

## Main results

* `Subalgebra.mem_map_toAlgHom_iff`: `x` lies in the image of `S` under `g` exactly when
  `g⁻¹ • x ∈ S`.
-/

public section

namespace Subalgebra

/-- If a group acts on an algebra by automorphisms, then `x` lies in the image of a subalgebra `S`
under the action of `g` exactly when `g⁻¹ • x` lies in `S`. -/
theorem mem_map_toAlgHom_iff {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Group G]
    [MulSemiringAction G A] [SMulCommClass G R A] {g : G} {S : Subalgebra R A} {x : A} :
    x ∈ S.map (MulSemiringAction.toAlgHom R A g) ↔ g⁻¹ • x ∈ S := by
  simp [mem_map, ← eq_inv_smul_iff]

end Subalgebra
