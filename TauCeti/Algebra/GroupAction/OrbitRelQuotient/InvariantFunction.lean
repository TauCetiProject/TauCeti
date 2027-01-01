/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Invariant functions at the chosen representatives of orbits

Let a group `G` act on `X`. A `G`-invariant function `F` on `X` gives the function `q ↦ F q.out` on
the orbit space, where `q.out` is the chosen representative of the orbit `q`. This file shows that
its value at the orbit of `x` is `F x`, and that it is compatible with every action on `X` that
commutes with that of `G`.

## Main results

* `TauCeti.MulAction.apply_out_mk_of_smul_invariant`: an invariant function takes the same value at
  a point and at the chosen representative of its orbit.
* `TauCeti.MulAction.apply_smul_out_of_smul_invariant`: the function on the orbit space attached to
  a translate of `F` by a commuting action is the translate of the function attached to `F`.
-/

public section

namespace TauCeti

variable {G X β : Type*} [Group G] [MulAction G X] {F : X → β}

/-- An invariant function takes the same value at `x` and at the chosen representative of the orbit
of `x`. -/
@[to_additive AddAction.apply_out_mk_of_vadd_invariant /-- An invariant function takes the same
value at `x` and at the chosen representative of the orbit of `x`. -/]
theorem MulAction.apply_out_mk_of_smul_invariant (hF : ∀ (g : G) (x : X), F (g • x) = F x) (x : X) :
    F (Quotient.mk (MulAction.orbitRel G X) x).out = F x := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_out_eq (G := G) (y := x) rfl
  rw [← hF g, hg]

/-- If an action of `L` commutes with that of `G`, then the function on the orbit space attached to
the translate of a `G`-invariant function by `l` is the translate by `l` of the function attached to
it. -/
@[to_additive AddAction.apply_vadd_out_of_vadd_invariant /-- If an additive action of `L` commutes
with that of `G`, then the function on the orbit space attached to the translate of a `G`-invariant
function by `l` is the translate by `l` of the function attached to it. -/]
theorem MulAction.apply_smul_out_of_smul_invariant {L : Type*} [SMul L X] [SMulCommClass L G X]
    (hF : ∀ (g : G) (x : X), F (g • x) = F x) (l : L) (q : MulAction.orbitRel.Quotient G X) :
    F (l • q.out) = F (l • q).out := by
  rw [← MulAction.apply_out_mk_of_smul_invariant hF, ← MulAction.orbitRel.Quotient.smul_mk,
    Quotient.out_eq]

end TauCeti
