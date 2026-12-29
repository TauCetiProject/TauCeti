/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs

/-!
# Monotone group actions

Let a group `G` act by monotone maps on a type `α` with a relation `≤`, such as a preorder. Each
element of `G` then acts as an order automorphism of `α`, which gives a homomorphism
`TauCeti.smulOrderIsoHom G α : G →* (α ≃o α)`. If a monoid acts by monotone maps, then so does its
group of units, and the homomorphism is available for groups of units such as `(Module.End K V)ˣ`.

## Main definitions

* `TauCeti.smulOrderIsoHom`: a group acting by monotone maps acts by order automorphisms.
* The instance `TauCeti.covariantClass_units_smul_le`: the units of a monoid acting by monotone maps
  act by monotone maps.
-/

public section

namespace TauCeti

variable {G α : Type*} [Group G] [LE α] [MulAction G α]
  [CovariantClass G α HSMul.hSMul LE.le]

/-- If a monoid acts by monotone maps, then so does its group of units. In particular the units of
`Module.End K V` act by monotone maps on `Submodule K V`; instance search does not find this from
Mathlib's instance for `Submodule`, because it takes the action of the units from that of the
monoid. -/
instance covariantClass_units_smul_le {M β : Type*} [Monoid M] [LE β] [SMul M β]
    [CovariantClass M β HSMul.hSMul LE.le] : CovariantClass Mˣ β HSMul.hSMul LE.le :=
  ⟨fun u _ _ h ↦ by simpa only [Units.smul_def] using CovariantClass.elim (u : M) h⟩

variable (G α) in
/-- A group acting by monotone maps acts by order automorphisms. -/
def smulOrderIsoHom : G →* (α ≃o α) where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' :=
        have mono (g : G) {a b : α} (h : a ≤ b) : g • a ≤ g • b := CovariantClass.elim g h
        ⟨fun h ↦ by simpa using mono g⁻¹ h, mono g⟩ }
  map_one' := RelIso.ext (one_smul G)
  map_mul' g h := RelIso.ext (mul_smul g h)

@[simp]
theorem smulOrderIsoHom_apply (g : G) (a : α) : smulOrderIsoHom G α g a = g • a :=
  (rfl)

end TauCeti
