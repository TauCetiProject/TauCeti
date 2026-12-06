/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Invariant subsets: intersections, complements and faithful actions

Mathlib equips `SubMulAction R M` with a complete lattice structure and, for a group action, with
complements. This file records that the intersection and complement are computed on the
underlying sets (`SubMulAction.coe_inf`, `SubMulAction.coe_compl`), so that `p ⊓ qᶜ` is the set
difference `p \ q` (`SubMulAction.coe_inf_compl`).

Restricting a faithful action to an invariant subset need not stay faithful. This file records
two cases in which it does.

The stabilizer of a point `a` in a faithful group action acts faithfully on the complement of
`a`, Mathlib's `SubMulAction.ofStabilizer`: its elements are determined by their values away from
`a`, since they all fix `a`.

An additive action commuting with scalar multiplication is determined on the span of an
invariant subset. Consequently, restricting a faithful action to a spanning invariant subset
remains faithful. The acting type needs no monoid structure.

The units of a ring without zero divisors act freely on the nonzero vectors of a torsion-free
module, Mathlib's `Units.nonZeroSubMul`: `a • v = b • v` with `v ≠ 0` forces `a = b`. This covers
the units of a division ring acting on the nonzero vectors of any module.

The complement of a point fixed by a group action is invariant:
`SubMulAction.complFixedPoint`. Examples are the nonidentity elements of a monoid on which a
group acts by automorphisms, and the nonzero elements of an additive monoid on which a group
acts by additive automorphisms; for the units of a monoid the latter is `Units.nonZeroSubMul`
(`SubMulAction.complFixedPoint_units_zero`).

An action on an invariant subset is pretransitive exactly when any element of the subset is
carried to any other (`SubMulAction.isPretransitive_iff`).

For a subgroup `H` of `G` and an `H`-invariant subset `S` of `X`, the stabilizer in `H` of a point
of `S` is the pullback of its stabilizer in `G` (`SubMulAction.stabilizer_eq_subgroupOf`). When
the stabilizer in `G` lies in `H`, it is trivial in `H` exactly when it is trivial in `G`
(`SubMulAction.stabilizer_eq_bot_iff`).
-/

public section

namespace SubMulAction

section Lattice

variable {R M : Type*}

@[to_additive (attr := simp, norm_cast)]
theorem coe_inf [SMul R M] (p q : SubMulAction R M) :
    ((p ⊓ q : SubMulAction R M) : Set M) = (p : Set M) ∩ q :=
  rfl

@[to_additive (attr := simp)]
theorem mem_inf [SMul R M] {p q : SubMulAction R M} {x : M} : x ∈ p ⊓ q ↔ x ∈ p ∧ x ∈ q :=
  Iff.rfl

@[to_additive (attr := simp, norm_cast)]
theorem coe_compl [Group R] [MulAction R M] (p : SubMulAction R M) :
    ((pᶜ : SubMulAction R M) : Set M) = (p : Set M)ᶜ :=
  rfl

@[to_additive (attr := simp)]
theorem mem_compl [Group R] [MulAction R M] {p : SubMulAction R M} {x : M} : x ∈ pᶜ ↔ x ∉ p :=
  Iff.rfl

/-- The invariant subset `p ⊓ qᶜ` is the set difference `p \ q`. -/
@[to_additive /-- The invariant subset `p ⊓ qᶜ` is the set difference `p \ q`. -/]
theorem coe_inf_compl [Group R] [MulAction R M] (p q : SubMulAction R M) :
    ((p ⊓ qᶜ : SubMulAction R M) : Set M) = (p : Set M) \ q :=
  rfl

end Lattice

/-- A scalar action on an invariant subset `p` is pretransitive if and only if any element of `p`
is carried to any other by some scalar. -/
@[to_additive /-- An additive action on an invariant subset `p` is pretransitive if and only if
any element of `p` is carried to any other by some scalar. -/]
theorem isPretransitive_iff {R M : Type*} [SMul R M] {p : SubMulAction R M} :
    MulAction.IsPretransitive R p ↔ ∀ x y : M, x ∈ p → y ∈ p → ∃ r : R, r • x = y :=
  ⟨fun h x y hx hy ↦ (h.exists_smul_eq ⟨x, hx⟩ ⟨y, hy⟩).imp fun _ hr ↦ congrArg Subtype.val hr,
    fun h ↦ ⟨fun x y ↦ (h x y x.property y.property).imp fun _ hr ↦ Subtype.ext hr⟩⟩

/-- The stabilizer of a point in a faithful group action acts faithfully on the complement of
that point. -/
instance ofStabilizer.faithfulSMul {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α]
    (a : α) : FaithfulSMul (MulAction.stabilizer G a) (ofStabilizer G a) where
  eq_of_smul_eq_smul {g h} hgh := by
    refine Subtype.ext (eq_of_smul_eq_smul (α := α) fun x ↦ ?_)
    by_cases hx : x = a
    · rw [hx, MulAction.mem_stabilizer_iff.mp g.property, MulAction.mem_stabilizer_iff.mp
        h.property]
    · simpa only [val_smul, MulAction.subgroup_smul_def] using
        congrArg Subtype.val (hgh ⟨x, (mem_ofStabilizer_iff G a).mpr hx⟩)

variable {G R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DistribSMul G M] [SMulCommClass G R M] [FaithfulSMul G M]

/-- A faithful linear action remains faithful on any invariant subset spanning the module. -/
theorem faithfulSMul_of_span_eq_top (p : SubMulAction G M)
    (hp : Submodule.span R (p : Set M) = ⊤) : FaithfulSMul G p where
  eq_of_smul_eq_smul {g h} hgh := by
    apply eq_of_smul_eq_smul (α := M)
    intro x
    have heq : DistribSMul.toLinearMap R M g = DistribSMul.toLinearMap R M h :=
      LinearMap.ext_on hp fun y hy ↦ congrArg Subtype.val (hgh ⟨y, hy⟩)
    exact LinearMap.congr_fun heq x

end SubMulAction

namespace Units

variable {R V : Type*} [Ring R] [IsCancelMulZero R] [AddCommGroup V] [Module R V]
  [Module.IsTorsionFree R V]

/-- The units of a ring without zero divisors act freely on the nonzero vectors of a torsion-free
module, for instance the units of a division ring on the nonzero vectors of any module. -/
instance isCancelSMul_nonZero : IsCancelSMul Rˣ {v : V // v ≠ 0} where
  left_cancel' a v w h := by simpa using h
  right_cancel' a b v h := Units.ext <| smul_left_injective R v.property <| by
    simpa [Units.smul_def] using congrArg Subtype.val h

end Units

namespace SubMulAction

variable (M : Type*) {α : Type*} [Group M] [MulAction M α]

/-- The complement of a fixed point of a group action, as an invariant subset.

Mathlib's `SubMulAction.ofStabilizer` is the complement of an arbitrary point, on which only the
stabilizer of that point acts. Here the point is fixed by the whole group, which therefore acts
on the complement. The hypothesis says that `a ∈ MulAction.fixedPoints M α`. -/
@[to_additive /-- The complement of a fixed point of an additive group action, as an invariant
subset. -/]
def complFixedPoint (a : α) (ha : ∀ g : M, g • a = a) : SubMulAction M α where
  carrier := {a}ᶜ
  smul_mem' g _ hb := fun h ↦ hb (MulAction.injective g (h.trans (ha g).symm))

variable {M} in
@[to_additive (attr := simp)]
theorem mem_complFixedPoint {a : α} {ha : ∀ g : M, g • a = a} {b : α} :
    b ∈ complFixedPoint M a ha ↔ b ≠ a :=
  Iff.rfl

/-- For the units of a monoid acting distributively, the complement of zero is Mathlib's
`Units.nonZeroSubMul`. -/
@[simp]
theorem complFixedPoint_units_zero (R B : Type*) [Monoid R] [AddCommMonoid B]
    [DistribMulAction R B] :
    complFixedPoint Rˣ (0 : B) smul_zero = Units.nonZeroSubMul R B :=
  SubMulAction.ext fun _ ↦ Iff.rfl

section Stabilizer

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} (S : SubMulAction H X)

/-- The stabilizer in `H` of a point `s` of `S` is its stabilizer in `G`, viewed as a subgroup of
`H`. -/
theorem stabilizer_eq_subgroupOf (s : S) :
    stabilizer H s = (stabilizer G (s : X)).subgroupOf H := by
  rw [stabilizer_of_subMul, stabilizer_subgroupOf]

/-- **Freeness on an invariant subset.** If the stabilizer in `G` of a point `s` of `S` lies in
`H`, then `s` has trivial stabilizer in `H` exactly when it has trivial stabilizer in `G`. -/
theorem stabilizer_eq_bot_iff {s : S} (hle : stabilizer G (s : X) ≤ H) :
    stabilizer H s = ⊥ ↔ stabilizer G (s : X) = ⊥ := by
  rw [stabilizer_eq_subgroupOf, Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hle]

end Stabilizer

end SubMulAction
