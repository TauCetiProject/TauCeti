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

The complements of the identity and zero are invariant under the respective automorphism
actions.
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

namespace MulDistribMulAction

variable (M N : Type*) [Group M] [Monoid N] [MulDistribMulAction M N]

/-- The nonidentity elements are invariant under a group acting by monoid automorphisms.

The class `MulDistribMulAction` is Mathlib's carrier of `smul_one` for an action; no weaker class
combines an action of a group with the preservation of `1`. -/
def nonidentity : SubMulAction M N where
  carrier := {n | n ≠ 1}
  smul_mem' g _ hn := fun h ↦ hn ((MulAction.injective g) (h.trans (smul_one g).symm))

variable {M N} in
/-- Membership in the nonidentity subaction is inequality to one. -/
@[simp] theorem mem_nonidentity {n : N} : n ∈ nonidentity M N ↔ n ≠ 1 := Iff.rfl

end MulDistribMulAction

namespace DistribMulAction

variable (M A : Type*) [Group M] [AddMonoid A] [DistribMulAction M A]

/-- The nonzero elements are invariant under a group acting by additive automorphisms.

This is the invariance statement `smul_ne_zero_iff_ne` of Mathlib as a `SubMulAction`. For the
group of units of a monoid it is Mathlib's `Units.nonZeroSubMul`; see `nonzero_units`. -/
def nonzero : SubMulAction M A where
  carrier := {a | a ≠ 0}
  smul_mem' g _ ha := (smul_ne_zero_iff_ne g).2 ha

variable {M A} in
/-- Membership in the nonzero subaction is inequality to zero. -/
@[simp] theorem mem_nonzero {a : A} : a ∈ nonzero M A ↔ a ≠ 0 := Iff.rfl

/-- For the units of a monoid acting distributively, the nonzero subaction is Mathlib's
`Units.nonZeroSubMul`. -/
theorem nonzero_units (R B : Type*) [Monoid R] [AddCommMonoid B] [DistribMulAction R B] :
    nonzero Rˣ B = Units.nonZeroSubMul R B :=
  SubMulAction.ext fun _ ↦ Iff.rfl

end DistribMulAction
