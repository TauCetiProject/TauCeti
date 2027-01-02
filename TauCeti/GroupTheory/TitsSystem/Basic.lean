/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Tits systems

A **Tits system**, or **BN-pair**, in a group `G` consists of two subgroups `B` and `N` and a
set of simple reflections in `W = N / (B ∩ N)`.  The subgroups generate `G`, the intersection
`B ∩ N` is normal in `N`, the simple reflections generate `W` and are involutions, and the
double cosets satisfy the Tits multiplication and nondegeneracy axioms.

## Main definitions

* `TauCeti.TitsSystem`: a Tits system with its simple reflections in the Weyl quotient.
* `TauCeti.TitsSystem.intersection`: the subgroup `B ∩ N`, regarded as a subgroup of `N`.
* `TauCeti.TitsSystem.WeylGroup`: the quotient `N / (B ∩ N)`.
* `TauCeti.TitsSystem.simple`: the simple reflections in the Weyl group.
* `TauCeti.TitsSystem.simple_mul_simple_self`, `TauCeti.TitsSystem.inv_simple` and
  `TauCeti.TitsSystem.simple_ne_one`: the simple reflections are nontrivial involutions.
* `TauCeti.TitsSystem.trivial`: the Tits system with `B = N = G` and no simple reflections, which
  exists in every group.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 29.1--29.2.
* T. A. Springer, *Linear Algebraic Groups*, second edition (1998), Section 8.3.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- A **Tits system** (or **BN-pair**) in `G`.

The field `mul_doubleCoset_subset` is the usual axiom
`B s B w B ⊆ B (s w) B ∪ B w B`.  Its representative is supplied existentially so the
structure records only the representation-independent simple set in `N / (B ∩ N)`. -/
@[ext]
structure TitsSystem (G : Type*) [Group G] where
  /-- The subgroup conventionally denoted `B`. -/
  subgroupB : Subgroup G
  /-- The subgroup conventionally denoted `N`. -/
  subgroupN : Subgroup G
  /-- The subgroups `B` and `N` generate the ambient group. -/
  closure_subgroupB_union_subgroupN :
    Subgroup.closure ((subgroupB : Set G) ∪ subgroupN) = ⊤
  /-- The intersection `B ∩ N`, regarded inside `N`, is normal. -/
  intersection_normal : (subgroupB.subgroupOf subgroupN).Normal
  /-- The simple reflections in the Weyl quotient `N / (B ∩ N)`. -/
  simple : Set (subgroupN ⧸ subgroupB.subgroupOf subgroupN)
  /-- The simple reflections generate the Weyl quotient. -/
  closure_simple :
    let _ := intersection_normal
    Subgroup.closure simple = ⊤
  /-- Every simple reflection has a representative whose square lies in `B ∩ N`. -/
  exists_simpleRep_mul_self_mem
      (s : subgroupN ⧸ subgroupB.subgroupOf subgroupN) (hs : s ∈ simple) :
    ∃ r : subgroupN,
      (QuotientGroup.mk r : subgroupN ⧸ subgroupB.subgroupOf subgroupN) = s ∧
        r * r ∈ subgroupB.subgroupOf subgroupN
  /-- Multiplying a Bruhat cell on the left by a simple cell produces at most the adjacent cell
  and the original cell. -/
  mul_doubleCoset_subset
      (s : subgroupN ⧸ subgroupB.subgroupOf subgroupN) (hs : s ∈ simple) :
    ∃ r : subgroupN,
      (QuotientGroup.mk r : subgroupN ⧸ subgroupB.subgroupOf subgroupN) = s ∧
        ∀ w : subgroupN,
          DoubleCoset.doubleCoset (r : G) subgroupB subgroupB *
              DoubleCoset.doubleCoset (w : G) subgroupB subgroupB ⊆
            DoubleCoset.doubleCoset ((r * w : subgroupN) : G) subgroupB subgroupB ∪
              DoubleCoset.doubleCoset (w : G) subgroupB subgroupB
  /-- No simple reflection conjugates `B` into `B`. -/
  exists_conj_not_mem
      (s : subgroupN ⧸ subgroupB.subgroupOf subgroupN) (hs : s ∈ simple) :
    ∃ r : subgroupN,
      (QuotientGroup.mk r : subgroupN ⧸ subgroupB.subgroupOf subgroupN) = s ∧
        ∃ b : subgroupB, (r : G) * (b : G) * (r : G)⁻¹ ∉ subgroupB

namespace TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- The intersection `B ∩ N`, regarded as a subgroup of `N`. -/
abbrev intersection : Subgroup T.subgroupN :=
  T.subgroupB.subgroupOf T.subgroupN

/-- Membership in the intersection means membership in `B` after forgetting the `N` subtype. -/
theorem mem_intersection (n : T.subgroupN) : n ∈ T.intersection ↔ (n : G) ∈ T.subgroupB :=
  Iff.rfl

instance intersectionNormal : T.intersection.Normal :=
  T.intersection_normal

/-- The Weyl group `W = N / (B ∩ N)` of a Tits system. -/
abbrev WeylGroup :=
  T.subgroupN ⧸ T.intersection

/-- Every simple reflection has square one. -/
@[simp]
theorem simple_mul_simple_self {s : T.WeylGroup} (hs : s ∈ T.simple) : s * s = 1 := by
  obtain ⟨r, rfl, hr⟩ := T.exists_simpleRep_mul_self_mem s hs
  rwa [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]

/-- A simple reflection is its own inverse. -/
@[simp]
theorem inv_simple {s : T.WeylGroup} (hs : s ∈ T.simple) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (T.simple_mul_simple_self hs)

/-- Multiplying twice by a simple reflection on the left is the identity. -/
@[simp]
theorem simple_mul_simple_cancel_left {s : T.WeylGroup} (hs : s ∈ T.simple) (w : T.WeylGroup) :
    s * (s * w) = w := by
  rw [← mul_assoc, T.simple_mul_simple_self hs, one_mul]

/-- Multiplying twice by a simple reflection on the right is the identity. -/
@[simp]
theorem simple_mul_simple_cancel_right (w : T.WeylGroup) {s : T.WeylGroup} (hs : s ∈ T.simple) :
    w * s * s = w := by
  rw [mul_assoc, T.simple_mul_simple_self hs, mul_one]

/-- A simple reflection is not the identity. -/
theorem simple_ne_one {s : T.WeylGroup} (hs : s ∈ T.simple) : s ≠ 1 := by
  rintro rfl
  obtain ⟨r, hr, b, hb⟩ := T.exists_conj_not_mem 1 hs
  have hrB : (r : G) ∈ T.subgroupB :=
    (T.mem_intersection r).mp ((QuotientGroup.eq_one_iff r).mp hr)
  exact hb (mul_mem (mul_mem hrB b.property) (inv_mem hrB))

/-! ### The trivial Tits system -/

section Trivial

variable (G)

/-- The trivial Tits system of a group: `B` and `N` are the whole group, and there are no simple
reflections. -/
protected def trivial : TitsSystem G where
  subgroupB := ⊤
  subgroupN := ⊤
  closure_subgroupB_union_subgroupN := by simp
  intersection_normal := inferInstance
  simple := ∅
  closure_simple := (Subgroup.eq_top_iff' _).2 <| QuotientGroup.mk_surjective.forall.2 fun x ↦
    (QuotientGroup.eq_one_iff x).2 (Subgroup.mem_top _) ▸ one_mem _
  exists_simpleRep_mul_self_mem := fun _ h ↦ h.elim
  mul_doubleCoset_subset := fun _ h ↦ h.elim
  exists_conj_not_mem := fun _ h ↦ h.elim

@[simp]
theorem trivial_subgroupB : (TitsSystem.trivial G).subgroupB = ⊤ :=
  (rfl)

@[simp]
theorem trivial_subgroupN : (TitsSystem.trivial G).subgroupN = ⊤ :=
  (rfl)

@[simp]
theorem trivial_simple : (TitsSystem.trivial G).simple = ∅ :=
  (rfl)

end Trivial

end TitsSystem

end TauCeti
