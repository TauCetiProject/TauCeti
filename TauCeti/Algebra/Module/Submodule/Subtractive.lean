/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Subtractive submodules

A submodule of a semimodule is `Submodule.IsSubtractive` if `a + b ∈ I` and `b ∈ I`
force `a ∈ I`. Using the semiring submodule API, `Submodule.subtractiveClosure` constructs
the least subtractive submodule containing `I`, as characterized by
`Submodule.subtractiveClosure_le_iff`. Over a ring every submodule is subtractive
(`Submodule.isSubtractive_of_ring`), so the notion only matters over semirings. For left
ideals of semirings, subtractive ideals are also called `k`-ideals, and their subtractive
closure is called the `k`-closure.

## References

* J. S. Golan, *Semirings and their Applications*, Kluwer, 1999, chapter 6,
  *Ideals in Semirings*, pp. 65–83 (subtractive ideals and their closure).
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `I` is subtractive if `a + b ∈ I` and `b ∈ I` imply `a ∈ I`. -/
def IsSubtractive (I : Submodule R M) : Prop :=
  ∀ ⦃a b : M⦄, b ∈ I → a + b ∈ I → a ∈ I

/-- A submodule is subtractive exactly when membership is closed under cancellation of a summand
that already belongs to the submodule. -/
-- Not `@[simp]`: keep `IsSubtractive` folded rather than expanding it into a universal predicate.
theorem isSubtractive_iff (I : Submodule R M) :
    I.IsSubtractive ↔ ∀ ⦃a b : M⦄, b ∈ I → a + b ∈ I → a ∈ I := Iff.rfl

/-- The subtractive closure of `I` consists of the elements `a` such that `a + b ∈ I`
for some `b ∈ I`. -/
def subtractiveClosure (I : Submodule R M) : Submodule R M where
  carrier := {a | ∃ b ∈ I, a + b ∈ I}
  zero_mem' := ⟨0, I.zero_mem, by simpa only [zero_add] using I.zero_mem⟩
  add_mem' := fun {a c} ⟨b, hb, hab⟩ ⟨d, hd, hcd⟩ ↦
    have hsum : (a + b) + (c + d) ∈ I := I.add_mem hab hcd
    ⟨b + d, I.add_mem hb hd, by
      simpa only [add_assoc, add_left_comm, add_comm] using hsum⟩
  smul_mem' := fun r a ⟨b, hb, hab⟩ ↦
    have hsmul : r • (a + b) ∈ I := I.smul_mem r hab
    ⟨r • b, I.smul_mem r hb, by simpa only [smul_add] using hsmul⟩

/-- Membership in the subtractive closure of `I` is witnessed by an element `b ∈ I`
whose sum with the given element belongs to `I`. -/
@[simp] theorem mem_subtractiveClosure_iff {I : Submodule R M} {a : M} :
    a ∈ I.subtractiveClosure ↔ ∃ b ∈ I, a + b ∈ I := Iff.rfl

/-- A submodule is contained in its subtractive closure. -/
theorem le_subtractiveClosure (I : Submodule R M) : I ≤ I.subtractiveClosure := by
  intro a ha
  exact mem_subtractiveClosure_iff.mpr ⟨0, I.zero_mem, by simpa only [add_zero] using ha⟩

/-- The subtractive closure of a submodule is subtractive. -/
@[simp]
theorem isSubtractive_subtractiveClosure (I : Submodule R M) :
    I.subtractiveClosure.IsSubtractive := by
  refine (isSubtractive_iff _).mpr ?_
  intro a b hb hab
  obtain ⟨c, hc, hbc⟩ := mem_subtractiveClosure_iff.mp hb
  obtain ⟨d, hd, habd⟩ := mem_subtractiveClosure_iff.mp hab
  have hw : b + c + d ∈ I := I.add_mem hbc hd
  have haw : (a + b + d) + c ∈ I := I.add_mem habd hc
  exact mem_subtractiveClosure_iff.mpr ⟨b + c + d, hw, by
    simpa only [add_assoc, add_left_comm, add_comm] using haw⟩

/-- The subtractive closure of `I` is contained in a subtractive submodule `J`
if and only if `I` is contained in `J`. -/
@[simp] theorem subtractiveClosure_le_iff (I : Submodule R M) {J : Submodule R M}
    (hJ : J.IsSubtractive) : I.subtractiveClosure ≤ J ↔ I ≤ J := by
  refine ⟨fun h ↦ le_trans I.le_subtractiveClosure h, fun h a ha ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := mem_subtractiveClosure_iff.mp ha
  exact (isSubtractive_iff J).mp hJ (h hb) (h hab)

/-- The subtractive closure preserves inclusions of submodules. -/
theorem subtractiveClosure_mono ⦃I J : Submodule R M⦄ (h : I ≤ J) :
    I.subtractiveClosure ≤ J.subtractiveClosure :=
  (subtractiveClosure_le_iff I J.isSubtractive_subtractiveClosure).mpr
    (h.trans J.le_subtractiveClosure)

/-- A subtractive submodule is equal to its subtractive closure. -/
@[simp] theorem IsSubtractive.subtractiveClosure_eq {I : Submodule R M}
    (hI : I.IsSubtractive) : I.subtractiveClosure = I :=
  le_antisymm ((subtractiveClosure_le_iff I hI).mpr le_rfl) I.le_subtractiveClosure

/-- A submodule is fixed by subtractive closure exactly when it is subtractive. -/
@[simp] theorem subtractiveClosure_eq_self_iff (I : Submodule R M) :
    I.subtractiveClosure = I ↔ I.IsSubtractive :=
  ⟨fun h ↦ h ▸ I.isSubtractive_subtractiveClosure, IsSubtractive.subtractiveClosure_eq⟩

/-- Taking the subtractive closure twice gives the same submodule as taking it once. -/
theorem subtractiveClosure_subtractiveClosure (I : Submodule R M) :
    I.subtractiveClosure.subtractiveClosure = I.subtractiveClosure :=
  I.isSubtractive_subtractiveClosure.subtractiveClosure_eq

end Submodule

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every submodule of a module over a ring is subtractive, since `a = (a + b) - b`. In particular
every ideal of a ring is subtractive. Over a semiring this fails even for an additive group `M`:
`ℕ` is an `ℕ`-submodule of `ℤ` containing `1` and `-1 + 1` but not `-1`. -/
@[simp]
theorem isSubtractive_of_ring (I : Submodule R M) : I.IsSubtractive :=
  fun _ _ hb hab ↦ (I.add_mem_iff_left hb).mp hab

end Submodule
