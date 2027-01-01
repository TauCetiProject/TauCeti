/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass

/-!
# Trivial pure mapping class groups in genus zero

The sphere group `S⁺(0, 0)` and the disc group `S⁺(0, 1)` are trivial
(`LowGenus.instSubsingletonOrientableZeroZero`, `LowGenus.instSubsingletonOrientableZeroOne`).
Hence their automorphism groups, and a fortiori their algebraic pure mapping class groups, are
trivial. Main already has `pureMappingClassAut_zero 0 : pureMappingClassAut 0 0 = ⊤` (every
automorphism is pure in the absence of peripheral elements); this file records the complementary
triviality statements `= ⊥`, `Subsingleton`, and the cardinality `Nat.card = 1` for both
`(g, n) = (0, 0)` and `(0, 1)`, completing the trivial low-genus Dehn–Nielsen–Baer base cases.

The pair-of-pants case `(0, 3)` is not trivial: `pureMappingClassAut` always contains all inner
automorphisms (`range_conj_le_pureMappingClassAut`), and `S⁺(0, 3) ≅ F₂` is nonabelian, so its
inner automorphisms are nontrivial. This file therefore does not assert triviality for `(0, 3)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.subsingleton_mulAut_zero_zero`,
  `subsingleton_mulAut_zero_one`: the automorphism groups of `S⁺(0, 0)` and `S⁺(0, 1)` are
  subsingletons.
* `TauCeti.SurfaceGroup.Orientable.pureMappingClassAut_zero_zero_eq_bot`,
  `pureMappingClassAut_zero_one`: the pure mapping class groups are trivial (`⊥`).
* `TauCeti.SurfaceGroup.Orientable.subsingleton_pureMappingClassAut_zero_zero`,
  `subsingleton_pureMappingClassAut_zero_one`.
* `TauCeti.SurfaceGroup.Orientable.natCard_mulAut_zero_zero`,
  `natCard_mulAut_zero_one`: the automorphism groups have cardinality one.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The automorphism group of the sphere group `S⁺(0, 0)` is a subsingleton. -/
theorem subsingleton_mulAut_zero_zero : Subsingleton (MulAut (Orientable 0 0)) := by
  constructor
  intro f g
  apply MulEquiv.ext
  intro x
  exact Subsingleton.elim _ _

/-- The automorphism group of the disc group `S⁺(0, 1)` is a subsingleton. -/
theorem subsingleton_mulAut_zero_one : Subsingleton (MulAut (Orientable 0 1)) := by
  constructor
  intro f g
  apply MulEquiv.ext
  intro x
  exact Subsingleton.elim _ _

/-- The algebraic pure mapping class group of the sphere group is trivial. -/
theorem pureMappingClassAut_zero_zero_eq_bot : pureMappingClassAut 0 0 = ⊥ := by
  apply le_antisymm
  · intro x _
    refine Subgroup.mem_bot.mpr ?_
    apply MulEquiv.ext
    intro z
    exact Subsingleton.elim _ _
  · exact bot_le

/-- The algebraic pure mapping class group of the disc group is trivial. -/
theorem pureMappingClassAut_zero_one : pureMappingClassAut 0 1 = ⊥ := by
  apply le_antisymm
  · intro x _
    refine Subgroup.mem_bot.mpr ?_
    apply MulEquiv.ext
    intro z
    exact Subsingleton.elim _ _
  · exact bot_le

/-- The pure mapping class group of the sphere group is a subsingleton. -/
theorem subsingleton_pureMappingClassAut_zero_zero :
    Subsingleton (pureMappingClassAut 0 0) := by
  constructor
  intro x y
  apply Subtype.ext
  apply MulEquiv.ext
  intro z
  exact Subsingleton.elim _ _

/-- The pure mapping class group of the disc group is a subsingleton. -/
theorem subsingleton_pureMappingClassAut_zero_one :
    Subsingleton (pureMappingClassAut 0 1) := by
  constructor
  intro x y
  apply Subtype.ext
  apply MulEquiv.ext
  intro z
  exact Subsingleton.elim _ _

/-- The automorphism group of the sphere group has cardinality one. -/
theorem natCard_mulAut_zero_zero : Nat.card (MulAut (Orientable 0 0)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨subsingleton_mulAut_zero_zero, ⟨1⟩⟩

/-- The automorphism group of the disc group has cardinality one. -/
theorem natCard_mulAut_zero_one : Nat.card (MulAut (Orientable 0 1)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨subsingleton_mulAut_zero_one, ⟨1⟩⟩

end Orientable

end SurfaceGroup

end TauCeti
