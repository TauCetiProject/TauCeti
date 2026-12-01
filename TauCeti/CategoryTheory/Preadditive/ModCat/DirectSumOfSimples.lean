/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Semisimple
public import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

/-!
# Direct sums of simple modules over a preadditive category

A module with complemented subobjects over an essentially small preadditive category is a
coproduct of simple modules by the decomposition theorem for compactly generated subobject
lattices. It suffices to test complementedness on the representable modules to conclude that
every module admits such a decomposition.

See B. Mitchell, *Rings with several objects*, §4, p. 19, and D. Simson,
*On pure global dimension of locally finitely presented Grothendieck categories*, §1, p. 93,
for the criterion on representables. Here modules are contravariant.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module over an essentially small preadditive category is semisimple, in the sense that
its subobject lattice is complemented, if and only if it is a small coproduct of simple
modules. -/
theorem isSemisimple_iff_exists_iso_sigma [EssentiallySmall.{w} C] (M : ModCat.{w} C) :
    ComplementedLattice (Subobject M) ↔
      ∃ (ι : Type w) (A : ι → ModCat.{w} C), (∀ i, Simple (A i)) ∧ Nonempty (M ≅ ∐ A) :=
  Subobject.complementedLattice_iff_exists_iso_sigma M

variable [EssentiallySmall.{v} C]

/-- Every module has complemented subobjects if and only if every representable does. -/
theorem forall_complementedLattice_subobject_iff_yoneda :
    (∀ M : ModCat.{v} C, ComplementedLattice (Subobject M)) ↔
      (∀ Y : C, ComplementedLattice (Subobject ((yoneda C).obj Y))) := by
  rw [(isSeparating_yoneda (C := C)).forall_complementedLattice_subobject_iff]
  exact ⟨fun h Y ↦ h _ ⟨Y⟩, fun h _ ⟨Y⟩ ↦ h Y⟩

end TauCeti.ModCat
