/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.CompactSubobjects
public import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Reduction
public import TauCeti.CategoryTheory.Semisimple.Coproduct

import Mathlib.Order.Bounds.OrderIso

/-!
# Semisimple modules over a preadditive category

A module over a preadditive category is semisimple (`TauCeti.ModCat.IsSemisimple`) when its
subobject lattice is complemented. Over an essentially small preadditive category, a module is
semisimple exactly when it is a coproduct of simple modules, by the decomposition theorem for
compactly generated subobject lattices. Without any smallness assumption, a module is
semisimple exactly when its simple subobjects have least upper bound `⊤`, since its subobjects
are order-isomorphic to the complete lattice of concrete submodules. Consequently every module
is semisimple as soon as every representable module is. Restriction along the quotient functor
`C ⥤ C ⧸ I` by a two-sided ideal preserves and reflects semisimplicity, as it identifies the
submodule lattices.

See B. Mitchell, *Rings with several objects*, §4, p. 19, and D. Simson,
*On pure global dimension of locally finitely presented Grothendieck categories*, §1, p. 93,
for the criterion on representables. Here modules are contravariant.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module over a preadditive category is semisimple if its subobject lattice is
complemented. -/
abbrev IsSemisimple (M : ModCat.{w} C) : Prop :=
  ComplementedLattice (Subobject M)

/-- A module is semisimple if and only if its lattice of concrete submodules is complemented. -/
theorem isSemisimple_iff_complementedLattice_submodule (M : ModCat.{w} C) :
    M.IsSemisimple ↔ ComplementedLattice (Submodule M) :=
  (Submodule.orderIsoSubobject M).complementedLattice_iff.symm

/-- A module over an essentially small preadditive category is semisimple if and only if it is
a small coproduct of simple modules. -/
theorem isSemisimple_iff_exists_iso_sigma [EssentiallySmall.{w} C] (M : ModCat.{w} C) :
    M.IsSemisimple ↔
      ∃ (ι : Type w) (A : ι → ModCat.{w} C), (∀ i, Simple (A i)) ∧ Nonempty (M ≅ ∐ A) :=
  complementedLattice_iff_exists_iso_sigma M

/-- A module is semisimple if and only if its simple subobjects have least upper bound `⊤`.
This holds in every value universe, with no smallness assumption on `C`. -/
theorem isSemisimple_iff_isLUB_atoms (M : ModCat.{w} C) :
    M.IsSemisimple ↔ IsLUB {A : Subobject M | IsAtom A} ⊤ := by
  -- Concrete submodules form a complete lattice, order-isomorphic to the subobjects.
  let e := Submodule.orderIsoSubobject M
  have he : e ⁻¹' {A : Subobject M | IsAtom A} = {S | IsAtom S} := Set.ext e.isAtom_iff
  rw [isSemisimple_iff_complementedLattice_submodule, ← e.isLUB_preimage', he, map_top,
    isLUB_iff_sSup_eq]
  exact ⟨fun _ ↦ sSup_atoms_eq_top, complementedLattice_of_sSup_atoms_eq_top⟩

/-- Every module is semisimple if and only if every representable module is. -/
theorem forall_isSemisimple_iff_yoneda :
    (∀ M : ModCat.{v} C, M.IsSemisimple) ↔ ∀ Y : C, ((yoneda C).obj Y).IsSemisimple := by
  refine ⟨fun h Y ↦ h _, fun h M ↦ (isSemisimple_iff_isLUB_atoms M).2 ?_⟩
  exact (isSeparating_yoneda (C := C)).isDetecting.isLUB_atoms (X := M) fun _ ⟨Y⟩ ↦
    (isSemisimple_iff_isLUB_atoms _).1 (h Y)

end TauCeti.ModCat

namespace TauCeti.MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A module over the quotient `C ⧸ I` by a two-sided ideal is semisimple exactly when its
restriction to `C` is. -/
@[simp]
theorem isSemisimple_restrictModCat_obj_iff (I : MorphismIdeal C) (G : ModCat.{w} I.Quotient) :
    (I.restrictModCat.obj G).IsSemisimple ↔ G.IsSemisimple := by
  rw [ModCat.isSemisimple_iff_complementedLattice_submodule,
    ModCat.isSemisimple_iff_complementedLattice_submodule]
  exact (I.submoduleRestrictModCatOrderIso G).complementedLattice_iff

end TauCeti.MorphismIdeal
