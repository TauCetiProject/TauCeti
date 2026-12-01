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

A module over a preadditive category is semisimple (`TauCeti.ModCat.IsSemisimple`) when its
subobject lattice is complemented. Over an essentially small preadditive category, a module is
semisimple exactly when it is a coproduct of simple modules, by the decomposition theorem for
compactly generated subobject lattices. Without any smallness assumption, it suffices to test
complementedness on the representable modules to conclude that every module has complemented
subobjects; the proof uses the complete lattice of concrete submodules.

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

/-- A module over an essentially small preadditive category is semisimple if and only if it is
a small coproduct of simple modules. -/
theorem isSemisimple_iff_exists_iso_sigma [EssentiallySmall.{w} C] (M : ModCat.{w} C) :
    M.IsSemisimple ↔
      ∃ (ι : Type w) (A : ι → ModCat.{w} C), (∀ i, Simple (A i)) ∧ Nonempty (M ≅ ∐ A) :=
  complementedLattice_iff_exists_iso_sigma M

/-- Every module has complemented subobjects if and only if every representable does. -/
theorem forall_complementedLattice_subobject_iff_yoneda :
    (∀ M : ModCat.{v} C, ComplementedLattice (Subobject M)) ↔
      (∀ Y : C, ComplementedLattice (Subobject ((yoneda C).obj Y))) := by
  refine ⟨fun h Y ↦ h _, fun h M ↦ ?_⟩
  -- Subobject lattices of modules are complete through the order isomorphism with submodules.
  have key (N : ModCat.{v} C) : ComplementedLattice (Subobject N) ↔
      ∀ Q : Subobject N, (∀ A : Subobject N, IsAtom A → A ≤ Q) → Q = ⊤ := by
    let e := Submodule.orderIsoSubobject N
    rw [← e.complementedLattice_iff]
    constructor
    · intro _ Q hQ
      refine e.symm.injective ((map_top e.symm).symm ▸ eq_top_iff.2 ?_)
      refine sSup_atoms_eq_top.symm.le.trans (sSup_le fun A hA ↦ ?_)
      exact e.le_symm_apply.2 (hQ _ ((e.isAtom_iff A).2 hA))
    · intro hN
      apply complementedLattice_of_sSup_atoms_eq_top
      refine e.injective ((map_top e).symm ▸ hN _ fun A hA ↦ ?_)
      exact e.symm_apply_le.1 (le_sSup ((e.symm.isAtom_iff A).2 hA))
  rw [key]
  exact (isSeparating_yoneda (C := C)).eq_top_of_forall_isAtom_le fun _ ⟨Y⟩ ↦ (key _).1 (h Y)

end TauCeti.ModCat
