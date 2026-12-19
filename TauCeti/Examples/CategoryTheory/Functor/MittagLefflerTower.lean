/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Category.ModuleCat.Artinian
public import TauCeti.CategoryTheory.Functor.MittagLefflerTower

/-!
# Mittag–Leffler towers of abelian groups

Two Checks for `CategoryTheory.Functor.IsMittagLefflerTower` in `ModuleCat ℤ`:

* a tower of finite abelian groups is Mittag–Leffler, since finite modules are Artinian objects;
* the tower `ℤ/ℓ ← ℤ/ℓ ← ⋯` with zero transitions is Mittag–Leffler although, for `ℓ > 1`, none
  of its transitions is an epimorphism, so a condition asking the transitions to be eventually
  epimorphisms would reject it.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace MittagLefflerTowerExamples

/-- **A tower of finite abelian groups is Mittag–Leffler**: a finite `ℤ`-module is Artinian, so it
is an Artinian object of `ModuleCat ℤ`. -/
theorem isMittagLefflerTower_of_finite (F : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (hF : ∀ n, Finite (F.obj (op n))) : F.IsMittagLefflerTower :=
  Functor.isMittagLefflerTower_of_isArtinianObject fun n ↦
    have := hF n
    isArtinianObject.is_of_prop
      ((ModuleCat.isArtinianObject_iff _).2 (isArtinian_of_finite (R := ℤ)))

variable (ℓ : ℕ)

/-- The tower `ℤ/ℓ ← ℤ/ℓ ← ⋯` with zero transitions. -/
noncomputable abbrev zeroTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of ℤ (ZMod ℓ)) fun _ ↦ 0

/-- The tower `ℤ/ℓ` with zero transitions is Mittag–Leffler, being pro-zero. -/
theorem isMittagLefflerTower_zeroTower : (zeroTower ℓ).IsMittagLefflerTower :=
  Functor.IsProZero.isMittagLefflerTower <| (Functor.isProZero_iff _).2 fun j ↦
    ⟨op (j.unop + 1), (homOfLE (Nat.le_succ j.unop)).op, Functor.ofOpSequence_map_homOfLE_succ _ _⟩

/-- For `ℓ > 1` no transition of the tower `ℤ/ℓ` with zero transitions is an epimorphism. -/
theorem not_epi_map_zeroTower [Fact (1 < ℓ)] (n : ℕ) :
    ¬Epi ((zeroTower ℓ).map (homOfLE (Nat.le_succ n)).op) := fun h ↦ by
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    (0 : ModuleCat.of ℤ (ZMod ℓ) ⟶ ModuleCat.of ℤ (ZMod ℓ))).1 h (1 : ZMod ℓ)
  simp at hx

end MittagLefflerTowerExamples

end TauCeti
