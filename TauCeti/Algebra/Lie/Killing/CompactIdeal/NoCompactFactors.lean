/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.CompactIdeal.Prod

/-!
# Lie algebras with no compact factors

A simple ideal of a semisimple Lie algebra over an ordered field is *compact* if its Killing form is
negative definite. A semisimple Lie algebra has *no compact factors* if none of its simple ideals is
compact. Equivalently its compact ideal `LieAlgebra.compactIdeal`, the sum of the compact simple
ideals, is zero; its noncompact ideal is the whole algebra; or no nonzero ideal, simple or not, has
negative definite Killing form.

The property is invariant under isomorphism, a product has it exactly when both factors do, and a
simple Lie algebra has it exactly when its Killing form is not negative definite.

As in Mathlib's `LieAlgebra.IsSemisimple`, simple ideals are the atoms of the lattice of Lie ideals.

## Main definitions

* `LieAlgebra.HasNoCompactFactors`: no simple ideal has negative definite Killing form.

## Main results

* `LieAlgebra.hasNoCompactFactors_iff_compactIdeal_eq_bot`,
  `LieAlgebra.hasNoCompactFactors_iff_noncompactIdeal_eq_top`: the characterizations by the compact
  and noncompact ideals.
* `LieAlgebra.hasNoCompactFactors_iff_forall_ne_bot`: no nonzero ideal has negative definite Killing
  form.
* `LieEquiv.hasNoCompactFactors_iff`: invariance under isomorphism.
* `LieAlgebra.hasNoCompactFactors_prod_iff`: products.
* `LieAlgebra.hasNoCompactFactors_iff_of_isSimple`: simple Lie algebras.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
-/

public section

open LieModule

namespace LieAlgebra

variable (K L : Type*) [Field K] [LinearOrder K] [LieRing L] [LieAlgebra K L]

/-- A semisimple Lie algebra over an ordered field has **no compact factors** if none of its simple
ideals has negative definite Killing form. The zero Lie algebra has no simple ideals, so it has no
compact factors. -/
def HasNoCompactFactors : Prop :=
  ∀ I : LieIdeal K L, IsAtom I → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0

variable {K L}

/-- Unfolds `LieAlgebra.HasNoCompactFactors`. -/
theorem hasNoCompactFactors_iff : HasNoCompactFactors K L ↔
    ∀ I : LieIdeal K L, IsAtom I → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0 :=
  Iff.rfl

/-- The zero Lie algebra has no compact factors. -/
theorem hasNoCompactFactors_of_subsingleton [Subsingleton L] : HasNoCompactFactors K L :=
  fun I hI ↦ absurd (Subsingleton.elim I ⊥) hI.1

variable [FiniteDimensional K L]

/-- **A Lie algebra has no compact factors exactly when its compact ideal is zero.** -/
theorem hasNoCompactFactors_iff_compactIdeal_eq_bot :
    HasNoCompactFactors K L ↔ compactIdeal K L = ⊥ := by
  simp only [hasNoCompactFactors_iff, ← LieIdeal.forall_killingForm_neg_iff, ← le_bot_iff,
    compactIdeal_le_iff]
  exact forall₂_congr fun I hI ↦ forall_congr' fun _ ↦
    (iff_false_intro (mt le_bot_iff.mp hI.1)).symm

/-- A semisimple Lie algebra has no compact factors exactly when its noncompact ideal is the whole
algebra. -/
theorem hasNoCompactFactors_iff_noncompactIdeal_eq_top [IsSemisimple K L] :
    HasNoCompactFactors K L ↔ noncompactIdeal K L = ⊤ := by
  rw [hasNoCompactFactors_iff_compactIdeal_eq_bot]
  have h := isCompl_compactIdeal_noncompactIdeal (K := K) (L := L)
  exact ⟨fun h₀ ↦ by simpa [h₀] using h.sup_eq_top, fun h₁ ↦ by simpa [h₁] using h.inf_eq_bot⟩

/-- A semisimple Lie algebra has no compact factors exactly when no nonzero ideal, simple or not,
has negative definite Killing form. -/
theorem hasNoCompactFactors_iff_forall_ne_bot [IsSemisimple K L] : HasNoCompactFactors K L ↔
    ∀ I : LieIdeal K L, I ≠ ⊥ → ¬ ∀ x : I, x ≠ 0 → killingForm K I x x < 0 := by
  refine ⟨fun h I hI hneg ↦ hI (le_bot_iff.mp ?_), fun h I hI ↦ h I hI.1⟩
  exact (le_compactIdeal_of_forall_killingForm_neg (I.forall_killingForm_neg_iff.mpr hneg)).trans
    (hasNoCompactFactors_iff_compactIdeal_eq_bot.mp h).le

/-- A simple Lie algebra has no compact factors exactly when its Killing form is not negative
definite. -/
theorem hasNoCompactFactors_iff_of_isSimple [IsSimple K L] :
    HasNoCompactFactors K L ↔ ¬ ∀ x : L, x ≠ 0 → killingForm K L x x < 0 := by
  have htop : IsAtom (⊤ : LieIdeal K L) := isAtom_top
  refine ⟨fun h hneg ↦ h ⊤ htop ((⊤ : LieIdeal K L).forall_killingForm_neg_iff.mp
    fun x _ ↦ hneg x), fun h I hI hneg ↦ h fun x ↦ ?_⟩
  obtain rfl := (IsSimple.eq_bot_or_eq_top (R := K) I).resolve_left hI.1
  exact (⊤ : LieIdeal K L).forall_killingForm_neg_iff.mpr hneg x (LieSubmodule.mem_top x)

/-- **A product has no compact factors exactly when neither factor has any**, for
finite-dimensional Lie algebras with nondegenerate Killing form. -/
@[simp]
theorem hasNoCompactFactors_prod_iff {L' : Type*} [LieRing L'] [LieAlgebra K L']
    [FiniteDimensional K L'] [IsKilling K L] [IsKilling K L'] :
    HasNoCompactFactors K (L × L') ↔ HasNoCompactFactors K L ∧ HasNoCompactFactors K L' := by
  simp only [hasNoCompactFactors_iff_compactIdeal_eq_bot, LieSubmodule.eq_bot_iff,
    mem_compactIdeal_prod_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ congrArg Prod.fst (h (x, 0) ⟨hx, zero_mem _⟩),
    fun y hy ↦ congrArg Prod.snd (h (0, y) ⟨zero_mem _, hy⟩)⟩,
    fun h p hp ↦ Prod.ext (h.1 _ hp.1) (h.2 _ hp.2)⟩

end LieAlgebra

/-- Having no compact factors is invariant under isomorphism of Lie algebras. -/
theorem LieEquiv.hasNoCompactFactors_iff {K L L' : Type*} [Field K] [LinearOrder K] [LieRing L]
    [LieAlgebra K L] [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.HasNoCompactFactors K L ↔ LieAlgebra.HasNoCompactFactors K L' := by
  have : FiniteDimensional K L' := e.toLinearEquiv.finiteDimensional
  rw [LieAlgebra.hasNoCompactFactors_iff_compactIdeal_eq_bot,
    LieAlgebra.hasNoCompactFactors_iff_compactIdeal_eq_bot, ← e.map_compactIdeal,
    ← LieIdeal.orderIsoMapComap_apply, map_eq_bot_iff]
