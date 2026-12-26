/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal

/-!
# Complete hereditary cotorsion pairs

The two classes are mutual orthogonals for all positive Ext degrees. Completeness supplies
short exact sequences starting and ending at every object. We record the approximation
properties of the maps in these sequences. They follow from degree-one orthogonality by
`ShortComplex.ShortExact.isRightApproximation` and `ShortComplex.ShortExact.isLeftApproximation`.

The two classes are resolving and coresolving, respectively, even without enough projectives
or injectives. In particular the orthogonality identities also hold in degree one alone.

## References

* H. Krause, *Homological Theory of Representations* (2021), §7.1, definition preceding
  Remark 7.1.9 and Lemma 7.1.12.
-/

public section

namespace CategoryTheory.ObjectProperty

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A complete hereditary cotorsion pair consists of two mutually Ext-orthogonal classes
with special approximations in both directions. -/
structure IsCompleteHereditaryCotorsionPair (P Q : ObjectProperty C) : Prop where
  /-- The left class is the positive left Ext orthogonal of the right class. -/
  positiveExtLeftOrthogonal_eq : Q.positiveExtLeftOrthogonal.{w} = P
  /-- The right class is the positive right Ext orthogonal of the left class. -/
  positiveExtRightOrthogonal_eq : P.positiveExtRightOrthogonal.{w} = Q
  /-- Every object admits a special right approximation by the left class. -/
  exists_shortExact_isRightApproximation (M : C) :
    ∃ (X Y : C) (i : Y ⟶ X) (p : X ⟶ M) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ P.IsRightApproximation p ∧ Q Y
  /-- Every object admits a special left approximation by the right class. -/
  exists_shortExact_isLeftApproximation (M : C) :
    ∃ (X Y : C) (i : M ⟶ Y) (p : Y ⟶ X) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ Q.IsLeftApproximation i ∧ P X

namespace IsCompleteHereditaryCotorsionPair

variable {P Q : ObjectProperty C} (h : P.IsCompleteHereditaryCotorsionPair.{w} Q)

include h

/-- The left class of a complete hereditary cotorsion pair is resolving. -/
theorem isARResolving : P.IsARResolving := by
  rw [← h.positiveExtLeftOrthogonal_eq, isARResolving_positiveExtLeftOrthogonal_iff,
    h.positiveExtLeftOrthogonal_eq]
  intro M
  obtain ⟨X, _, _, p, _, hS, hp, _⟩ := h.exists_shortExact_isRightApproximation M
  exact ⟨X, p, hp.prop, hS.epi_g⟩

/-- The right class of a complete hereditary cotorsion pair is coresolving. -/
theorem isARCoresolving : Q.IsARCoresolving := by
  rw [← h.positiveExtRightOrthogonal_eq, isARCoresolving_positiveExtRightOrthogonal_iff,
    h.positiveExtRightOrthogonal_eq]
  intro M
  obtain ⟨_, Y, i, _, _, hS, hi, _⟩ := h.exists_shortExact_isLeftApproximation M
  exact ⟨Y, i, hi.prop, hS.mono_f⟩

/-- The left class is contravariantly finite. -/
theorem isContravariantlyFinite : P.IsContravariantlyFinite := by
  refine isContravariantlyFinite_iff.2 fun M ↦ ?_
  obtain ⟨X, _, _, p, _, _, hp, _⟩ := h.exists_shortExact_isRightApproximation M
  exact ⟨X, p, hp⟩

/-- The right class is covariantly finite. -/
theorem isCovariantlyFinite : Q.IsCovariantlyFinite := by
  refine isCovariantlyFinite_iff.2 fun M ↦ ?_
  obtain ⟨_, Y, i, _, _, _, hi, _⟩ := h.exists_shortExact_isLeftApproximation M
  exact ⟨Y, i, hi⟩

/-- Degree-one left orthogonality to the right class detects the left class. -/
theorem extLeftOrthogonal_one_eq : Q.extLeftOrthogonal.{w} 1 = P := by
  have := h.isARCoresolving
  exact Q.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal.trans h.positiveExtLeftOrthogonal_eq

/-- Degree-one right orthogonality to the left class detects the right class. -/
theorem extRightOrthogonal_one_eq : P.extRightOrthogonal.{w} 1 = Q := by
  have := h.isARResolving
  exact P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal.trans h.positiveExtRightOrthogonal_eq

end IsCompleteHereditaryCotorsionPair

end CategoryTheory.ObjectProperty
