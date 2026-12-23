/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Separation
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Finite flags with split steps

If every conflation between two allowed factors splits,
the filtered objects are precisely finite biproducts of allowed factors up to isomorphism.
When idempotents split and the factors have local endomorphism rings, this description
also gives closure under retracts.

This is the single-layer argument of J. E. Pérez Terrazas, *A note on homological systems*,
arXiv:2105.02355 (2021), Proposition 0.7 and Corollary 0.8(3), applied to an exact category.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) (P : ObjectProperty C)

attribute [local instance] hasFiniteBiproducts_of_hasBinaryBiproducts

/-- A finite biproduct of allowed factors admits a flag, as does any isomorphic object. -/
theorem hasFiniteFlag_of_iso_biproduct {ι : Type*} [Finite ι] {Y : ι → C}
    {X : C} (e : X ≅ ⨁ Y) (hY : ∀ i, P (Y i)) : E.hasFiniteFlag P X :=
  (E.hasFiniteFlag P).prop_of_iso e.symm
    ((E.hasFiniteFlag P).prop_of_isColimit_cofan (biproduct.isColimit Y)
      fun i ↦ E.le_hasFiniteFlag P _ (hY i))

/-- If every conflation between two allowed factors splits, having a flag
is equivalent to being a finite biproduct of allowed factors up to isomorphism. -/
theorem hasFiniteFlag_iff_exists_iso_biproduct_of_split
    (hsplit : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
      P S.X₁ → Nonempty S.Splitting) (X : C) :
    E.hasFiniteFlag P X ↔ ∃ (ι : Type) (_ : Finite ι) (Y : ι → C),
      (∀ i, P (Y i)) ∧ Nonempty (X ≅ ⨁ Y) := by
  constructor
  · intro hX
    refine hX.induction_on (motive := fun Z ↦ ∃ (ι : Type) (_ : Finite ι) (Y : ι → C),
      (∀ i, P (Y i)) ∧ Nonempty (Z ≅ ⨁ Y)) ?_ ?_
    · intro Z hZ
      exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim,
        ⟨hZ.iso (isZero_biproduct_of_isEmpty _)⟩⟩
    · rintro S hS ⟨ι, _, Y, hY, ⟨e⟩⟩ h₃
      have h₁ := E.hasFiniteFlag_of_iso_biproduct P e hY
      obtain ⟨s⟩ := h₁.nonempty_splitting (fun h ↦ hsplit h h₃) hS
      let Z : Option ι → C := fun j ↦ j.elim S.X₃ Y
      refine ⟨Option ι, inferInstance, Z, ?_, ⟨s.isoBinaryBiproduct ≪≫
        biprod.braiding _ _ ≪≫ biprod.mapIso (Iso.refl _) e ≪≫
        (biproductOptionIso Z).symm⟩⟩
      rintro (_ | i)
      · exact h₃
      · exact hY i
  · rintro ⟨ι, _, Y, hY, ⟨e⟩⟩
    exact E.hasFiniteFlag_of_iso_biproduct P e hY

/-- If idempotents split, flags by factors with local endomorphism rings are closed
under retracts whenever every conflation between two allowed factors splits. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_split [IsIdempotentComplete C]
    (hlocal : ∀ X, P X → IsLocalRing (End X))
    (hsplit : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₃ →
      P S.X₁ → Nonempty S.Splitting) :
    (E.hasFiniteFlag P).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨ι, _, Z, hZ, ⟨e⟩⟩ :=
      (E.hasFiniteFlag_iff_exists_iso_biproduct_of_split P hsplit Y).mp hY
    have hl (i : ι) := hlocal _ (hZ i)
    obtain ⟨n, W, hW, ⟨f⟩⟩ := exists_iso_biproduct_of_retract Z hl (r.trans e.retract)
    refine (E.hasFiniteFlag P).prop_of_iso f.symm
      ((E.hasFiniteFlag P).prop_of_isColimit_cofan (biproduct.isColimit W) fun j ↦ ?_)
    have := hW j
    let t : Retract (W j) X := ⟨biproduct.ι W j ≫ f.inv, f.hom ≫ biproduct.π W j, by simp⟩
    let u := t.trans (r.trans e.retract)
    obtain ⟨i, hi⟩ := exists_isIso_comp_π_of_retract Z hl u
    exact (E.hasFiniteFlag P).prop_of_iso (asIso (u.i ≫ biproduct.π Z i)).symm
      (E.le_hasFiniteFlag P _ (hZ i))

end TauCeti.ExactStructure
