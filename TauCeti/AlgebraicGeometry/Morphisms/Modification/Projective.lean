/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Integral projective modifications

Chow's lemma
(`TauCeti.AlgebraicGeometry.exists_projectiveModification_of_finite_irreducibleComponents`)
dominates a scheme proper over an affine base, with finitely many irreducible components, by a
modification that is projective, but possibly not reduced. Passing to the reduced structure, for an
integral proper scheme `X` the modification can be chosen integral
(`TauCeti.AlgebraicGeometry.exists_isIntegral_projectiveModification`), so that it has the function
field of `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.exists_isIntegral_projectiveModification`: Chow's lemma for integral
  schemes.

## References

* The Stacks Project, Section 30.18, *Chow's Lemma* (tag 0200).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Chow's lemma for integral schemes.** An integral scheme proper over an affine base admits
a surjective modification by an integral scheme projective over that base. -/
theorem exists_isIntegral_projectiveModification {R : Type u} [CommRing R]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of R))) (p : Y ⟶ X),
      IsIntegral Y ∧ IsModification p ∧ Surjective p ∧ Y.IsProjectiveOver R ∧
        p.IsOver (Spec (.of R)) := by
  obtain ⟨X', _, p, _, _, _, hp⟩ :=
    exists_projectiveModification_of_finite_irreducibleComponents (X ↘ Spec (.of R))
      (irreducibleComponents_eq_singleton (X := X) ▸ Set.finite_singleton _)
  let i := (vanishingIdeal (⊤ : Closeds X')).subschemeι
  let : (vanishingIdeal (⊤ : Closeds X')).subscheme.Over (Spec (.of R)) :=
    ⟨i ≫ X' ↘ Spec (.of R)⟩
  have : i.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p.IsOver (Spec (.of R)) := ⟨hp.symm⟩
  have : Surjective i := ⟨Set.range_eq_univ.mp <| by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_top]⟩
  have h := IsModification.comp_of_isClosedImmersion i p
  have := Scheme.Birational.irreducibleSpace (IsModification.birational (i ≫ p))
  exact ⟨_, inferInstance, i ≫ p, isIntegral_of_irreducibleSpace_of_isReduced _, h, inferInstance,
    Scheme.IsProjectiveOver.of_isClosedImmersion R i, inferInstance⟩

end TauCeti.AlgebraicGeometry
