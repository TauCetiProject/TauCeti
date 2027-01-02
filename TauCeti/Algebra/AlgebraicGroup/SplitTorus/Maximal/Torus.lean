/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal

/-!
# A split torus as its own split maximal torus

The split torus `𝔾ₘⁿ` over a commutative ring is a split maximal torus of itself, defined by the
zero ideal. It is used for the central torus of a product.

## Main definitions

* `TauCeti.SplitTorus.splitMaximalTorus`: the split torus as a split maximal torus of itself.

## Main results

* `TauCeti.SplitTorus.definingIdeal_splitMaximalTorus`: its ideal is zero.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The split torus of rank `n` as a split maximal torus of itself.** -/
noncomputable def splitMaximalTorus : SplitMaximalTorus R
    (DiagonalizableGroup.coordinateRing R (characterGroup (ULift.{u} (Fin n)))).obj n where
  coordinateMap := 𝟙 _
  surjective := (ConcreteCategory.bijective_of_isIso (𝟙 _)).2
  maximal k _ _ _ := by
    rw [(HopfIdeal.kerOfSurjective_eq_bot_iff _ _).2 (ConcreteCategory.bijective_of_isIso (𝟙 _)).1,
      CommHopfAlgCat.baseChangeHopfIdeal_bot]
    exact HopfIdeal.isMaximalTorus_bot (splitTorusCommHopfAlgProperty.torus _ _
      (((splitTorusCommHopfAlgProperty_iff _ _).2 ⟨n, ⟨Iso.refl _⟩⟩).baseChange k))

/-- The coordinate map of the split torus as its own maximal torus is the identity. -/
@[simp]
theorem splitMaximalTorus_coordinateMap : (splitMaximalTorus R n).coordinateMap = 𝟙 _ :=
  (rfl)

/-- The split torus is defined in itself by the zero ideal. -/
@[simp]
theorem definingIdeal_splitMaximalTorus : (splitMaximalTorus R n).definingIdeal = ⊥ :=
  (SplitMaximalTorus.definingIdeal_eq_kerOfSurjective _).trans <|
    (HopfIdeal.kerOfSurjective_eq_bot_iff _ _).2 (ConcreteCategory.bijective_of_isIso (𝟙 _)).1

end TauCeti.SplitTorus
