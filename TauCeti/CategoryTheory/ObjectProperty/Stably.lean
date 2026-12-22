/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Cancellation of summands, and objects stably in a class

Let `P` be a property of the objects of a category with binary biproducts. It is *closed under
cancellation* (`CategoryTheory.ObjectProperty.IsClosedUnderCancellation`) if `X` satisfies `P`
whenever `X ⊞ Y` and `Y` do. If `P` is moreover closed under isomorphisms, then in a split short
exact sequence whose middle term satisfies `P`, one outer term satisfies `P` as soon as the other
does. Every property stable under retracts is closed under cancellation, but not conversely: over a
Dedekind domain with nontrivial class group, the finitely generated stably free modules are closed
under cancellation, while a nonprincipal ideal is a retract of a finitely generated free module and
is not stably free.

An object `X` is *stably in* `P` (`CategoryTheory.ObjectProperty.stably`) if `X ⊞ Y ≅ Z` for some
`Y` and `Z` satisfying `P`. For the finitely generated free modules these are the finitely generated
stably free modules. If `P` is closed under binary products, then `P.stably` is the smallest
property containing `P` which is closed under isomorphisms and cancellation
(`CategoryTheory.ObjectProperty.stably_le_iff`).

## Main definitions

* `CategoryTheory.ObjectProperty.IsClosedUnderCancellation`: closure under cancellation of summands.
* `CategoryTheory.ObjectProperty.stably`: the objects stably in `P`.

## Main results

* `CategoryTheory.ObjectProperty.prop_X₁_of_splitting` and
  `CategoryTheory.ObjectProperty.prop_X₃_of_splitting`: cancellation in a split short complex.
* `CategoryTheory.ObjectProperty.isClosedUnderCancellation_stably`: the objects stably in `P` are
  closed under cancellation when `P` is closed under binary products.
* `CategoryTheory.ObjectProperty.stably_le_iff`: the universal property of `P.stably`.
* `CategoryTheory.ObjectProperty.stably_eq_self`: `P.stably = P` if `P` is closed under binary
  products, isomorphisms and cancellation.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, Remark 1.1.8.
-/

public section

open CategoryTheory.Limits ZeroObject

namespace CategoryTheory.ObjectProperty

universe v u

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] [HasBinaryBiproducts C] (P Q : ObjectProperty C)

/-- A property `P` of objects is *closed under cancellation* if `X` satisfies `P` whenever `X ⊞ Y`
and `Y` do. -/
class IsClosedUnderCancellation : Prop where
  prop_of_biprod {X Y : C} (h : P (X ⊞ Y)) (hY : P Y) : P X

variable {X Y : C}

/-- Cancellation of the right summand of a biproduct. -/
theorem prop_left_of_biprod [P.IsClosedUnderCancellation] (h : P (X ⊞ Y)) (hY : P Y) : P X :=
  IsClosedUnderCancellation.prop_of_biprod h hY

/-- Cancellation of the left summand of a biproduct. -/
theorem prop_right_of_biprod [P.IsClosedUnderCancellation] [P.IsClosedUnderIsomorphisms]
    (h : P (X ⊞ Y)) (hX : P X) : P Y :=
  P.prop_left_of_biprod (P.prop_of_iso (biprod.braiding X Y) h) hX

-- see Note [lower instance priority]
/-- A property stable under retracts is closed under cancellation. -/
instance (priority := 100) isClosedUnderCancellation_of_isStableUnderRetracts
    [P.IsStableUnderRetracts] : P.IsClosedUnderCancellation where
  prop_of_biprod h _ := IsStableUnderRetracts.of_biprod_left P h

instance isClosedUnderCancellation_inf [P.IsClosedUnderCancellation]
    [Q.IsClosedUnderCancellation] : (P ⊓ Q).IsClosedUnderCancellation where
  prop_of_biprod h hY := ⟨P.prop_left_of_biprod h.1 hY.1, Q.prop_left_of_biprod h.2 hY.2⟩

/-- A nonempty property closed under isomorphisms and cancellation holds for zero objects: cancel
`Y` from `0 ⊞ Y ≅ Y`. -/
theorem containsZero_of_isClosedUnderCancellation [HasZeroObject C] [P.Nonempty]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation] : P.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, P.prop_left_of_biprod
    (P.prop_of_iso (isoZeroBiprod (isZero_zero C)) P.prop_arbitrary) P.prop_arbitrary⟩

/-! ### Objects stably in a class -/

/-- An object `X` is *stably in* `P` if `X ⊞ Y ≅ Z` for some objects `Y` and `Z` satisfying `P`. -/
def stably : ObjectProperty C :=
  fun X ↦ ∃ Y Z : C, P Y ∧ P Z ∧ Nonempty (X ⊞ Y ≅ Z)

theorem stably_iff : P.stably X ↔ ∃ Y Z : C, P Y ∧ P Z ∧ Nonempty (X ⊞ Y ≅ Z) :=
  (Iff.rfl)

/-- If `P` is closed under isomorphisms, then `X` is stably in `P` exactly when `X ⊞ Y` satisfies
`P` for some `Y` satisfying `P`. -/
theorem stably_iff_exists_biprod [P.IsClosedUnderIsomorphisms] :
    P.stably X ↔ ∃ Y : C, P Y ∧ P (X ⊞ Y) :=
  ⟨fun ⟨Y, _, hY, hZ, ⟨e⟩⟩ ↦ ⟨Y, hY, P.prop_of_iso e.symm hZ⟩,
    fun ⟨Y, hY, h⟩ ↦ ⟨Y, _, hY, h, ⟨Iso.refl _⟩⟩⟩

variable {P} in
/-- If `X ⊞ Y` and `Y` satisfy `P`, then `X` is stably in `P`. -/
theorem stably_of_biprod (h : P (X ⊞ Y)) (hY : P Y) : P.stably X :=
  ⟨Y, _, hY, h, ⟨Iso.refl _⟩⟩

instance isClosedUnderIsomorphisms_stably : P.stably.IsClosedUnderIsomorphisms where
  of_iso := fun e ⟨Y, Z, hY, hZ, ⟨f⟩⟩ ↦ ⟨Y, Z, hY, hZ, ⟨biprod.mapIso e.symm (Iso.refl Y) ≪≫ f⟩⟩

variable {P Q} in
/-- Being stably in `P` is monotone in `P`. -/
@[gcongr]
theorem stably_mono (h : P ≤ Q) : P.stably ≤ Q.stably :=
  fun _ ⟨Y, Z, hY, hZ, e⟩ ↦ ⟨Y, Z, h _ hY, h _ hZ, e⟩

variable {P Q} in
/-- If `Q` contains `P` and is closed under isomorphisms and cancellation, then every object stably
in `P` satisfies `Q`. -/
theorem stably_le [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderCancellation] (h : P ≤ Q) :
    P.stably ≤ Q :=
  fun _ ⟨_, _, hY, hZ, ⟨e⟩⟩ ↦ Q.prop_left_of_biprod (Q.prop_of_iso e.symm (h _ hZ)) (h _ hY)

section IsClosedUnderBinaryProducts

variable [P.IsClosedUnderBinaryProducts]

/-- Objects satisfying `P` are stably in `P`. -/
theorem le_stably : P ≤ P.stably :=
  fun _ hX ↦ stably_of_biprod (P.prop_biprod_of_isClosedUnderBinaryProducts hX hX) hX

/-- The objects stably in `P` are closed under binary products. -/
instance isClosedUnderBinaryProducts_stably : P.stably.IsClosedUnderBinaryProducts :=
  P.stably.isClosedUnderBinaryProducts_of_prop_biprod
    fun X₁ X₂ ⟨Y₁, Z₁, hY₁, hZ₁, ⟨e₁⟩⟩ ⟨Y₂, Z₂, hY₂, hZ₂, ⟨e₂⟩⟩ ↦
      ⟨Y₁ ⊞ Y₂, Z₁ ⊞ Z₂, P.prop_biprod_of_isClosedUnderBinaryProducts hY₁ hY₂,
        P.prop_biprod_of_isClosedUnderBinaryProducts hZ₁ hZ₂,
        ⟨TauCeti.biprodFourMiddleIso X₁ X₂ Y₁ Y₂ ≪≫ biprod.mapIso e₁ e₂⟩⟩

/-- **Cancellation for objects stably in a class**: if `X ⊞ Y` and `Y` are stably in `P`, so is
`X`. -/
instance isClosedUnderCancellation_stably : P.stably.IsClosedUnderCancellation where
  prop_of_biprod {X Y} := by
    -- If `(X ⊞ Y) ⊞ A ≅ B` and `Y ⊞ A' ≅ B'`, add `B' ⊞ A ≅ (Y ⊞ A') ⊞ A` to `X`.
    rintro ⟨A, B, hA, hB, ⟨e⟩⟩ ⟨A', B', hA', hB', ⟨e'⟩⟩
    refine ⟨B' ⊞ A, B ⊞ A', P.prop_biprod_of_isClosedUnderBinaryProducts hB' hA,
      P.prop_biprod_of_isClosedUnderBinaryProducts hB hA', ⟨?_⟩⟩
    exact biprod.mapIso (Iso.refl X) (biprod.mapIso (e'.symm ≪≫ biprod.braiding Y A')
        (Iso.refl A) ≪≫ biprod.associator A' Y A ≪≫ biprod.braiding A' (Y ⊞ A)) ≪≫
      (biprod.associator X (Y ⊞ A) A').symm ≪≫
      biprod.mapIso ((biprod.associator X Y A).symm ≪≫ e) (Iso.refl A')

variable {P Q} in
/-- **Universal property of the objects stably in a class**: `P.stably` is the smallest property
containing `P` which is closed under isomorphisms and cancellation. -/
theorem stably_le_iff [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderCancellation] :
    P.stably ≤ Q ↔ P ≤ Q :=
  ⟨P.le_stably.trans, stably_le⟩

/-- A property closed under binary products, isomorphisms and cancellation holds for all objects
stably satisfying it. -/
@[simp]
theorem stably_eq_self [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation] :
    P.stably = P :=
  le_antisymm (stably_le le_rfl) P.le_stably

end IsClosedUnderBinaryProducts

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] (P : ObjectProperty C)
  [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation] {S : ShortComplex C}

/-- In a split short complex whose middle and right terms satisfy a property closed under
cancellation, the left term satisfies it. -/
theorem prop_X₁_of_splitting (σ : S.Splitting) (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.X₁ :=
  P.prop_left_of_biprod (P.prop_of_iso σ.isoBinaryBiproduct h₂) h₃

/-- In a split short complex whose left and middle terms satisfy a property closed under
cancellation, the right term satisfies it. -/
theorem prop_X₃_of_splitting (σ : S.Splitting) (h₁ : P S.X₁) (h₂ : P S.X₂) : P S.X₃ :=
  P.prop_right_of_biprod (P.prop_of_iso σ.isoBinaryBiproduct h₂) h₁

end Preadditive

end CategoryTheory.ObjectProperty
