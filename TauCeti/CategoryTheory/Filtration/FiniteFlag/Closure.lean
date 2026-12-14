/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Extension
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-!
# Objects with finite flags

In an abelian category, the objects admitting a finite flag with factors in an
isomorphism-closed class `P` form the least extension-closed class containing zero and `P`.
In particular, a flag whose factors themselves admit such flags can be refined to a
single flag with factors in `P`.

Closure under finite direct sums follows from extension closure and the empty flag,
via `ObjectProperty.isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions`.
No closure under direct summands is imposed.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

variable {C : Type*} [Category* C] {P Q : ObjectProperty C} {X : C}

section

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The object property of admitting a finite flag all of whose factors satisfy `P`. -/
def hasFiniteFlag (P : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ n, Nonempty (FiniteFlag P X n)

/-- Forget the length and the particular choice of flag. -/
lemma FiniteFlag.hasFiniteFlag {n : ℕ} (F : FiniteFlag P X n) : P.hasFiniteFlag X :=
  ⟨n, ⟨F⟩⟩

/-- A witness for the flag property gives a length and a flag of that length. -/
lemma prop_hasFiniteFlag_iff (P : ObjectProperty C) (X : C) :
    P.hasFiniteFlag X ↔ ∃ n, Nonempty (FiniteFlag P X n) := Iff.rfl

instance [HasZeroObject C] (P : ObjectProperty C) : P.hasFiniteFlag.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (FiniteFlag.nil P (isZero_zero C)).hasFiniteFlag⟩

instance (P : ObjectProperty C) : P.hasFiniteFlag.IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e ⟨n, ⟨F⟩⟩
    exact (F.ofIso e).hasFiniteFlag

/-- Enlarging the class of allowed factors preserves the existence of a flag. -/
lemma hasFiniteFlag_monotone (h : P ≤ Q) : P.hasFiniteFlag ≤ Q.hasFiniteFlag := by
  rintro X ⟨n, ⟨F⟩⟩
  exact (F.mono h).hasFiniteFlag

/-- A one-step flag realizes every allowed factor. -/
@[simp]
lemma le_hasFiniteFlag (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P ≤ P.hasFiniteFlag :=
  fun _ hX ↦ (FiniteFlag.single hX).hasFiniteFlag

end

variable [Abelian C]

/-- If each specific quotient of the given flag has a flag by `Q`, so does the whole object. -/
lemma FiniteFlag.hasFiniteFlag_of_factors [Q.IsClosedUnderIsomorphisms] {n : ℕ}
    (F : FiniteFlag P X n)
    (h : ∀ i, Q.hasFiniteFlag (cokernel (F.filtration.flagStep i))) : Q.hasFiniteFlag X := by
  choose k hk using h
  exact (F.refinement (fun i ↦ (hk i).some)).hasFiniteFlag

/-- To prove a property for all objects filtered by `P`, start with zero objects and
extend a previously treated object by one factor in `P`. -/
@[elab_as_elim]
lemma hasFiniteFlag.induction_on {motive : C → Prop} {X : C} (hX : P.hasFiniteFlag X)
    (zero : ∀ {Z : C}, IsZero Z → motive Z)
    (step : ∀ {S : ShortComplex C}, S.ShortExact → motive S.X₁ → P S.X₃ → motive S.X₂) :
    motive X := by
  obtain ⟨n, ⟨F⟩⟩ := hX
  exact F.induction_on (motive := fun _ ↦ motive) zero (fun hS ↦ step hS)

instance (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.hasFiniteFlag.IsClosedUnderExtensions where
  prop_X₂_of_shortExact := by
    rintro S hS ⟨m, ⟨F⟩⟩ ⟨n, ⟨G⟩⟩
    exact (F.append hS G).hasFiniteFlag

/-- Finite coproducts of filtered objects are filtered. -/
instance (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.hasFiniteFlag.IsClosedUnderFiniteCoproducts := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact P.hasFiniteFlag.isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions

/-- Every extension-closed class containing zero and the allowed factors contains
all objects filtered by those factors. -/
lemma hasFiniteFlag_le [Q.ContainsZero] [Q.IsClosedUnderExtensions] (h : P ≤ Q) :
    P.hasFiniteFlag ≤ Q := by
  have : Q.IsClosedUnderIsomorphisms := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  intro X hX
  exact hX.induction_on (motive := Q) Q.prop_of_isZero
    (fun hS h₁ h₃ ↦ Q.prop_X₂_of_shortExact hS h₁ (h _ h₃))

/-- Finite flags generate the least extension-closed class containing zero and `P`. -/
lemma hasFiniteFlag_le_iff [P.IsClosedUnderIsomorphisms] [Q.ContainsZero]
    [Q.IsClosedUnderExtensions] : P.hasFiniteFlag ≤ Q ↔ P ≤ Q :=
  ⟨P.le_hasFiniteFlag.trans, hasFiniteFlag_le⟩

/-- An extension-closed class containing zero is unchanged by taking finite flags. -/
lemma hasFiniteFlag_eq_self (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderExtensions] :
    P.hasFiniteFlag = P := by
  have : P.IsClosedUnderIsomorphisms := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  exact le_antisymm (hasFiniteFlag_le le_rfl) P.le_hasFiniteFlag

/-- A flag by objects filtered by `P` can be refined to a flag by `P`. -/
@[simp]
lemma hasFiniteFlag_hasFiniteFlag (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.hasFiniteFlag.hasFiniteFlag = P.hasFiniteFlag :=
  P.hasFiniteFlag.hasFiniteFlag_eq_self

end CategoryTheory.ObjectProperty
