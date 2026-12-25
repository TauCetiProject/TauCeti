/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.Order.RelSeries
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.ObjectProperty.ArrowIso
import TauCeti.Order.LTSeries

/-!
# Strict subobjects and finite length relative to a property of objects

Let `P` be a property of objects of an abelian category. A subobject `A` of an object `X` is
*strict* for `P` when both `A` and the quotient `X / A` have the property `P`. For `P` closed under
isomorphisms the strict subobjects of `X` are the ones given by the short exact sequences
`0 ⟶ A ⟶ X ⟶ B ⟶ 0` with `A` and `B` in `P`
(`CategoryTheory.ObjectProperty.mk_f_mem_strictSubobjects_iff`). When `P` is closed under
extensions they are the admissible subobjects of the exact category `P`, and when `P` is an interval
subcategory `P((a, b))` of a slicing, inside a heart containing it, they are the strict subobjects
of the quasi-abelian category `P((a, b))` (Bridgeland, §4).

The object `X` has *finite length* relative to `P` when its strict subobjects, ordered as
subobjects of `X`, satisfy both chain conditions. For the property satisfied by every object this
says that `X` is Artinian and Noetherian
(`CategoryTheory.ObjectProperty.strictFiniteLength_top`). Finite length relative to `P` implies
finite length relative to every smaller property.

A function on the objects which is additive on the short exact sequences in `P`, nonnegative on `P`
and at least `c` on the nonzero objects of `P` bounds the lengths of the chains of strict subobjects
of an object `X` of `P`, provided that the quotients `B / A` of strict subobjects `A ≤ B` of `X` are
in `P` (`CategoryTheory.ObjectProperty.IsAdditiveOn.length_nsmul_le`).

## Main definitions

* `CategoryTheory.ObjectProperty.strictSubobjects P X`: the subobjects `A` of `X` with `A` and
  `X / A` in `P`.
* `CategoryTheory.ObjectProperty.strictFiniteLength P`: the objects whose strict subobjects for `P`
  satisfy both chain conditions.

## Main results

* `CategoryTheory.ObjectProperty.mk_f_mem_strictSubobjects_iff`: strict subobjects through short
  exact sequences.
* `CategoryTheory.ObjectProperty.strictFiniteLength_antitone`: finite length relative to `P` passes
  to smaller properties.
* `CategoryTheory.ObjectProperty.strictFiniteLength_top`: for the property satisfied by every
  object, finite length is the conjunction of Mathlib's Artinian and Noetherian conditions.
* `CategoryTheory.ObjectProperty.strictFiniteLength_of_forall_length_le`: an object whose chains of
  strict subobjects have bounded length has finite length.
* `CategoryTheory.ObjectProperty.strictFiniteLength_of_not_prop`: for `P` closed under extensions,
  the condition is empty for the objects outside `P`.
* `CategoryTheory.ObjectProperty.IsAdditiveOn.length_nsmul_le`: the bound on the lengths of chains
  of strict subobjects by an additive function.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007), §4,
  for strict subobjects and finite length in quasi-abelian categories.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

section HasCokernels

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCokernels C] (P : ObjectProperty C)
  {X Y : C}

/-- The strict subobjects of `X` for a property of objects `P`: the subobjects `A` of `X` such that
`A` and the quotient `X / A` have the property `P`. -/
def strictSubobjects (X : C) : Set (Subobject X) :=
  {A | P (A : C) ∧ P (cokernel A.arrow)}

/-- The set of strict subobjects of `X` for `P`. -/
lemma strictSubobjects_def (X : C) :
    P.strictSubobjects X = {A : Subobject X | P (A : C) ∧ P (cokernel A.arrow)} :=
  (rfl)

/-- A subobject `A` of `X` is strict for `P` exactly when `A` and `X / A` have the property `P`. -/
@[simp]
lemma mem_strictSubobjects_iff {A : Subobject X} :
    A ∈ P.strictSubobjects X ↔ P (A : C) ∧ P (cokernel A.arrow) :=
  Iff.rfl

/-- A subobject which is strict for `P` is strict for every larger property. -/
lemma strictSubobjects_monotone (X : C) :
    Monotone fun P : ObjectProperty C ↦ P.strictSubobjects X :=
  fun _ _ h _ hA ↦ ⟨h _ hA.1, h _ hA.2⟩

/-- For `P` closed under isomorphisms, the subobject of `X` given by a monomorphism `f : Y ⟶ X` is
strict exactly when `Y` and the cokernel of `f` have the property `P`. -/
lemma mk_mem_strictSubobjects_iff [P.IsClosedUnderIsomorphisms] (f : Y ⟶ X) [Mono f] :
    Subobject.mk f ∈ P.strictSubobjects X ↔ P Y ∧ P (cokernel f) := by
  have e : Arrow.mk (Subobject.mk f).arrow ≅ Arrow.mk f :=
    Arrow.isoMk (Subobject.underlyingIso f) (Iso.refl X)
  exact P.mem_strictSubobjects_iff.trans <|
    and_congr (P.prop_iff_of_iso (Subobject.underlyingIso f))
      ⟨P.prop_cokernel_of_arrowIso e, P.prop_cokernel_of_arrowIso e.symm⟩

/-- For `P` closed under isomorphisms, the strict subobjects of `Y` are the images of those of `X`
under an isomorphism `X ≅ Y`. -/
lemma map_mem_strictSubobjects_iff [P.IsClosedUnderIsomorphisms] (e : X ≅ Y) {A : Subobject X} :
    (Subobject.map e.hom).obj A ∈ P.strictSubobjects Y ↔ A ∈ P.strictSubobjects X := by
  rw [← Subobject.mk_arrow A, Subobject.map_mk, mk_mem_strictSubobjects_iff,
    mk_mem_strictSubobjects_iff, P.prop_iff_of_iso (cokernelCompIsIso e.hom A.arrow)]

/-- The objects of finite length relative to a property of objects `P`: the objects `X` whose strict
subobjects, the subobjects `A` with `A` and `X / A` in `P`, satisfy the descending and the ascending
chain condition. The property `P` is not required of `X` itself. -/
def strictFiniteLength : ObjectProperty C :=
  fun X ↦ WellFoundedLT (P.strictSubobjects X) ∧ WellFoundedGT (P.strictSubobjects X)

/-- The objects of finite length relative to `P`, as a predicate on the objects. -/
lemma strictFiniteLength_def :
    P.strictFiniteLength =
      fun X ↦ WellFoundedLT (P.strictSubobjects X) ∧ WellFoundedGT (P.strictSubobjects X) :=
  (rfl)

/-- An object `X` has finite length relative to `P` exactly when its strict subobjects satisfy both
chain conditions. -/
lemma strictFiniteLength_iff :
    P.strictFiniteLength X ↔
      WellFoundedLT (P.strictSubobjects X) ∧ WellFoundedGT (P.strictSubobjects X) :=
  Iff.rfl

/-- Finite length relative to `P` implies finite length relative to every smaller property. -/
theorem strictFiniteLength_antitone :
    Antitone (strictFiniteLength : ObjectProperty C → ObjectProperty C) := by
  intro P Q h X ⟨_, _⟩
  have hf : StrictMono (Set.inclusion (strictSubobjects_monotone X h)) := fun _ _ hab ↦ hab
  exact ⟨hf.wellFoundedLT, hf.wellFoundedGT⟩

/-- For `P` closed under isomorphisms, finite length relative to `P` is invariant under
isomorphisms. -/
instance [P.IsClosedUnderIsomorphisms] : P.strictFiniteLength.IsClosedUnderIsomorphisms where
  of_iso {X Y} e := by
    rintro ⟨_, _⟩
    let f (A : P.strictSubobjects Y) : P.strictSubobjects X :=
      ⟨(Subobject.map e.symm.hom).obj A, (P.map_mem_strictSubobjects_iff e.symm).2 A.property⟩
    have hf : StrictMono f := fun _ _ hab ↦ (Subobject.mapIsoToOrderIso e.symm).strictMono hab
    exact ⟨hf.wellFoundedLT, hf.wellFoundedGT⟩

/-- Every subobject is strict for the property satisfied by every object, so finite length relative
to this property says that the object is Artinian and Noetherian. -/
@[simp]
theorem strictFiniteLength_top :
    (⊤ : ObjectProperty C).strictFiniteLength = isArtinianObject ⊓ isNoetherianObject := by
  ext X
  let e : (⊤ : ObjectProperty C).strictSubobjects X ≃o Subobject X :=
    (Set.orderIsoOfEq _ _ (Set.eq_univ_of_forall fun _ ↦ by simp)).trans OrderIso.Set.univ
  constructor
  · rintro ⟨_, _⟩
    exact ⟨e.symm.strictMono.wellFoundedLT, e.symm.strictMono.wellFoundedGT⟩
  · rintro ⟨h, h'⟩
    have : WellFoundedLT (Subobject X) := h
    have : WellFoundedGT (Subobject X) := h'
    exact ⟨e.strictMono.wellFoundedLT, e.strictMono.wellFoundedGT⟩

variable {P} in
/-- An object whose chains of strict subobjects have length at most `n` has finite length relative
to `P`. -/
theorem strictFiniteLength_of_forall_length_le {n : ℕ}
    (h : ∀ p : LTSeries (P.strictSubobjects X), p.length ≤ n) : P.strictFiniteLength X := by
  rw [strictFiniteLength_iff]
  cases isEmpty_or_nonempty (P.strictSubobjects X)
  · exact ⟨wellFounded_of_isEmpty _, wellFounded_of_isEmpty _⟩
  · have : FiniteDimensionalOrder (P.strictSubobjects X) :=
      not_infiniteDimensionalOrder_iff.1 fun _ ↦
        absurd (h (LTSeries.withLength _ (n + 1))) (by simp)
    exact ⟨FiniteDimensionalOrder.wellFoundedLT _, FiniteDimensionalOrder.wellFoundedGT _⟩

end HasCokernels

section Balanced

variable {C : Type*} [Category* C] [Preadditive C] [HasCokernels C] [Balanced C]
  (P : ObjectProperty C)

/-- For `P` closed under isomorphisms, the subobject of `X` given by a short exact sequence
`0 ⟶ A ⟶ X ⟶ B ⟶ 0` is strict exactly when `A` and `B` have the property `P`. -/
lemma mk_f_mem_strictSubobjects_iff [P.IsClosedUnderIsomorphisms] {S : ShortComplex C}
    (hS : S.ShortExact) :
    @Subobject.mk _ _ _ _ S.f hS.mono_f ∈ P.strictSubobjects S.X₂ ↔ P S.X₁ ∧ P S.X₃ := by
  have := hS.mono_f
  -- The points of the two cokernel coforks are `cokernel S.f` and `S.X₃` (`Cofork.ofπ_pt`).
  exact (P.mk_mem_strictSubobjects_iff S.f).trans <| and_congr_right' <| P.prop_iff_of_iso <|
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel

end Balanced

variable {C : Type*} [Category* C] [Abelian C] {P : ObjectProperty C} {X : C}

/-- For `P` closed under extensions, an object with a strict subobject has the property `P`. -/
lemma prop_of_mem_strictSubobjects [P.IsClosedUnderExtensions] {A : Subobject X}
    (hA : A ∈ P.strictSubobjects X) : P X :=
  P.prop_X₂_of_shortExact (cokernelSequence_shortExact A.arrow) hA.1 hA.2

/-- For `P` closed under extensions, an object which does not have the property `P` has no strict
subobjects, so it has finite length relative to `P`. -/
lemma strictFiniteLength_of_not_prop [P.IsClosedUnderExtensions] (hX : ¬ P X) :
    P.strictFiniteLength X :=
  strictFiniteLength_of_forall_length_le (n := 0) fun p ↦
    absurd (prop_of_mem_strictSubobjects p.head.property) hX

/-- **An additive function bounds the lengths of chains of strict subobjects.** Let `r` be additive
on the short exact sequences with terms in `P`, nonnegative on `P` and at least `c` on the nonzero
objects of `P`. Let `X` be an object of `P` such that the quotient `B / A` is in `P` for all strict
subobjects `A ≤ B` of `X`. Then a strictly increasing chain `A₀ < ⋯ < Aₙ` of strict subobjects of
`X` satisfies `n • c ≤ r X`. -/
theorem IsAdditiveOn.length_nsmul_le {G : Type*} [AddCommGroup G] [Preorder G] [AddLeftMono G]
    {r : C → G} (hr : P.IsAdditiveOn r) {c : G} (h₀ : ∀ Y, P Y → 0 ≤ r Y)
    (hc : ∀ Y, P Y → ¬ IsZero Y → c ≤ r Y) (hX : P X)
    (hP : ∀ ⦃A B : Subobject X⦄ (h : A ≤ B), A ∈ P.strictSubobjects X →
      B ∈ P.strictSubobjects X → P (cokernel (Subobject.ofLE A B h)))
    (p : LTSeries (P.strictSubobjects X)) : p.length • c ≤ r X := by
  have step ⦃A B : P.strictSubobjects X⦄ (h : A < B) : r (A.val : C) + c ≤ r (B.val : C) := by
    have hle : A.val ≤ B.val := h.le
    have hQ := hP hle A.property B.property
    have hne : ¬ IsZero (cokernel (Subobject.ofLE A.val B.val hle)) := fun hz ↦ h.ne <|
      Subtype.ext <| (SubquotientPresentation.quotient A.val B.val hle).isZero_iff_B_eq_Z.1 hz
    have hB : r (B.val : C) = r (A.val : C) + r (cokernel (Subobject.ofLE A.val B.val hle)) :=
      hr.map_shortExact (cokernelSequence_shortExact (Subobject.ofLE A.val B.val hle))
        A.property.1 B.property.1 hQ
    exact (add_le_add_right (hc _ hQ hne) _).trans_eq hB.symm
  have hlast : r X = r (p.last.val : C) + r (cokernel p.last.val.arrow) :=
    hr.map_shortExact (cokernelSequence_shortExact p.last.val.arrow) p.last.property.1 hX
      p.last.property.2
  calc p.length • c ≤ r (p.head.val : C) + p.length • c :=
        le_add_of_nonneg_left (h₀ _ p.head.property.1)
    _ ≤ r (p.last.val : C) := p.apply_head_add_length_nsmul_le step
    _ ≤ r X := (le_add_of_nonneg_right (h₀ _ p.last.property.2)).trans_eq hlast.symm

end CategoryTheory.ObjectProperty
