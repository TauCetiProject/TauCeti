/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.RingTheory.Valuation.Center.Basic
public import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The places above `N` and infinity

Let `Ω` be a field, `G` a group acting on `Ω` by ring automorphisms (for instance the absolute
Galois group of a number field acting on a fixed algebraic closure) and `N` a natural number. A
finite place of `Ω` is read as a valuation subring `A` of `Ω`.

* A place `A` lies *above `N`* (`TauCeti.GaloisRep.IsAboveLevel N A`) if `N` lies in the maximal
  ideal of `A`, that is `A.valuation N < 1`. This is stable under `G`
  (`TauCeti.GaloisRep.isAboveLevel_smul_iff`), and for `A` centred at an ideal `P` of a ring `B`
  with `Ω` a `B`-algebra it says that `N ∈ P`; for `A` over a prime `w` of `𝓞 K`, that `w`
  divides `N` (`TauCeti.GaloisRep.isAboveLevel_iff_of_isCenteredAt`).
* The *places above `N` and infinity* (`TauCeti.GaloisRep.PlaceAboveLevel Ω N`) are the places
  above `N` together with the infinite places of `Ω`. The group `G` permutes them: it acts on the
  finite ones by translation and on the infinite ones by `w ↦ w ∘ g⁻¹`.

This is the set on which cocycles trivialised at the places above `N` and at infinity carry
their trivialisations.

## Main definitions

* `TauCeti.GaloisRep.IsAboveLevel N A`: the place `A` lies above `N`.
* `TauCeti.GaloisRep.PlaceAboveLevel Ω N`: the places of `Ω` above `N` and infinity, with its
  action of `G`, its two constructors `finite` and `infinite`, and the cases principle
  `TauCeti.GaloisRep.PlaceAboveLevel.recFiniteInfinite`.

## Provenance

`New.PlaceAboveLevel` and its `MulAction` instance in
`grh/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated with Tau Ceti's valuation subrings and
`ValuationSubring.LiesOver` in place of the source's `ClosurePlace`. The source acts on the
infinite places through the automorphisms of `Ω` over `ℚ`; here the action is by `comap` along
`g⁻¹`, which needs no `ℚ`-algebra structure.
-/

public section

open NumberField

open scoped Pointwise

namespace TauCeti.GaloisRep

variable {Ω : Type*} [Field Ω] (N : ℕ)

/-- **Places above `N`.** The place `A` of `Ω` lies above `N` if `N` lies in its maximal ideal. -/
def IsAboveLevel (A : ValuationSubring Ω) : Prop :=
  (N : Ω) ∈ A.nonunits

variable {N}

theorem isAboveLevel_iff {A : ValuationSubring Ω} : IsAboveLevel N A ↔ A.valuation (N : Ω) < 1 :=
  A.mem_nonunits_iff

/-- **Places above `N` are permuted.** A translate of a place lies above `N` exactly when the
place does. -/
@[simp]
theorem isAboveLevel_smul_iff {G : Type*} [Group G] [MulSemiringAction G Ω] (g : G)
    {A : ValuationSubring Ω} : IsAboveLevel N (g • A) ↔ IsAboveLevel N A := by
  -- `g` acts by a ring automorphism, so it fixes the integer `N`
  have hN : g • (N : Ω) = N := map_natCast (MulSemiringAction.toRingHom G Ω g) N
  have h := ValuationSubring.smul_mem_nonunits_pointwise_smul_iff (g := g) (A := A) (x := (N : Ω))
  rwa [hN] at h

/-- **Places above `N` with a given centre.** A place of `Ω` centred at an ideal `P` of a ring `B`
with `Ω` a `B`-algebra lies above `N` exactly when `N ∈ P`; for instance, a place over a prime `w`
of `𝓞 K` (`A.LiesOver w`) lies above `N` exactly when `w` divides `N`. -/
theorem isAboveLevel_iff_of_isCenteredAt {B : Type*} [CommRing B] [Algebra B Ω]
    {A : ValuationSubring Ω} {P : Ideal B} (h : A.IsCenteredAt P) :
    IsAboveLevel N A ↔ (N : B) ∈ P := by
  rw [IsAboveLevel, ← map_natCast (algebraMap B Ω) N]
  exact h.algebraMap_mem_nonunits_iff N

variable (Ω N)

/-- **The places above `N` and infinity**: the places of `Ω` above `N`, together with the
infinite places of `Ω`. -/
@[expose] def PlaceAboveLevel : Type _ :=
  {A : ValuationSubring Ω // IsAboveLevel N A} ⊕ InfinitePlace Ω

namespace PlaceAboveLevel

variable {Ω N}

/-- A finite place above `N`, as a place above `N` and infinity. -/
def finite (A : ValuationSubring Ω) (hA : IsAboveLevel N A) : PlaceAboveLevel Ω N :=
  Sum.inl ⟨A, hA⟩

/-- An infinite place, as a place above `N` and infinity. -/
def infinite (w : InfinitePlace Ω) : PlaceAboveLevel Ω N :=
  Sum.inr w

/-- **Cases on a place above `N` and infinity**: every place above `N` and infinity is
`finite A hA` or `infinite w`. -/
@[elab_as_elim, cases_eliminator]
def recFiniteInfinite {motive : PlaceAboveLevel Ω N → Sort*}
    (finite : ∀ A hA, motive (finite A hA)) (infinite : ∀ w, motive (infinite w)) :
    ∀ x, motive x
  | .inl A => finite A.val A.property
  | .inr w => infinite w

@[simp]
theorem recFiniteInfinite_finite {motive : PlaceAboveLevel Ω N → Sort*}
    (f : ∀ A hA, motive (finite A hA)) (i : ∀ w, motive (infinite w))
    (A : ValuationSubring Ω) (hA : IsAboveLevel N A) :
    recFiniteInfinite f i (finite A hA) = f A hA := by
  -- `finite A hA` is `Sum.inl ⟨A, hA⟩`, on which the eliminator computes
  simp only [recFiniteInfinite, finite]
  -- the remaining goal `f A _ = f A hA` holds by proof irrelevance
  rfl

@[simp]
theorem recFiniteInfinite_infinite {motive : PlaceAboveLevel Ω N → Sort*}
    (f : ∀ A hA, motive (finite A hA)) (i : ∀ w, motive (infinite w)) (w : InfinitePlace Ω) :
    recFiniteInfinite f i (infinite w) = i w := by
  -- `infinite w` is `Sum.inr w`, on which the eliminator computes
  simp only [recFiniteInfinite, infinite]
  -- the remaining goal is `i w = i w` up to unfolding `infinite` in the type of the motive
  rfl

@[simp]
theorem finite_inj {A B : ValuationSubring Ω} {hA : IsAboveLevel N A} {hB : IsAboveLevel N B} :
    finite A hA = finite B hB ↔ A = B :=
  -- `finite` is `Sum.inl` of an element of a subtype
  ⟨fun h ↦ congrArg Subtype.val (Sum.inl_injective h), fun h ↦ by subst h; rfl⟩

theorem infinite_injective :
    Function.Injective (infinite : InfinitePlace Ω → PlaceAboveLevel Ω N) :=
  -- `infinite` is `Sum.inr`
  Sum.inr_injective

@[simp]
theorem infinite_inj {w w' : InfinitePlace Ω} :
    (infinite w : PlaceAboveLevel Ω N) = infinite w' ↔ w = w' :=
  infinite_injective.eq_iff

@[simp]
theorem finite_ne_infinite (A : ValuationSubring Ω) (hA : IsAboveLevel N A)
    (w : InfinitePlace Ω) : finite A hA ≠ infinite w :=
  -- `finite` is `Sum.inl` and `infinite` is `Sum.inr`
  Sum.inl_ne_inr

@[simp]
theorem infinite_ne_finite (A : ValuationSubring Ω) (hA : IsAboveLevel N A)
    (w : InfinitePlace Ω) : infinite w ≠ finite A hA :=
  -- `finite` is `Sum.inl` and `infinite` is `Sum.inr`
  Sum.inr_ne_inl

variable {G : Type*} [Group G] [MulSemiringAction G Ω]

/-- **`G` permutes the places above `N` and infinity**: by translation on the places above `N`,
and by `w ↦ w ∘ g⁻¹` on the infinite places. -/
instance : MulAction G (PlaceAboveLevel Ω N) :=
  -- the infinite places: Mathlib's action of `Gal(Ω/Ω^G)`, pulled back along `G → Gal(Ω/Ω^G)`
  letI : MulAction G (InfinitePlace Ω) :=
    MulAction.compHom _ (MulSemiringAction.toAlgAut G (FixedPoints.subfield G Ω) Ω)
  -- the places above `N`: a sub-`G`-set of the places of `Ω`
  let S : SubMulAction G (ValuationSubring Ω) :=
    { carrier := {A | IsAboveLevel N A}
      smul_mem' := fun g _ hA ↦ (isAboveLevel_smul_iff g).2 hA }
  inferInstanceAs (MulAction G (S ⊕ InfinitePlace Ω))

@[simp]
theorem smul_finite (g : G) (A : ValuationSubring Ω) (hA : IsAboveLevel N A) :
    g • finite A hA = finite (g • A) ((isAboveLevel_smul_iff g).2 hA) :=
  -- by definition, the action is `Sum.map` with translation on the finite places
  (rfl)

@[simp]
theorem smul_infinite (g : G) (w : InfinitePlace Ω) :
    g • (infinite w : PlaceAboveLevel Ω N) =
      infinite (w.comap (MulSemiringAction.toRingHom G Ω g⁻¹)) :=
  -- by definition, the action is `Sum.map` with `comap` of `g⁻¹` on the infinite places
  (rfl)

end PlaceAboveLevel

end TauCeti.GaloisRep
