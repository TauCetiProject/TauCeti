/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.JordanHolder
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.Abelian.Subobject.Modular
public import TauCeti.CategoryTheory.Subobject.Length
public import TauCeti.CategoryTheory.Subobject.Simple
import Mathlib.Order.OrderIsoNat
import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
import TauCeti.CategoryTheory.Abelian.Subobject.SecondIsomorphism
import TauCeti.Order.ModularLattice.Basic

/-!
# The Jordan–Hölder theorem for subobjects

In an abelian category the subobjects of an object `X` form a modular lattice
(`CategoryTheory.Subobject.isModularLattice`), so Mathlib's Jordan–Hölder lattice structure of a
modular lattice applies to `Subobject X`: a `CompositionSeries (Subobject X)` is a chain of
subobjects in which each covers the previous one. Its factor at an index `i` is the cokernel of
the inclusion of `s i.castSucc` into `s i.succ`, and it is a simple object.

The relation `JordanHolderLattice.Iso` on pairs of subobjects is the equivalence relation generated
by relating `(x, x ⊔ y)` to `(x ⊓ y, y)` whenever `x ⋖ x ⊔ y`. The second isomorphism theorem
(`CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup`) identifies the quotients of such
pairs, so related pairs have isomorphic quotients. This turns the Jordan–Hölder theorem of the
lattice, `CompositionSeries.jordan_holder`, into a statement about the factors.

An object that is both Noetherian and Artinian has a composition series from `⊥` to `⊤`, and any
two composition series with the same ends have the same factors, up to a permutation and
isomorphism. So the number of factors isomorphic to a given object `S` is the same for every
composition series of `X` from `⊥` to `⊤`: this is the multiplicity `[X : S]` of `S` in `X`. It
depends on `X` and `S` only up to isomorphism, and for simple objects `X` and `S` it is `1` when
they are isomorphic and `0` otherwise. The length of such a series is the length
`CategoryTheory.length X` of the object.

## Main definitions

* `CategoryTheory.Subobject.IsCompositionFactorAt s i S`: the factor of the composition series
  `s` at the index `i` is isomorphic to `S`.
* `CategoryTheory.Subobject.compositionMultiplicity s S`: the number of factors of `s` that are
  isomorphic to `S`.
* `CategoryTheory.jordanHolderMultiplicity X S`: the multiplicity `[X : S]` of `S` in a Noetherian
  and Artinian object `X`.

## Main results

* `JordanHolderLattice.Iso.nonempty_cokernel_iso_cokernel`: two pairs of subobjects related by
  `JordanHolderLattice.Iso` have isomorphic quotients.
* `CategoryTheory.Subobject.simple_cokernel_step`: the factors of a composition series are simple.
* `CategoryTheory.Subobject.jordan_holder`: **the Jordan–Hölder theorem**: two composition series
  with the same first and last terms have the same length, and their factors correspond
  bijectively up to isomorphism.
* `CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`: a Noetherian
  and Artinian object has a composition series from `⊥` to `⊤`.
* `CategoryTheory.length_compositionSeries`: a composition series of `X` from `⊥` to `⊤` has the
  length of `X`.
* `CategoryTheory.length_ne_top_of_isNoetherianObject_isArtinianObject` and
  `CategoryTheory.length_ne_top_iff_isNoetherianObject_and_isArtinianObject`: an object has finite
  length if and only if it is both Noetherian and Artinian.
* `CategoryTheory.Subobject.compositionMultiplicity_eq_sum_ite`: the number of factors isomorphic to
  `S` as a sum of indicators over the steps of the series.
* `CategoryTheory.Subobject.compositionMultiplicity_eq_of_head_eq_of_last_eq`: two composition
  series with the same first and last terms count every object the same number of times, and
  `CategoryTheory.Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity`: every composition
  series from `⊥` to `⊤` computes the multiplicity.
* `CategoryTheory.Iso.jordanHolderMultiplicity_eq` and
  `CategoryTheory.jordanHolderMultiplicity_congr`: the multiplicity `[X : S]` depends on `X` and on
  `S` only up to isomorphism.
* `CategoryTheory.jordanHolderMultiplicity_eq_one_of_simple_of_iso` and
  `CategoryTheory.jordanHolderMultiplicity_eq_zero_of_simple_of_isEmpty_iso`: for a simple object
  `X`, the multiplicity `[X : S]` is `1` when `S` is isomorphic to `X`, and `0` when it is not. A
  simple object is Noetherian and Artinian by instance
  (`CategoryTheory.isNoetherianObject_of_simple`, `CategoryTheory.isArtinianObject_of_simple`).

## Implementation notes

The factor at `i` is written out as `cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) _)`, the
form in which `JordanHolderLattice.Iso.nonempty_cokernel_iso_cokernel` compares the factors of two
series, rather than wrapped in a definition of its own. `IsCompositionFactorAt` is introduced and
eliminated by `CategoryTheory.Subobject.isCompositionFactorAt_iff`. Multiplicities are counted with
`Nat.card`, as for modules (`TauCeti.jordanHolderMultiplicity`), so that no decidability of
isomorphism is needed. The comparison with that multiplicity is
`ModuleCat.jordanHolderMultiplicity_eq`.

## References

* [Stacks, Tag 0FCK](https://stacks.math.columbia.edu/tag/0FCK)
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

namespace Subobject

/-- **Pairs related by `JordanHolderLattice.Iso` have isomorphic quotients.** For the Jordan–Hölder
lattice structure of the modular lattice `Subobject X`, if `p` and `q` are related by
`JordanHolderLattice.Iso`, with `p.1 ≤ p.2` and `q.1 ≤ q.2`, then the quotients `p.2 / p.1` and
`q.2 / q.1` are isomorphic. -/
theorem _root_.JordanHolderLattice.Iso.nonempty_cokernel_iso_cokernel
    {p q : Subobject X × Subobject X} (h : JordanHolderLattice.Iso p q) (hp : p.1 ≤ p.2)
    (hq : q.1 ≤ q.2) : Nonempty (cokernel (ofLE p.1 p.2 hp) ≅ cokernel (ofLE q.1 q.2 hq)) := by
  -- Unlike isomorphism of quotients, which only makes sense for ordered pairs, equality or
  -- isomorphism of quotients is an equivalence relation on all pairs.
  obtain rfl | ⟨_, _, e⟩ := h.rel (fun p q ↦ p = q ∨ ∃ (hp : p.1 ≤ p.2) (hq : q.1 ≤ q.2),
      Nonempty (cokernel (ofLE p.1 p.2 hp) ≅ cokernel (ofLE q.1 q.2 hq))) (Or.inl rfl)
    (by rintro p q (rfl | ⟨hp, hq, ⟨e⟩⟩); exacts [Or.inl rfl, Or.inr ⟨hq, hp, ⟨e.symm⟩⟩])
    (by
      rintro p q r (rfl | ⟨hp, hq, ⟨e⟩⟩) (rfl | ⟨_, hr, ⟨e'⟩⟩)
      exacts [Or.inl rfl, Or.inr ⟨_, hr, ⟨e'⟩⟩, Or.inr ⟨hp, hq, ⟨e⟩⟩, Or.inr ⟨hp, hr, ⟨e ≪≫ e'⟩⟩])
    (fun {x y} _ ↦ by
      rw [sup_comm x y, inf_comm x y]
      exact Or.inr ⟨le_sup_right, _root_.inf_le_left,
        ⟨(cokernelOfLEInfIsoCokernelOfLESup y x).symm⟩⟩)
  exacts [⟨Iso.refl _⟩, e]

/-- **The factors of a composition series of subobjects are simple**: for every index `i` of a
composition series `s`, the cokernel of the inclusion of `s i.castSucc` into `s i.succ` is a simple
object. -/
instance simple_cokernel_step (s : CompositionSeries (Subobject X)) (i : Fin s.length) :
    Simple (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le)) :=
  -- In the Jordan–Hölder lattice of a modular lattice, `IsMaximal` is `⋖` by definition.
  (covBy_iff_simple_cokernel _).1 (s.step i)

/-- **The Jordan–Hölder theorem for subobjects.** Two composition series of subobjects of `X` with
the same first and last terms have the same length, and there is a bijection between their steps
matching each factor of the first series with an isomorphic factor of the second. -/
theorem jordan_holder (s t : CompositionSeries (Subobject X)) (hb : s.head = t.head)
    (ht : s.last = t.last) :
    ∃ e : Fin s.length ≃ Fin t.length, ∀ i,
      Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅
        cokernel (ofLE (t (e i).castSucc) (t (e i).succ) (t.step (e i)).le)) :=
  have ⟨e, he⟩ := CompositionSeries.jordan_holder s t hb ht
  ⟨e, fun i ↦ (he i).nonempty_cokernel_iso_cokernel _ _⟩

end Subobject

variable (X) in
/-- **A Noetherian and Artinian object has a composition series**: a chain of subobjects from `⊥`
to `⊤` in which each covers the previous one. -/
theorem exists_compositionSeries_of_isNoetherianObject_isArtinianObject [IsNoetherianObject X]
    [IsArtinianObject X] : ∃ s : CompositionSeries (Subobject X), s.head = ⊥ ∧ s.last = ⊤ := by
  obtain ⟨f, f0, n, hn⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject X)
  -- In the Jordan–Hölder lattice of a modular lattice, `IsMaximal` is `⋖` by definition.
  refine ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.isLt⟩, ?_, ?_⟩
  · rw [← RelSeries.apply_zero]
    simpa using f0.eq_bot
  · rw [← RelSeries.apply_last]
    simpa using hn.1.eq_top

/-- **A composition series of `X` from `⊥` to `⊤` has the length of `X`.** -/
theorem length_compositionSeries (s : CompositionSeries (Subobject X)) (hb : s.head = ⊥)
    (ht : s.last = ⊤) : (s.length : ℕ∞) = length X := by
  rw [← WithBot.coe_inj, coe_length, Order.krullDim_eq_length_of_covBy s hb ht, WithBot.coe_natCast]

/-- Every Noetherian and Artinian object in an abelian category has finite length. -/
theorem length_ne_top_of_isNoetherianObject_isArtinianObject
    [IsNoetherianObject X] [IsArtinianObject X] : length X ≠ ⊤ := by
  obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  rw [← length_compositionSeries s hb ht]
  exact ENat.natCast_ne_top _

/-- In an abelian category, an object has finite length if and only if it is both Noetherian
and Artinian. -/
theorem length_ne_top_iff_isNoetherianObject_and_isArtinianObject :
    length X ≠ ⊤ ↔ IsNoetherianObject X ∧ IsArtinianObject X :=
  ⟨fun h ↦ ⟨isNoetherianObject_of_length_ne_top h, isArtinianObject_of_length_ne_top h⟩,
    fun ⟨_, _⟩ ↦ length_ne_top_of_isNoetherianObject_isArtinianObject⟩

namespace Subobject

/-! ### The factors of a composition series -/

/-- The factor of the composition series `s` at the index `i` is isomorphic to `S`: the cokernel
of the inclusion of `s i.castSucc` into `s i.succ` is isomorphic to `S`. -/
def IsCompositionFactorAt (s : CompositionSeries (Subobject X)) (i : Fin s.length) (S : C) :
    Prop :=
  Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S)

variable {s : CompositionSeries (Subobject X)} {i : Fin s.length} {S T : C}

/-- The defining property of `CategoryTheory.Subobject.IsCompositionFactorAt`: the factor at the
index is isomorphic to the given object. This introduces and eliminates the predicate. -/
theorem isCompositionFactorAt_iff :
    IsCompositionFactorAt s i S ↔
      Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S) :=
  (Iff.rfl)

/-- The factor of a composition series at an index, computed from any two subobjects equal to the
terms of the series there. -/
theorem isCompositionFactorAt_iff_of_eq {A B : Subobject X} (hA : s i.castSucc = A)
    (hB : s i.succ = B) (h : A ≤ B) :
    IsCompositionFactorAt s i S ↔ Nonempty (cokernel (ofLE A B h) ≅ S) := by
  subst hA hB
  exact isCompositionFactorAt_iff

/-- Being a factor at a given index only depends on the isomorphism class of the object. -/
theorem IsCompositionFactorAt.congr (h : IsCompositionFactorAt s i S) (e : S ≅ T) :
    IsCompositionFactorAt s i T :=
  isCompositionFactorAt_iff.2 ((isCompositionFactorAt_iff.1 h).map (· ≪≫ e))

/-- Being a factor at a given index only depends on the isomorphism class of the object. -/
theorem isCompositionFactorAt_congr (e : S ≅ T) :
    IsCompositionFactorAt s i S ↔ IsCompositionFactorAt s i T :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- An object isomorphic to a factor of a composition series is simple. -/
@[grind →]
theorem IsCompositionFactorAt.simple (h : IsCompositionFactorAt s i S) : Simple S :=
  have ⟨e⟩ := isCompositionFactorAt_iff.1 h
  Simple.of_iso e.symm

/-! ### The multiplicity along a composition series -/

variable (s S) in
/-- The number of indices at which the composition series `s` has a factor isomorphic to `S`. -/
noncomputable def compositionMultiplicity : ℕ :=
  Nat.card {i : Fin s.length // IsCompositionFactorAt s i S}

variable (s S) in
/-- The defining formula for `CategoryTheory.Subobject.compositionMultiplicity`. -/
theorem compositionMultiplicity_def :
    compositionMultiplicity s S = Nat.card {i : Fin s.length // IsCompositionFactorAt s i S} :=
  (rfl)

variable (s S) in
/-- The multiplicity along a composition series as a sum of indicators over its steps. -/
theorem compositionMultiplicity_eq_sum_ite [∀ i, Decidable (IsCompositionFactorAt s i S)] :
    compositionMultiplicity s S =
      ∑ i : Fin s.length, if IsCompositionFactorAt s i S then 1 else 0 := by
  rw [compositionMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]

/-- Two composition series, possibly of different objects, count `S` and `T` the same number of
times when a bijection between their indices matches the indices at which `S` is a factor of the
first with those at which `T` is a factor of the second. -/
theorem compositionMultiplicity_eq_of_equiv {Y : C} {t : CompositionSeries (Subobject Y)}
    (e : Fin s.length ≃ Fin t.length)
    (he : ∀ i, IsCompositionFactorAt s i S ↔ IsCompositionFactorAt t (e i) T) :
    compositionMultiplicity s S = compositionMultiplicity t T := by
  rw [compositionMultiplicity_def, compositionMultiplicity_def]
  exact Nat.card_congr (e.subtypeEquiv he)

variable (s) in
/-- The multiplicity along a composition series depends on `S` only through its isomorphism
class. -/
theorem compositionMultiplicity_congr (e : S ≅ T) :
    compositionMultiplicity s S = compositionMultiplicity s T :=
  compositionMultiplicity_eq_of_equiv (.refl _) fun _ ↦ isCompositionFactorAt_congr e

/-- `S` occurs in `s`, that is the multiplicity is nonzero, exactly when some index of `s` carries
a factor isomorphic to `S`. -/
theorem compositionMultiplicity_ne_zero_iff :
    compositionMultiplicity s S ≠ 0 ↔ ∃ i, IsCompositionFactorAt s i S := by
  rw [compositionMultiplicity_def, Nat.card_ne_zero, nonempty_subtype, and_iff_left_iff_imp]
  exact fun _ ↦ inferInstance

variable (S) in
/-- A composition series with a single term, that is, of length zero, has no factors. -/
theorem compositionMultiplicity_eq_zero_of_length_eq_zero (hs : s.length = 0) :
    compositionMultiplicity s S = 0 := by
  by_contra h
  obtain ⟨i, -⟩ := compositionMultiplicity_ne_zero_iff.1 h
  exact (hs ▸ i).elim0

/-- Only simple objects occur as factors, so every other object has multiplicity zero. -/
theorem compositionMultiplicity_eq_zero_of_not_simple (hS : ¬ Simple S) :
    compositionMultiplicity s S = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := compositionMultiplicity_ne_zero_iff.1 h
  exact hS hi.simple

/-- Equivalent composition series count every object the same number of times. -/
theorem compositionMultiplicity_eq_of_equivalent {t : CompositionSeries (Subobject X)}
    (h : s.Equivalent t) (S : C) : compositionMultiplicity s S = compositionMultiplicity t S := by
  obtain ⟨e, he⟩ := h
  refine compositionMultiplicity_eq_of_equiv e fun i ↦ ?_
  obtain ⟨f⟩ := (he i).nonempty_cokernel_iso_cokernel (s.step i).le (t.step (e i)).le
  rw [isCompositionFactorAt_iff, isCompositionFactorAt_iff]
  exact ⟨.map (f.symm ≪≫ ·), .map (f ≪≫ ·)⟩

/-- **The multiplicity is a Jordan–Hölder invariant.** Two composition series of subobjects with
the same first and last terms count every object the same number of times. -/
theorem compositionMultiplicity_eq_of_head_eq_of_last_eq {t : CompositionSeries (Subobject X)}
    (hb : s.head = t.head) (ht : s.last = t.last) (S : C) :
    compositionMultiplicity s S = compositionMultiplicity t S :=
  compositionMultiplicity_eq_of_equivalent (CompositionSeries.jordan_holder s t hb ht) S

/-! ### Simple objects -/

section Simple

variable [Simple X]

/-- **Every factor of a composition series of a simple object is the object itself.** -/
theorem isCompositionFactorAt_iff_of_simple :
    IsCompositionFactorAt s i S ↔ Nonempty (X ≅ S) := by
  -- The subobjects of `X` are `⊥` and `⊥ < ⊤`, so the step at `i` is `⊥ ⋖ ⊤`.
  have hlt := CompositionSeries.lt_succ s i
  let e := (TauCeti.SubquotientPresentation.quotient _ _ hlt.le).isoOfEq (.refl X)
    ((eq_bot_or_eq_top _).resolve_right hlt.ne_top) ((eq_bot_or_eq_top _).resolve_left hlt.ne_bot)
  rw [isCompositionFactorAt_iff]
  exact ⟨.map (e.symm ≪≫ ·), .map (e ≪≫ ·)⟩

/-- A composition series of a simple object from `⊥` to `⊤` has a single step. -/
theorem compositionSeries_length_eq_one_of_simple (hb : s.head = ⊥) (ht : s.last = ⊤) :
    s.length = 1 := by
  exact_mod_cast (length_compositionSeries s hb ht).trans (length_eq_one_iff.2 ‹_›)

/-- **A simple object contains itself once**: a composition series of a simple object `X` from `⊥`
to `⊤` has exactly one factor isomorphic to `S`, for `S` isomorphic to `X`. -/
theorem compositionMultiplicity_eq_one_of_simple_of_iso (hb : s.head = ⊥) (ht : s.last = ⊤)
    (e : X ≅ S) : compositionMultiplicity s S = 1 := by
  rw [compositionMultiplicity_def, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦
    isCompositionFactorAt_iff_of_simple.2 ⟨e⟩), Nat.card_eq_fintype_card, Fintype.card_fin,
    compositionSeries_length_eq_one_of_simple hb ht]

/-- **A simple object contains no other object**: a composition series of a simple object `X` has
no factor isomorphic to `S`, for `S` not isomorphic to `X`. -/
theorem compositionMultiplicity_eq_zero_of_simple_of_isEmpty_iso (he : IsEmpty (X ≅ S)) :
    compositionMultiplicity s S = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := compositionMultiplicity_ne_zero_iff.1 h
  exact he.false (isCompositionFactorAt_iff_of_simple.1 hi).some

end Simple

end Subobject

/-! ### The multiplicity of an object in a Noetherian and Artinian object -/

open Subobject

variable (X) in
/-- **The Jordan–Hölder multiplicity `[X : S]`** of an object `S` in a Noetherian and Artinian
object `X`: the number of factors isomorphic to `S` of a composition series of `X` from `⊥` to
`⊤`. By `CategoryTheory.Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity` every such
series gives this number. -/
noncomputable def jordanHolderMultiplicity [IsNoetherianObject X] [IsArtinianObject X] (S : C) :
    ℕ :=
  compositionMultiplicity (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose
    S

section Multiplicity

variable [IsNoetherianObject X] [IsArtinianObject X] {S T : C}

variable (X S) in
/-- The defining formula for `CategoryTheory.jordanHolderMultiplicity`, through the composition
series chosen by `CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`.
-/
theorem jordanHolderMultiplicity_def :
    jordanHolderMultiplicity X S = compositionMultiplicity
      (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose S :=
  (rfl)

/-- **Every composition series from `⊥` to `⊤` computes the multiplicity.** -/
theorem Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity
    (s : CompositionSeries (Subobject X)) (hb : s.head = ⊥) (ht : s.last = ⊤) (S : C) :
    compositionMultiplicity s S = jordanHolderMultiplicity X S := by
  have h := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose_spec
  rw [jordanHolderMultiplicity_def]
  exact compositionMultiplicity_eq_of_head_eq_of_last_eq (hb.trans h.1.symm) (ht.trans h.2.symm) S

/-- `S` is a composition factor of `X`, that is the multiplicity `[X : S]` is nonzero, exactly
when some index of a composition series of `X` from `⊥` to `⊤` carries a factor isomorphic to
`S`. -/
theorem jordanHolderMultiplicity_ne_zero_iff (s : CompositionSeries (Subobject X))
    (hb : s.head = ⊥) (ht : s.last = ⊤) :
    jordanHolderMultiplicity X S ≠ 0 ↔ ∃ i, IsCompositionFactorAt s i S := by
  rw [← compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht,
    compositionMultiplicity_ne_zero_iff]

variable (X) in
/-- The multiplicity `[X : S]` depends on `S` only through its isomorphism class. -/
theorem jordanHolderMultiplicity_congr (e : S ≅ T) :
    jordanHolderMultiplicity X S = jordanHolderMultiplicity X T := by
  rw [jordanHolderMultiplicity_def, jordanHolderMultiplicity_def]
  exact compositionMultiplicity_congr _ e

variable (X) in
/-- Only simple objects occur as composition factors. -/
theorem jordanHolderMultiplicity_eq_zero_of_not_simple (hS : ¬ Simple S) :
    jordanHolderMultiplicity X S = 0 := by
  rw [jordanHolderMultiplicity_def]
  exact compositionMultiplicity_eq_zero_of_not_simple hS

/-- **The multiplicity `[X : S]` depends on `X` only through its isomorphism class.** -/
theorem Iso.jordanHolderMultiplicity_eq {Y : C} [IsNoetherianObject Y] [IsArtinianObject Y]
    (e : X ≅ Y) (S : C) : jordanHolderMultiplicity X S = jordanHolderMultiplicity Y S := by
  obtain ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  -- `P` presents `X` as the subquotient `⊤ / ⊥` of `Y`, and `t` is the preimage of `s` under it.
  -- In the Jordan–Hölder lattice of a modular lattice, `IsMaximal` is `⋖` by definition.
  let P := (TauCeti.SubquotientPresentation.refl Y).mapIso e.symm
  let t : CompositionSeries (Subobject Y) := s.map ⟨P.preimage, fun {a b} h ↦
    have := (covBy_iff_simple_cokernel (CovBy.le h)).1 h
    (covBy_iff_simple_cokernel (P.preimage_monotone (CovBy.le h))).2
      (Simple.of_iso (P.subquotient a b (CovBy.le h)).iso)⟩
  rw [← compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht,
    ← compositionMultiplicity_eq_jordanHolderMultiplicity t (by simp [t, hb, P])
      (by simp [t, ht, P])]
  refine compositionMultiplicity_eq_of_equiv (finCongr (RelSeries.map_length _ _).symm) fun i ↦ ?_
  -- The terms of `t` are the preimages of the terms of `s`, so `Q` presents the factor at `i`.
  let Q := P.subquotient _ _ (s.step i).le
  refine isCompositionFactorAt_iff.trans (.trans ?_ (isCompositionFactorAt_iff_of_eq
    ((RelSeries.map_apply _ _ _).trans (P.subquotient_B _ _ _).symm)
    ((RelSeries.map_apply _ _ _).trans (P.subquotient_Z _ _ _).symm) Q.le).symm)
  exact ⟨.map (Q.iso ≪≫ ·), .map (Q.iso.symm ≪≫ ·)⟩

end Multiplicity

section Simple

variable {S : C} [Simple X]

/-- **A simple object contains itself once**: `[X : S] = 1` for `X` simple and `S` isomorphic
to `X`. -/
theorem jordanHolderMultiplicity_eq_one_of_simple_of_iso (e : X ≅ S) :
    jordanHolderMultiplicity X S = 1 :=
  have ⟨s, hb, ht⟩ := exists_compositionSeries_of_isNoetherianObject_isArtinianObject X
  (compositionMultiplicity_eq_jordanHolderMultiplicity s hb ht S).symm.trans
    (compositionMultiplicity_eq_one_of_simple_of_iso hb ht e)

/-- **A simple object contains no other object**: `[X : S] = 0` for `X` simple and `S` not
isomorphic to `X`. -/
theorem jordanHolderMultiplicity_eq_zero_of_simple_of_isEmpty_iso (he : IsEmpty (X ≅ S)) :
    jordanHolderMultiplicity X S = 0 := by
  rw [jordanHolderMultiplicity_def]
  exact compositionMultiplicity_eq_zero_of_simple_of_isEmpty_iso he

end Simple

end CategoryTheory
