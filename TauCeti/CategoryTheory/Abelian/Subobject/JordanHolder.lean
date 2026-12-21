/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
public import TauCeti.CategoryTheory.Abelian.Subobject.SecondIsomorphism
import Mathlib.Order.OrderIsoNat

/-!
# The Jordan–Hölder theorem for subobjects

In an abelian category the subobjects of an object `X` form a modular lattice
(`CategoryTheory.Subobject.isModularLattice`), so Mathlib's Jordan–Hölder lattice structure of a
modular lattice applies to `Subobject X`: a `CompositionSeries (Subobject X)` is a chain of
subobjects in which each covers the previous one. Its factor at an index `i` is the cokernel of
the inclusion of `s i.castSucc` into `s i.succ`, and it is a simple object.

An object that is both Noetherian and Artinian has a composition series from `⊥` to `⊤`, and any
two composition series with the same ends have the same factors, up to a permutation and
isomorphism. So the number of factors isomorphic to a given object `S` is the same for every
composition series of `X` from `⊥` to `⊤`: this is the multiplicity `[X : S]` of `S` in `X`.

## Main definitions

* `CategoryTheory.Subobject.IsCompositionFactorAt s i S`: the factor of the composition series
  `s` at the index `i` is isomorphic to `S`.
* `CategoryTheory.Subobject.compositionMultiplicity s S`: the number of factors of `s` that are
  isomorphic to `S`.
* `CategoryTheory.jordanHolderMultiplicity X S`: the multiplicity `[X : S]` of `S` in a Noetherian
  and Artinian object `X`.

## Main results

* `CategoryTheory.Subobject.simple_cokernel_step`: the factors of a composition series are simple.
* `CategoryTheory.Subobject.jordan_holder`: **the Jordan–Hölder theorem**: two composition series
  with the same first and last terms have the same length, and their factors correspond
  bijectively up to isomorphism.
* `CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`: a Noetherian
  and Artinian object has a composition series from `⊥` to `⊤`.
* `CategoryTheory.Subobject.compositionMultiplicity_eq_of_head_eq_of_last_eq`: two composition
  series with the same first and last terms count every object the same number of times, and
  `CategoryTheory.Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity`: every composition
  series from `⊥` to `⊤` computes the multiplicity.
* `CategoryTheory.Subobject.isCompositionFactorAt_iff_of_simple` and
  `CategoryTheory.Subobject.length_eq_one_of_simple`: every factor of a composition series of a
  simple object is that object, and a composition series from `⊥` to `⊤` has length one.
* `CategoryTheory.Subobject.compositionMultiplicity_eq_one_of_simple` and
  `CategoryTheory.Subobject.compositionMultiplicity_eq_zero_of_simple`: a composition series of a
  simple object from `⊥` to `⊤` counts the object itself once, and any composition series of it
  counts an object not isomorphic to it not at all.

## Implementation notes

The factor at `i` is written out as `cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) _)`, the
form in which `JordanHolderLattice.Iso.nonempty_cokernel_iso_cokernel` compares the factors of two
series, rather than wrapped in a definition of its own; `IsCompositionFactorAt` is an `abbrev` for
the `Nonempty` of an isomorphism out of it, so that `⟨e⟩` proves it. Multiplicities are counted
with `Nat.card`,
as for modules (`TauCeti.jordanHolderMultiplicity`), so that no decidability of isomorphism is
needed. The comparison with that multiplicity is `ModuleCat.jordanHolderMultiplicity_eq`.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. (2) 166 (2007),
  317–345, Section 5, where the stable objects of phase `φ` are the simple objects of the abelian
  category of semistable objects of phase `φ`, and the factors of its Jordan–Hölder filtrations.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

namespace Subobject

/-- **The factors of a composition series of subobjects are simple**: for every index `i` of a
composition series `s`, the cokernel of the inclusion of `s i.castSucc` into `s i.succ` is a simple
object. -/
instance simple_cokernel_step (s : CompositionSeries (Subobject X)) (i : Fin s.length) :
    Simple (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le)) :=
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

namespace Subobject

/-! ### The factors of a composition series -/

/-- The factor of the composition series `s` at the index `i` is isomorphic to `S`: the cokernel
of the inclusion of `s i.castSucc` into `s i.succ` is isomorphic to `S`. -/
abbrev IsCompositionFactorAt (s : CompositionSeries (Subobject X)) (i : Fin s.length) (S : C) :
    Prop :=
  Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S)

variable {s : CompositionSeries (Subobject X)} {i : Fin s.length} {S T : C}

/-- The defining property of `CategoryTheory.Subobject.IsCompositionFactorAt`: the factor at the
index is isomorphic to the given object. -/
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
theorem isCompositionFactorAt_congr (e : S ≅ T) :
    IsCompositionFactorAt s i S ↔ IsCompositionFactorAt s i T :=
  ⟨fun ⟨f⟩ ↦ ⟨f ≪≫ e⟩, fun ⟨f⟩ ↦ ⟨f ≪≫ e.symm⟩⟩

/-- An object isomorphic to a factor of a composition series is simple. -/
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

/-- Two composition series count `S` and `T` the same number of times when a bijection between
their indices matches the indices at which `S` is a factor of the first with those at which `T`
is a factor of the second. -/
theorem compositionMultiplicity_eq_of_equiv {t : CompositionSeries (Subobject X)}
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

/-- Only simple objects occur as factors, so every other object has multiplicity zero. -/
theorem compositionMultiplicity_eq_zero_of_not_simple (hS : ¬ Simple S) :
    compositionMultiplicity s S = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := compositionMultiplicity_ne_zero_iff.1 h
  exact hS hi.simple

/-- **The multiplicity is a Jordan–Hölder invariant.** Two composition series of subobjects with
the same first and last terms count every object the same number of times. -/
theorem compositionMultiplicity_eq_of_head_eq_of_last_eq {t : CompositionSeries (Subobject X)}
    (hb : s.head = t.head) (ht : s.last = t.last) (S : C) :
    compositionMultiplicity s S = compositionMultiplicity t S := by
  obtain ⟨e, he⟩ := jordan_holder s t hb ht
  refine compositionMultiplicity_eq_of_equiv e fun i ↦ ?_
  obtain ⟨f⟩ := he i
  exact ⟨fun ⟨g⟩ ↦ ⟨f.symm ≪≫ g⟩, fun ⟨g⟩ ↦ ⟨f ≪≫ g⟩⟩

/-! ### Simple objects -/

section Simple

variable [Simple X]

/-- **Every factor of a composition series of a simple object is the object itself.** -/
theorem isCompositionFactorAt_iff_of_simple :
    IsCompositionFactorAt s i S ↔ Nonempty (X ≅ S) := by
  -- The subobjects of `X` are `⊥` and `⊥ < ⊤`, so the step at `i` is `⊥ ⋖ ⊤`.
  have hlt := (s.step i).lt
  let P := TauCeti.SubquotientPresentation.refl X
  rw [isCompositionFactorAt_iff_of_eq
    (((eq_bot_or_eq_top _).resolve_right hlt.ne_top).trans
      TauCeti.SubquotientPresentation.refl_B.symm)
    (((eq_bot_or_eq_top _).resolve_left hlt.ne_bot).trans
      TauCeti.SubquotientPresentation.refl_Z.symm) P.le]
  exact ⟨fun ⟨f⟩ ↦ ⟨P.iso.symm ≪≫ f⟩, fun ⟨f⟩ ↦ ⟨P.iso ≪≫ f⟩⟩

/-- A composition series of a simple object from `⊥` to `⊤` has a single step. -/
theorem length_eq_one_of_simple (hb : s.head = ⊥) (ht : s.last = ⊤) : s.length = 1 := by
  classical
  have h0 : s.length ≠ 0 := fun h ↦ bot_ne_top (α := Subobject X) <| by
    rw [← hb, ← ht, RelSeries.head, RelSeries.last]
    exact congrArg s (Fin.ext (by simp [h]))
  -- `s` is injective, and a simple object has exactly two subobjects.
  have : Finite (Subobject X) := .of_equiv _ IsSimpleOrder.equivBool.symm
  have h2 := Nat.card_le_card_of_injective s s.injective
  rw [Nat.card_congr (IsSimpleOrder.equivBool (α := Subobject X))] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at h2
  omega

/-- **A simple object contains itself once**: a composition series of a simple object `X` from `⊥`
to `⊤` has exactly one factor isomorphic to `S`, for `S` isomorphic to `X`. -/
theorem compositionMultiplicity_eq_one_of_simple (hb : s.head = ⊥) (ht : s.last = ⊤)
    (e : X ≅ S) : compositionMultiplicity s S = 1 := by
  rw [compositionMultiplicity_def, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦
    isCompositionFactorAt_iff_of_simple.2 ⟨e⟩), Nat.card_eq_fintype_card, Fintype.card_fin,
    length_eq_one_of_simple hb ht]

/-- **A simple object contains no other object**: a composition series of a simple object `X` has
no factor isomorphic to `S`, for `S` not isomorphic to `X`. -/
theorem compositionMultiplicity_eq_zero_of_simple (he : IsEmpty (X ≅ S)) :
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

end CategoryTheory
