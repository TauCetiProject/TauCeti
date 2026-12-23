/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.Order.JordanHolder
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.Abelian.Subobject.Modular
import Mathlib.Order.OrderIsoNat

/-!
# Composition series of subobjects in an abelian category

The subobjects of an object `X` of an abelian category form a modular lattice, so a composition
series of `X` is a Mathlib `CompositionSeries (Subobject X)`: a finite chain of subobjects, each
covered by the next. Its factors are the cokernels of the inclusions of consecutive terms. This
file shows that a Noetherian and Artinian object has a composition series from `⊥` to `⊤`, and
defines the number of factors of a composition series that are isomorphic to a given object.

## Main definitions

* `CategoryTheory.Subobject.compositionMultiplicity s S`: the number of factors of the composition
  series `s` that are isomorphic to `S`.

## Main results

* `CategoryTheory.exists_compositionSeries_of_isNoetherianObject_isArtinianObject`: a Noetherian
  and Artinian object has a composition series from `⊥` to `⊤`.
* `CategoryTheory.Subobject.compositionMultiplicity_congr`: the number of factors isomorphic to `S`
  depends on `S` only up to isomorphism.
* `CategoryTheory.Subobject.compositionMultiplicity_eq_sum_ite`: the number of factors isomorphic to
  `S` as a sum of indicators over the steps of the series.

## Implementation notes

Factors are counted with `Nat.card`, as for modules (`TauCeti.compositionMultiplicity`), so that no
decidability of isomorphism is needed.

## References

* [Stacks, Tag 0FCJ](https://stacks.math.columbia.edu/tag/0FCJ), for the existence of composition
  series.
* https://github.com/TauCetiProject/TauCeti/pull/65039 (chris-dare-dev), a proof of the
  Jordan–Hölder theorem for subobjects: the statements and names of
  `exists_compositionSeries_of_isNoetherianObject_isArtinianObject`,
  `Subobject.compositionMultiplicity`, `Subobject.compositionMultiplicity_def` and
  `Subobject.compositionMultiplicity_congr` follow it.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

variable (X) in
/-- **A Noetherian and Artinian object has a composition series**: a chain of subobjects from `⊥`
to `⊤` in which each is covered by the next. -/
theorem exists_compositionSeries_of_isNoetherianObject_isArtinianObject [IsNoetherianObject X]
    [IsArtinianObject X] : ∃ s : CompositionSeries (Subobject X), s.head = ⊥ ∧ s.last = ⊤ := by
  obtain ⟨a, h0, n, hn, h⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject X)
  exact ⟨⟨n, fun i ↦ a i, fun i ↦ h i i.isLt⟩, h0.eq_bot, hn.eq_top⟩

namespace Subobject

/-- The number of factors of the composition series `s` that are isomorphic to `S`, that is, the
number of indices `i` for which the cokernel of the inclusion of `s i.castSucc` into `s i.succ` is
isomorphic to `S`. -/
noncomputable def compositionMultiplicity (s : CompositionSeries (Subobject X)) (S : C) : ℕ :=
  Nat.card {i : Fin s.length //
    Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S)}

/-- The defining formula for `CategoryTheory.Subobject.compositionMultiplicity`. -/
theorem compositionMultiplicity_def (s : CompositionSeries (Subobject X)) (S : C) :
    compositionMultiplicity s S = Nat.card {i : Fin s.length //
      Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S)} :=
  (rfl)

/-- The number of factors isomorphic to `S` as a sum of indicators over the steps of the series. -/
theorem compositionMultiplicity_eq_sum_ite (s : CompositionSeries (Subobject X)) (S : C)
    [∀ i : Fin s.length,
      Decidable (Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S))] :
    compositionMultiplicity s S = ∑ i : Fin s.length,
      if Nonempty (cokernel (ofLE (s i.castSucc) (s i.succ) (s.step i).le) ≅ S) then 1 else 0 := by
  rw [compositionMultiplicity_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]

/-- The number of factors isomorphic to `S` depends on `S` only up to isomorphism. -/
theorem compositionMultiplicity_congr (s : CompositionSeries (Subobject X)) {S T : C} (e : S ≅ T) :
    compositionMultiplicity s S = compositionMultiplicity s T :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦
    ⟨Nonempty.map (· ≪≫ e), Nonempty.map (· ≪≫ e.symm)⟩

/-- A composition series with a single term, that is, of length zero, has no factors. -/
theorem compositionMultiplicity_eq_zero_of_length_eq_zero {s : CompositionSeries (Subobject X)}
    (hs : s.length = 0) (S : C) : compositionMultiplicity s S = 0 := by
  have : IsEmpty (Fin s.length) := hs ▸ Fin.isEmpty
  rw [compositionMultiplicity_def, Nat.card_of_isEmpty]

end Subobject

end CategoryTheory
