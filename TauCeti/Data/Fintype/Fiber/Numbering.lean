/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Fintype.Sort

/-!
# Numbering the fibres of a function

Let `f : ι → β` be a function on a finite type. A numbering of its fibres is a family of bijections
`e b : Fin (N b) ≃ {i // f i = b}`. Functions on `ι` are then the families over `b` of functions on
`Fin (N b)` (`Equiv.piFiberNumbering`).

If `l : ι → α` is injective on each fibre, the fibres can be numbered by decreasing `l`
(`Function.exists_fiberNumbering_strictAnti`). In such a numbering the indices of the fibre of `a`
below `a` for `l` are those with a larger number (`Function.filter_fiber_lt_eq_map_Ioi`), so a
product over the pairs `(a, b)` in the same fibre with `l b < l a` is a product over the pairs of
numbers `i < j` (`Function.prod_prod_filter_fiber_lt_eq`).

## Provenance

Extracted from the proof of Weyl's character formula for the maximal compact subgroup of `U(p, q)`,
adapted from `New.Orbital.weyl_character_kTypeChar` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), where the
fibres are those of a sign vector.
-/

public section

open Finset Function

variable {ι β : Type*} {f : ι → β} {N : β → ℕ}

namespace Equiv

/-- For a numbering `e b : Fin (N b) ≃ {i // f i = b}` of the fibres of `f`, a function on `ι` is
the family of its restrictions to the fibres, read in the numbering. -/
def piFiberNumbering (e : ∀ b, Fin (N b) ≃ {i // f i = b}) (A : Type*) :
    (ι → A) ≃ ∀ b, Fin (N b) → A :=
  piCongrFiberwise fun b ↦ (e b).symm.arrowCongr (.refl A)

variable (e : ∀ b, Fin (N b) ≃ {i // f i = b}) {A : Type*}

@[simp]
theorem piFiberNumbering_apply (x : ι → A) (b : β) (a : Fin (N b)) :
    piFiberNumbering e A x b a = x (e b a) := by
  simp [piFiberNumbering, piCongrFiberwise_apply, arrowCongr_apply]

@[simp]
theorem piFiberNumbering_symm_apply_apply (z : ∀ b, Fin (N b) → A) (b : β) (a : Fin (N b)) :
    (piFiberNumbering e A).symm z (e b a) = z b a := by
  rw [← piFiberNumbering_apply e ((piFiberNumbering e A).symm z), apply_symm_apply]

end Equiv

namespace Function

variable {α : Type*} [LinearOrder α] {l : ι → α}

/-- If `l` is injective on each fibre of `f`, the fibres of `f` can be numbered by decreasing
`l`. -/
theorem exists_fiberNumbering_strictAnti [Fintype ι] [DecidableEq β]
    (hl : Injective fun a ↦ (f a, l a)) :
    ∃ e : ∀ b, Fin (Fintype.card {i // f i = b}) ≃ {i // f i = b},
      ∀ b, StrictAnti fun a ↦ l (e b a) := by
  suffices ∀ b, ∃ e : Fin (Fintype.card {i // f i = b}) ≃ {i // f i = b},
      StrictAnti fun a ↦ l (e a) from Classical.skolem.1 this
  intro b
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm fun i : {i // f i = b} ↦ l i
  have hinj : Injective fun i : {i // f i = b} ↦ l i := fun i j h ↦
    Subtype.ext (hl (Prod.ext (i.property.trans j.property.symm) h))
  exact ⟨σ.symm, hσ.strictAnti_of_injective (hinj.comp σ.symm.injective)⟩

variable [Fintype ι] [DecidableEq β] {e : ∀ b, Fin (N b) ≃ {i // f i = b}}
  (he : ∀ b, StrictAnti fun a ↦ l (e b a))
include he

/-- In a numbering of the fibres by decreasing `l`, the indices of the fibre of the `i`-th index of
the fibre `b` that lie below it for `l` are those with a larger number. -/
theorem filter_fiber_lt_eq_map_Ioi (b : β) (i : Fin (N b)) :
    ({c | f c = f (e b i) ∧ l c < l (e b i)} : Finset ι) =
      (Ioi i).map ((e b).toEmbedding.trans (Embedding.subtype _)) := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_map, mem_Ioi, (e b i).property]
  constructor
  · rintro ⟨hc, hlt⟩
    refine ⟨(e b).symm ⟨c, hc⟩, (he b).lt_iff_gt.1 ?_, by simp⟩
    simpa using hlt
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(e b j).property, he b hj⟩

/-- In a numbering of the fibres by decreasing `l`, a product over the pairs `(a, c)` in the same
fibre with `l c < l a` is a product over the fibres and the pairs of numbers `i < j`. -/
theorem prod_prod_filter_fiber_lt_eq [Fintype β] {M : Type*} [CommMonoid M] (F : ι → ι → M) :
    ∏ a, ∏ c with f c = f a ∧ l c < l a, F a c =
      ∏ b, ∏ i, ∏ j ∈ Ioi i, F (e b i) (e b j) := by
  rw [← Fintype.prod_fiberwise f]
  refine prod_congr rfl fun b _ ↦ ?_
  rw [← (e b).prod_comp]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [filter_fiber_lt_eq_map_Ioi he, prod_map]
  rfl

end Function
