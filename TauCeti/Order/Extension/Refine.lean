/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Prod.Lex.Basic

/-!
# Refining a map to a linear order into a linear order

A map `o : ι → α` into a linear order induces only a preorder on `ι`. This file refines it to a
linear order on `ι`, `TauCeti.refineLinearOrder o`: lexicographic in `o`, and within a fibre of
`o` the well-order of `ι` pulled back along `embeddingToCardinal`. This is the construction of
Mathlib's `WellFounded.wellOrderExtension` (`Mathlib.Order.Extension.Well`), with the map `o`
in place of the ordinal rank of a well-founded relation. The refined order extends the
order of `o` (`TauCeti.refineLinearOrder_lt_of_lt`), and on a set where `o` is injective it is the
order of `o` (`TauCeti.refineLinearOrder_lt_iff_of_injOn`). A map increasing when read in two such
maps is strictly increasing for the refined orders (`TauCeti.strictMonoOn_refineLinearOrder`).

A typical use is a vertex type of a simplicial complex with a map that is injective on every face,
such as a height function, so that each face is enumerated increasingly in that map.

In the same way a preorder is refined to a partial order with the same pairs of comparable elements
(`TauCeti.exists_partialOrder_equiv`): elements which are `≤` each other are ordered by their
cardinals under `embeddingToCardinal`.

If `ι` is finite, a map `c₀ : ι → β` with a given property has a refinement `c` with this property
that is maximal: no strictly finer map has it (`TauCeti.exists_maximal_refinement`).
-/

public section

noncomputable section

open Set

universe u v

namespace TauCeti

variable {ι α : Type*} [LinearOrder α] (o : ι → α)

/-- The linear order on `ι` refining `o : ι → α`: lexicographic in `o`, and within each fibre of
`o` the well-order of `ι` pulled back along `embeddingToCardinal`. -/
@[instance_reducible]
def refineLinearOrder : LinearOrder ι :=
  LinearOrder.lift' (fun i => toLex (o i, embeddingToCardinal i)) fun _ _ h =>
    embeddingToCardinal.injective (congrArg Prod.snd (toLex.injective h))

/-- Strict inequality in the refined order compares `o` first, and within a fibre of `o` the
cardinals assigned by `embeddingToCardinal`. -/
theorem refineLinearOrder_lt_iff {i j : ι} :
    (refineLinearOrder o).lt i j ↔
      o i < o j ∨ (o i = o j ∧ embeddingToCardinal i < embeddingToCardinal j) :=
  Prod.Lex.toLex_lt_toLex

/-- The refined order extends the order of `o`. -/
theorem refineLinearOrder_lt_of_lt {i j : ι} (h : o i < o j) : (refineLinearOrder o).lt i j :=
  (refineLinearOrder_lt_iff o).2 (.inl h)

/-- On a set where `o` is injective, the refined order is the order of `o`. -/
theorem refineLinearOrder_lt_iff_of_injOn {s : Set ι} (hs : InjOn o s) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) : (refineLinearOrder o).lt i j ↔ o i < o j := by
  refine ⟨fun h => ?_, refineLinearOrder_lt_of_lt o⟩
  rcases (refineLinearOrder_lt_iff o).1 h with h | ⟨h, hlt⟩
  · exact h
  · exact absurd (congrArg embeddingToCardinal (hs hi hj h)) hlt.ne

/-- A map on a set where `o` is injective which is increasing when read in `o` and `o'` is strictly
increasing for the refined orders. -/
theorem strictMonoOn_refineLinearOrder {β γ : Type*} [LinearOrder γ] {o' : β → γ} {f : ι → β}
    {s : Set ι} (hs : InjOn o s) (h : ∀ a ∈ s, ∀ b ∈ s, o a < o b → o' (f a) < o' (f b)) :
    letI := refineLinearOrder o
    letI := refineLinearOrder o'
    StrictMonoOn f s := fun a ha b hb hab =>
  refineLinearOrder_lt_of_lt o' (h a ha b hb ((refineLinearOrder_lt_iff_of_injOn o hs ha hb).1 hab))

/-- **Maximal refinements.** Let `c₀` be a map with property `p` from a finite type to a type with a
relation `<`. Among the maps `c` with property `p` that refine `c₀`, in the sense that `c₀ i < c₀ j`
implies `c i < c j`, there is a maximal one: no refinement `c'` of `c` with `c' i < c' j` for some
`i` and `j` with `¬ c i < c j` has property `p`. -/
theorem exists_maximal_refinement {ι β : Type*} [Finite ι] [LT β] {p : (ι → β) → Prop} {c₀ : ι → β}
    (h₀ : p c₀) :
    ∃ c, p c ∧ (∀ i j, c₀ i < c₀ j → c i < c j) ∧
      ∀ c', (∀ i j, c i < c j → c' i < c' j) → (∃ i j, ¬ c i < c j ∧ c' i < c' j) → ¬ p c' := by
  obtain ⟨c, ⟨hc, hc₀⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun c ↦ p c ∧ ∀ i j, c₀ i < c₀ j → c i < c j) (fun c ↦ {x : ι × ι | c x.1 < c x.2})
    ⟨c₀, h₀, fun _ _ ↦ id⟩
  exact ⟨c, hc, hc₀, fun c' hcc' ⟨i, j, hij, hij'⟩ h ↦ hij <|
    hmax ⟨h, fun i j h ↦ hcc' i j (hc₀ i j h)⟩ (fun x hx ↦ hcc' x.1 x.2 hx) (a := (i, j)) hij'⟩

/-- **Breaking the ties of a preorder.** For every preorder `P` there is a partial order `P'` with a
monotone bijection to `P` which has the same pairs of comparable elements, and hence the same
chains. It can be taken in any larger universe. -/
theorem exists_partialOrder_equiv (P : Type u) [Preorder P] :
    ∃ (P' : Type (max u v)) (_ : PartialOrder P') (e : P' ≃ P), Monotone e ∧
      ∀ p q, p ≤ q → e.symm p ≤ e.symm q ∨ e.symm q ≤ e.symm p := by
  -- Order `P` lexicographically by the class of `p` in the antisymmetrization and an injective
  -- function to a linear order.
  let φ (p : ULift.{v} P) : Antisymmetrization P (· ≤ ·) ×ₗ Cardinal.{u} :=
    toLex (toAntisymmetrization _ p.down, embeddingToCardinal p.down)
  have hφ : Function.Injective φ := fun p q h ↦
    ULift.down_injective (embeddingToCardinal.injective (congrArg (fun z ↦ (ofLex z).2) h))
  refine ⟨ULift.{v} P, PartialOrder.lift φ hφ, Equiv.ulift, fun p q h ↦ ?_, fun p q h ↦ ?_⟩
  · rcases Prod.Lex.le_iff.1 h with h | h
    · exact toAntisymmetrization_le_toAntisymmetrization_iff.1 h.le
    · exact toAntisymmetrization_le_toAntisymmetrization_iff.1 h.1.le
  · rcases (toAntisymmetrization_le_toAntisymmetrization_iff.2 h).lt_or_eq with h | h
    · exact .inl (Prod.Lex.le_iff.2 (.inl h))
    · exact (le_total (embeddingToCardinal p) (embeddingToCardinal q)).imp
        (fun h' ↦ Prod.Lex.le_iff.2 (.inr ⟨h, h'⟩)) fun h' ↦ Prod.Lex.le_iff.2 (.inr ⟨h.symm, h'⟩)

end TauCeti
