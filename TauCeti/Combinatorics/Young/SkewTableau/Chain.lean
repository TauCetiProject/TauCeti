/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.SkewTableau.Interlacing

/-!
# Semistandard skew tableaux are chains of horizontal strips

Let `T` be a semistandard tableau of skew shape `outer / inner` in the letters `{0, …, d - 1}`. The
cells of `inner` together with the skew cells carrying a letter below `k` form a Young diagram
`κ_k`, the split shape `TauCeti.SkewSemistandardYoungTableau.splitShape` of `T` at `k`. As `k` runs
from `0` to `d`, these diagrams grow from `inner` to `outer`, and each `κ_(k+1) / κ_k`, the set of
cells carrying the letter `k`, is a horizontal strip. Conversely, a chain
`inner = κ₀ ≤ κ₁ ≤ ⋯ ≤ κ_d = outer` whose steps are horizontal strips becomes a semistandard tableau
when the cells of `κ_(k+1) / κ_k` are filled with the letter `k`. The two constructions are inverse
to each other (`TauCeti.BoundedSkewSSYT.chainEquiv`), and the number of cells added in step `k` is
the multiplicity of the letter `k`.

A horizontal strip is expressed by `YoungDiagram.InterlacedBy`: `κ_k` interlaces `κ_(k+1)`. The
statements follow those of `TauCeti.SkewStandardYoungTableau.chainEquiv`, the corresponding
equivalence between standard skew tableaux and saturated chains.

## Main definitions

* `TauCeti.BoundedSkewSSYT.chainEquiv`: the equivalence between the skew tableaux of shape
  `outer / inner` in `d` letters and the chains of `d` horizontal strips from `inner` to `outer`.

## Main results

* `TauCeti.BoundedSkewSSYT.content_chainEquiv_symm`: the content of the tableau of a chain records
  the sizes of the steps of the chain.
* `YoungDiagram.natCard_horizontalStripChain`: the chains of `d` horizontal strips are as many as
  the skew tableaux in `d` letters.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 1, where a tableau is defined as such a chain.
-/

public section

namespace TauCeti

namespace BoundedSkewSSYT

variable {d : ℕ} {inner outer : YoungDiagram}

/-- Every chain of horizontal strips from `inner` to `outer` consists of the split shapes of a skew
tableau: the strips, as tableaux in one letter, are glued one after the other. -/
private theorem exists_splitShape_eq {κ : Fin (d + 1) → YoungDiagram} (h₀ : κ 0 = inner)
    (h₁ : κ (Fin.last d) = outer) (hκ : ∀ i : Fin d, (κ i.succ).InterlacedBy (κ i.castSucc)) :
    ∃ T : BoundedSkewSSYT d inner outer, ∀ k : Fin (d + 1), T.val.splitShape k = κ k := by
  induction d generalizing outer with
  | zero =>
    obtain rfl : inner = outer := h₀.symm.trans h₁
    exact ⟨default, fun k => by simp [Fin.fin_one_eq_zero k, h₀]⟩
  | succ d ih =>
    obtain ⟨U, hU⟩ := ih (κ := fun k => κ k.castSucc) h₀ rfl fun i => hκ i.castSucc
    obtain ⟨V⟩ := nonempty_one_iff.mpr (hκ (Fin.last d))
    rw [Fin.succ_last, h₁] at V
    refine ⟨glue U V, Fin.lastCases ?_ fun k => ?_⟩
    · rw [Fin.val_last, splitShape_eq_outer _ le_rfl, h₁]
    · rw [Fin.val_castSucc, splitShape_glue_of_le U V k.is_le, hU]

/-- **Semistandard skew tableaux are chains of horizontal strips.** The tableaux of shape
`outer / inner` in the letters `{0, …, d - 1}` correspond to the chains
`inner = κ₀ ≤ κ₁ ≤ ⋯ ≤ κ_d = outer` in which every `κ_(k+1) / κ_k` is a horizontal strip: the
diagram `κ_k` consists of `inner` and the skew cells carrying a letter below `k`. -/
noncomputable def chainEquiv (d : ℕ) (inner outer : YoungDiagram) :
    BoundedSkewSSYT d inner outer ≃
      {κ : Fin (d + 1) → YoungDiagram //
        κ 0 = inner ∧ κ (Fin.last d) = outer ∧
          ∀ i : Fin d, (κ i.succ).InterlacedBy (κ i.castSucc)} :=
  Equiv.ofBijective
    (fun T => ⟨fun k => T.val.splitShape k, T.val.splitShape_zero, T.splitShape_eq_outer le_rfl,
      fun i => T.val.interlacedBy_splitShape i⟩)
    ⟨fun T U h => Subtype.ext <| SkewSemistandardYoungTableau.splitShape_injective <|
        funext fun k => by
      rcases le_total k d with hk | hk
      · exact congrFun (congrArg Subtype.val h) ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [T.splitShape_eq_outer hk, U.splitShape_eq_outer hk],
    fun ⟨_, h₀, h₁, hκ⟩ => (exists_splitShape_eq h₀ h₁ hκ).imp fun _ hT =>
      Subtype.ext (funext hT)⟩

/-- The `k`-th diagram of the chain of a skew tableau is its split shape at `k`. -/
@[simp]
theorem coe_chainEquiv_apply (T : BoundedSkewSSYT d inner outer) (k : Fin (d + 1)) :
    (chainEquiv d inner outer T : _ → YoungDiagram) k = T.val.splitShape k :=
  (rfl)

/-- The split shapes of the tableau of a chain are the diagrams of the chain. -/
@[simp]
theorem splitShape_chainEquiv_symm (κ) (k : Fin (d + 1)) :
    ((chainEquiv d inner outer).symm κ).val.splitShape k = κ.val k := by
  rw [← coe_chainEquiv_apply, Equiv.apply_symm_apply]

/-- In the tableau of a chain, the letter of a skew cell is below `k` exactly when the cell lies in
the `k`-th diagram of the chain. -/
theorem chainEquiv_symm_apply_lt_iff (κ) {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells)
    (k : Fin (d + 1)) :
    ((chainEquiv d inner outer).symm κ).val c.1 c.2 < k ↔ c ∈ κ.val k := by
  rw [← SkewSemistandardYoungTableau.mem_splitShape_of_mem_sdiff hc, splitShape_chainEquiv_symm]

/-- **The content of the tableau of a chain** records the sizes of its steps: the letter `k` occurs
`|κ_(k+1)| - |κ_k|` times. -/
@[simp]
theorem content_chainEquiv_symm (κ) (k : Fin d) :
    ((chainEquiv d inner outer).symm κ).val.content k =
      (κ.val k.succ).card - (κ.val k.castSucc).card := by
  rw [← splitShape_chainEquiv_symm, ← splitShape_chainEquiv_symm, Fin.val_succ,
    SkewSemistandardYoungTableau.card_splitShape_succ, Fin.val_castSucc, Nat.add_sub_cancel_left]

end BoundedSkewSSYT

end TauCeti

namespace YoungDiagram

open TauCeti

/-- The chains of `d` horizontal strips from `inner` to `outer` are as many as the semistandard
tableaux of shape `outer / inner` in `d` letters. -/
theorem natCard_horizontalStripChain (d : ℕ) (inner outer : YoungDiagram) :
    Nat.card {κ : Fin (d + 1) → YoungDiagram //
      κ 0 = inner ∧ κ (Fin.last d) = outer ∧
        ∀ i : Fin d, (κ i.succ).InterlacedBy (κ i.castSucc)} =
      Fintype.card (BoundedSkewSSYT d inner outer) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (BoundedSkewSSYT.chainEquiv d inner outer)]

end YoungDiagram
