/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.DerivNotation
public import TauCeti.Algebra.BigOperators.Fin

/-!
# Iterated line derivatives and multi-indices

For vectors `v i` indexed by `Fin d` and a multi-index `α : Fin d → ℕ`, the partial derivative
`∂ ^ α f` is the iterated line derivative `∂^{v ∘ TauCeti.multiIndexWord α} f`, in which each `v i`
occurs `α i` times. All results are for a type `E` whose line derivatives take values in `E` again,
`[LineDeriv V E E]`, such as Schwartz functions, test functions and distributions.

Two laws do not change the order of differentiation and need no further hypothesis: the values for
the multi-index `0` (`LineDeriv.iteratedLineDerivOp_multiIndexWord_zero`) and for a multiple of a
unit multi-index (`LineDeriv.iteratedLineDerivOp_multiIndexWord_single`).

If the line derivatives commute, an iterated derivative along a word in the vectors `v i` depends
only on the multi-index of the word
(`LineDeriv.iteratedLineDerivOp_comp_eq_iteratedLineDerivOp_multiIndexWord`), and partial
derivatives compose by adding their multi-indices
(`LineDeriv.iteratedLineDerivOp_multiIndexWord_iteratedLineDerivOp_multiIndexWord`). Both follow
from the description of `∂^{v} f` as a fold over the list of directions
(`LineDeriv.iteratedLineDerivOp_eq_foldr_ofFn`).
-/

public section

open TauCeti

namespace LineDeriv

-- Mathlib states this rule without registering it. It moves constants out of derivatives, as the
-- simp lemmas for `0`, `-f` and finite sums do for the additive structure.
attribute [simp] LineDerivSMul.lineDerivOp_smul

variable {V E : Type*} [LineDeriv V E E] {d : ℕ}

-- `simp↓`: otherwise `simp` first rewrites the length `∑ i, 0 i` of the word inside its type to
-- `∑ i, 0`, and then the left-hand side no longer matches.
/-- The partial derivative for the multi-index `0` is the identity: `∂ ^ 0 f = f`. -/
@[simp↓]
theorem iteratedLineDerivOp_multiIndexWord_zero (v : Fin d → V) (f : E) :
    ∂^{v ∘ multiIndexWord 0} f = f := by
  have h {n : ℕ} (hn : n = 0) (w : Fin n → V) : ∂^{w} f = f := by
    subst hn
    exact iteratedLineDerivOp_fin_zero w f
  exact h (by simp) _

/-- The partial derivative for the multi-index `k e_i`, where `e_i` is the `i`-th unit multi-index,
is the `k`-th iterate of the line derivative along `v i`. -/
@[simp]
theorem iteratedLineDerivOp_multiIndexWord_single (v : Fin d → V) (i : Fin d) (k : ℕ) (f : E) :
    ∂^{v ∘ multiIndexWord (Pi.single i k)} f = ∂_{v i}^[k] f := by
  have h : v ∘ multiIndexWord (Pi.single i k) = fun _ ↦ v i := by
    funext j
    refine congrArg v (by_contra fun hj ↦ ?_)
    -- A letter other than `i` would occur `0` times in the word.
    have hcard := card_filter_multiIndexWord_eq (Pi.single i k) (multiIndexWord (Pi.single i k) j)
    rw [Pi.single_eq_of_ne hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    exact hcard (Finset.mem_univ j) rfl
  rw [h, iteratedLineDerivOp_const_eq_iter_lineDerivOp, Fintype.sum_pi_single']

/-- The iterated line derivative `∂^{v} f` applies the line derivatives along the list of directions
`v 0, v 1, …` to `f`, the last one first. -/
theorem iteratedLineDerivOp_eq_foldr_ofFn {n : ℕ} (v : Fin n → V) (f : E) :
    ∂^{v} f = (List.ofFn v).foldr lineDerivOp f := by
  induction n with
  | zero => rw [iteratedLineDerivOp_fin_zero, List.ofFn_zero, List.foldr_nil]
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, ih, List.ofFn_succ, List.foldr_cons, Fin.tail_def]

/-- If the line derivatives commute, the iterated derivative along a word in the vectors `v i`
depends only on the multi-index of the word. The theorem
`TauCeti.coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord` is the pointwise counterpart for
the standard coordinate directions and functions that are `C^n` at the point. -/
theorem iteratedLineDerivOp_comp_eq_iteratedLineDerivOp_multiIndexWord
    (hcomm : ∀ v w : V, Function.Commute (lineDerivOp v : E → E) (lineDerivOp w)) {n : ℕ}
    (v : Fin d → V) (r : Fin n → Fin d) (f : E) :
    ∂^{v ∘ r} f = ∂^{v ∘ multiIndexWord (wordMultiIndex r)} f := by
  have : LeftCommutative (lineDerivOp : V → E → E) := ⟨fun v w ↦ (hcomm v w).eq⟩
  simp only [iteratedLineDerivOp_eq_foldr_ofFn, ← List.map_ofFn]
  exact ((ofFn_perm_ofFn_multiIndexWord r).map v).foldr_eq f

-- `simp↓`: the two derivatives are combined before `simp` rewrites the inner one or the lengths of
-- the words.
/-- If the line derivatives commute, the partial derivatives along finitely many vectors `v i`
compose by adding their multi-indices: `∂ ^ β (∂ ^ γ f) = ∂ ^ (β + γ) f`. -/
@[simp↓]
theorem iteratedLineDerivOp_multiIndexWord_iteratedLineDerivOp_multiIndexWord
    (hcomm : ∀ v w : V, Function.Commute (lineDerivOp v : E → E) (lineDerivOp w))
    (v : Fin d → V) (β γ : Fin d → ℕ) (f : E) :
    ∂^{v ∘ multiIndexWord β} (∂^{v ∘ multiIndexWord γ} f) = ∂^{v ∘ multiIndexWord (β + γ)} f := by
  have : LeftCommutative (lineDerivOp : V → E → E) := ⟨fun v w ↦ (hcomm v w).eq⟩
  have h : (List.ofFn (multiIndexWord β) ++ List.ofFn (multiIndexWord γ)).Perm
      (List.ofFn (multiIndexWord (β + γ))) :=
    List.perm_iff_count.2 fun i ↦ by
      simp only [List.count_append, List.count_ofFn, card_filter_multiIndexWord_eq]
      rw [Pi.add_apply]
  simp only [iteratedLineDerivOp_eq_foldr_ofFn, ← List.map_ofFn, ← List.foldr_append,
    ← List.map_append]
  exact (h.map v).foldr_eq f

end LineDeriv
