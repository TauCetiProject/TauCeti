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
occurs `α i` times. This file evaluates it for the multi-index `0`
(`LineDeriv.iteratedLineDerivOp_multiIndexWord_zero`) and for a multiple of a unit multi-index
(`LineDeriv.iteratedLineDerivOp_multiIndexWord_single`). Both hold for every type with a
line derivative, such as Schwartz functions, test functions and distributions, since they do not
change the order of differentiation.
-/

public section

open TauCeti

namespace LineDeriv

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

end LineDeriv
