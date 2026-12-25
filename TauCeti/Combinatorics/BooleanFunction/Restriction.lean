/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Supported
public import TauCeti.Combinatorics.BooleanFunction.Degree
import TauCeti.Combinatorics.BooleanFunction.Symmetrization

/-!
# Restricting a Boolean function to a face of the cube

A decision tree that has queried a set of variables must compute the restriction of the
function to the face specified by the answers. The real encoding of the bits commutes with this
restriction (`Finset.bit_piecewise`). Two facts about representing polynomials control
which variables to query.

* `TauCeti.ExactlyRepresents.restrictVars` identifies the polynomial for the face on which
  all variables outside a given set are false. The operation `MvPolynomial.restrictVars`
  preserves the coefficient of every monomial supported inside the set.
* `TauCeti.ExactlyRepresents.exactDegree_piecewise_le` gives a degree bound for any answers.
  If every monomial with nonzero coefficient in a representing polynomial contains at most
  `d` distinct free variables, the degree on the face is at most `d`. The polynomial need
  not be multilinear (`TauCeti.eval_bit_monomial`).

These are the two uses of restriction in the maxonomial argument of Nisan and Smolensky
for bounding decision-tree complexity.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity:
  a survey*, authors' preprint, Lemmas 5 and 6 and Theorem 12, p. 16.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {ι : Type*}

namespace ExactlyRepresents

variable {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}

/-- Setting variables outside `S` to zero in a representing polynomial represents the
restriction of the function obtained by setting the corresponding bits to false. -/
theorem restrictVars (h : ExactlyRepresents p f) (S : Finset ι) [∀ i, Decidable (i ∈ S)] :
    ExactlyRepresents (MvPolynomial.restrictVars ℝ S p) fun x ↦
      f (S.piecewise x fun _ ↦ false) := by
  refine exactlyRepresents_iff.2 fun x ↦ ?_
  simp only [← h.eval_bit, ← aeval_eq_eval, MvPolynomial.restrictVars_eq_aeval_ite,
    comp_aeval_apply, S.bit_piecewise]
  refine congrArg (fun v : ι → ℝ ↦ aeval v p) (funext fun i ↦ ?_)
  by_cases hi : i ∈ S <;> simp [hi]

/-- After fixing the variables in `S` to the bits of `a`, the degree is at most `d` if
every monomial with nonzero coefficient has at most `d` distinct variables outside `S`. -/
theorem exactDegree_piecewise_le [DecidableEq ι] (h : ExactlyRepresents p f)
    {S : Finset ι} {d : ℕ} (hd : ∀ m ∈ p.support, #(m.support \ S) ≤ d) (a : ι → Bool) :
    exactDegree (fun x ↦ f (S.piecewise a x)) ≤ d := by
  -- In each monomial absorb the fixed factors into its coefficient. On the cube each
  -- remaining variable occurs to the first power, regardless of the original exponents.
  let q : MvPolynomial ι ℝ := ∑ m ∈ p.support,
    (p.coeff m * ∏ i ∈ m.support ∩ S, bit a i) • ∏ i ∈ m.support \ S, X i
  have hq : ExactlyRepresents q fun x ↦ f (S.piecewise a x) := by
    refine exactlyRepresents_iff.2 fun x ↦ ?_
    rw [← h.eval_bit]
    conv_rhs => rw [p.as_sum]
    simp only [q, map_sum, smul_eval, map_prod, eval_X, eval_bit_monomial]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [S.bit_piecewise, prod_piecewise, mul_assoc]
  refine (exactDegree_le_totalDegree hq).trans ?_
  refine totalDegree_finsetSum_le fun m hm ↦ (totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_finsetProd _ _).trans (by simpa using hd m hm)

end ExactlyRepresents

end TauCeti
