/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import TauCeti.Combinatorics.BooleanFunction.Restriction
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.RestrictDegree

/-!
# The Nisan–Smolensky bound on decision-tree depth

For a Boolean function `f` let `d` be its exact degree and `bs(f)` its block sensitivity.
A *maxonomial* is a monomial of degree `d` with nonzero coefficient in the multilinear
representative. When `d > 0`, querying a set of variables meeting every maxonomial leaves
a function of degree at most `d - 1`, whatever the answers. This gives an induction on
degree once we bound the number of queries in such a round.

We follow the argument of Nisan and Smolensky as presented by Buhrman and de Wolf, with
one change in the choice of variables. We pack disjoint sensitive blocks of size at most
`d` at the all-false input directly. This avoids choosing a sensitive sub-block for each
member of a disjoint family of maxonomials and proving that the choices are distinct.
Indeed, every nonconstant monomial with nonzero coefficient contains such a block. Thus
the union of a maximal packing meets even the lower-degree nonconstant monomials.

The restrictions keep all `n` coordinates, ignoring the queried ones. This lets
`decisionTreeDepth_le_card_add` combine the trees for the different answers without
reindexing the free coordinates.

## Main results

* `TauCeti.ExactlyRepresents.exists_flipBlock_ne_of_mem_support`: the variables of any
  nonconstant monomial in the multilinear representative contain a sensitive block
  at the all-false input.
* `TauCeti.exists_card_le_exactDegree_mul_blockSensitivityAt`: one round costs at most
  `d` times the block sensitivity at the all-false input.
* `TauCeti.decisionTreeDepth_le_exactDegree_sq_mul_blockSensitivity`: the least depth of
  a decision tree computing `f` is at most `d² * bs(f)`.

## References

* Noam Nisan and Roman Smolensky, bound as given in Harry Buhrman and Ronald de Wolf,
  *Complexity measures and decision tree complexity: a survey*, authors' preprint,
  Lemmas 5 and 6 and Theorem 12, p. 16.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {p : MvPolynomial (Fin n) ℝ}

/-- Every nonconstant monomial with nonzero coefficient in the multilinear representative
of `f` contains a block whose flip changes the value of `f` at the all-false input. The
monomial need not have maximum degree. -/
theorem ExactlyRepresents.exists_flipBlock_ne_of_mem_support (h : ExactlyRepresents p f)
    (hp : p ∈ restrictDegree (Fin n) ℝ 1) {m : Fin n →₀ ℕ} (hm : m ∈ p.support) (hm₀ : m ≠ 0) :
    ∃ B ⊆ m.support, f (flipBlock (fun _ ↦ false) B) ≠ f (fun _ ↦ false) := by
  by_contra! hconst
  -- If no such block exists, the whole face supported on these variables is constant.
  have he : (fun x ↦ f (m.support.piecewise x fun _ ↦ false)) =
      fun _ ↦ f (fun _ ↦ false) := by
    funext x
    set y := m.support.piecewise x fun _ ↦ false
    rw [← flipBlock_filter_ne (fun _ ↦ false) y]
    refine hconst _ fun i hi ↦ ?_
    by_contra hi'
    exact (mem_filter.1 hi).2 (by simp [y, hi'])
  -- Setting all other variables to zero preserves multilinearity and the coefficient of m.
  have hr := h.restrictVars m.support
  rw [he] at hr
  have hdeg := totalDegree_eq_exactDegree (restrictVars_mem_restrictDegree hp _) hr
  rw [exactDegree_const] at hdeg
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ ↦ q.coeff m)
    (totalDegree_eq_zero_iff_eq_C.1 hdeg)
  classical
  exact mem_support_iff.1 hm (by simpa [hm₀] using hc)

/-- There is a set of at most `d * bs(f, 0)` variables such that fixing them to any values
leaves a function of degree at most `d - 1`, where `d` is the exact degree of `f` and `0`
is the all-false input. For a constant function the empty set suffices. -/
theorem exists_card_le_exactDegree_mul_blockSensitivityAt (f : (Fin n → Bool) → Bool) :
    ∃ S : Finset (Fin n), #S ≤ exactDegree f * blockSensitivityAt f (fun _ ↦ false) ∧
      ∀ a, exactDegree (fun x ↦ f (S.piecewise a x)) ≤ exactDegree f - 1 := by
  obtain ⟨p, hp, hd, h⟩ := exists_mem_restrictDegree_totalDegree_eq_exactDegree f
  obtain ⟨S, hS, hhit⟩ :=
    exists_card_le_mul_blockSensitivityAt f (fun _ ↦ false) (exactDegree f)
  refine ⟨S, hS, fun a ↦ h.exactDegree_piecewise_le (fun m hm ↦ ?_) a⟩
  by_cases hm₀ : m = 0
  · simp [hm₀]
  have hcard : #m.support ≤ exactDegree f := by
    refine m.card_support_le_degree.trans ?_
    simpa only [Finsupp.degree_apply, Finsupp.sum] using (le_totalDegree hm).trans_eq hd
  -- The block inside the monomial is small enough to be hit by S.
  obtain ⟨B, hB, hs⟩ := h.exists_flipBlock_ne_of_mem_support hp hm hm₀
  have hlt : #(m.support \ S) < #m.support :=
    card_lt_card (sdiff_lt_left.2 fun hdisj ↦
      hhit B ((card_le_card hB).trans hcard) hs (hdisj.symm.mono_left hB))
  exact Nat.le_sub_one_of_lt (hlt.trans_le hcard)

/-- **Nisan–Smolensky bound.** The decision-tree complexity of a Boolean function is at
most the square of its exact degree times its block sensitivity. -/
theorem decisionTreeDepth_le_exactDegree_sq_mul_blockSensitivity (f : (Fin n → Bool) → Bool) :
    decisionTreeDepth f ≤ exactDegree f ^ 2 * blockSensitivity f := by
  -- Induct on an upper bound, since different answers can lower the degree by
  -- different amounts.
  suffices ∀ d : ℕ, exactDegree f ≤ d → decisionTreeDepth f ≤ d ^ 2 * blockSensitivity f from
    this _ le_rfl
  intro d
  induction d generalizing f with
  | zero =>
    intro hd
    exact (decisionTreeDepth_eq_zero_iff.2 (exactDegree_eq_zero_iff.1 (Nat.le_zero.1 hd))).trans_le
      (Nat.zero_le _)
  | succ d ih =>
    intro hd
    obtain ⟨S, hS, hdeg⟩ := exists_card_le_exactDegree_mul_blockSensitivityAt f
    refine (decisionTreeDepth_le_card_add S (d := d ^ 2 * blockSensitivity f) fun a ↦ ?_).trans ?_
    · have ha : exactDegree (fun x ↦ f (S.piecewise a x)) ≤ d := by
        simpa using (hdeg a).trans (Nat.sub_le_sub_right hd 1)
      exact (ih _ ha).trans (Nat.mul_le_mul_left _ blockSensitivity_piecewise_le)
    · have hc := hS.trans (Nat.mul_le_mul hd (blockSensitivityAt_le_blockSensitivity f _))
      refine (Nat.add_le_add_right hc _).trans ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)

end TauCeti
