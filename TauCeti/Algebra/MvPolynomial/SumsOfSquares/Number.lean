/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Data.Finsupp.Weight

/-!
# The number of squares in a sum of squares of real polynomials

A real sum of squares of total degree at most `2d` in `n` variables is a sum of `(n + d).choose d`
squares of polynomials of total degree at most `d` (`IsSumSq.exists_eq_sum_sq_choose`, for any
finite type of `n` variables).

The proof combines the two results on sums of squares proved earlier. By Reznick's theorem on
Newton polytopes, every polynomial being squared in a representation of `f` has total degree at
most `d` (`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`), so its exponents lie in the
set `M` of exponents of degree at most `d`. By the Gram matrix criterion
(`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`), `f` has a positive semidefinite Gram matrix
`Q` indexed by `M`, and `Q = Bᴴ B` for a *square* matrix `B` indexed by `M`
(`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`); the rows of `B` give a representation of `f`
by `M.card` squares (`MvPolynomial.exists_eq_sum_sq_of_posSemidef`). Finally `M` has
`(n + d).choose d` elements (`Finsupp.card_degree_le_eq_choose`).

## Main results

* `IsSumSq.exists_eq_sum_sq_choose`: a sum of squares of total degree at most `2d` in `n`
  variables is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d`.

## References

* M. D. Choi, T. Y. Lam and B. Reznick, *Sums of squares of real polynomials*, in *K-theory and
  algebraic geometry: connections with quadratic forms and division algebras*, Proc. Sympos. Pure
  Math. 58.2 (1995), 103–126.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §5b, statement (2).
-/

public section

open Finset MvPolynomial

/-- **The number of squares.** A sum of squares of total degree at most `2d` in `n` real variables
is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d` (Reznick 2000,
§5b, statement (2)). Here the variables form any finite type `σ`, and `n = Nat.card σ`. -/
theorem IsSumSq.exists_eq_sum_sq_choose {σ : Type*} [Finite σ] {d : ℕ} {f : MvPolynomial σ ℝ}
    (hf : IsSumSq f) (hd : f.totalDegree ≤ 2 * d) :
    ∃ q : Fin ((Nat.card σ + d).choose d) → MvPolynomial σ ℝ,
      (∀ i, (q i).totalDegree ≤ d) ∧ f = ∑ i, q i ^ 2 := by
  classical
  -- `M` is the set of exponents of degree at most `d`.
  have hS := Finsupp.finite_of_degree_le (σ := σ) d
  let M : Finset (σ →₀ ℕ) := hS.toFinset
  -- A polynomial has total degree at most `d` exactly when its exponents lie in `M`.
  have hM (p : MvPolynomial σ ℝ) : p.totalDegree ≤ d ↔ p.support ⊆ M := by
    rw [totalDegree, Finset.sup_le_iff, Finset.subset_iff]
    refine forall₂_congr fun α _ ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply, Finsupp.sum]
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hf
  -- By Reznick's theorem, every polynomial `q i` being squared has total degree at most `d`.
  have hq (i : Fin m) : (q i).support ⊆ M := (hM _).1 <| by
    have := two_mul_totalDegree_le_totalDegree_sum_sq univ q (mem_univ i)
    omega
  obtain ⟨Q, hQ, hfQ⟩ := (exists_sum_sq_iff_exists_posSemidef _ M).1 ⟨m, q, hq, rfl⟩
  obtain ⟨r, hr, he⟩ := exists_eq_sum_sq_of_posSemidef _ M hQ hfQ
  have : Fintype σ := Fintype.ofFinite σ
  have hcard : Fintype.card M = (Nat.card σ + d).choose d := calc
    Fintype.card M = Nat.card {α : σ →₀ ℕ // α.degree ≤ d} := by
      rw [Fintype.card_coe]
      exact (Nat.card_eq_card_finite_toFinset hS).symm
    _ = (d + Fintype.card σ).choose (Fintype.card σ) := Finsupp.card_degree_le_eq_choose σ d
    _ = (Nat.card σ + d).choose d := by
      rw [Nat.card_eq_fintype_card, add_comm, Nat.choose_symm_add]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ r (e.symm i), fun i ↦ (hM _).2 (hr _), ?_⟩
  exact he.trans (e.symm.sum_comp fun i ↦ r i ^ 2).symm
