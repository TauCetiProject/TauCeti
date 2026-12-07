/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Data.Finsupp.Weight

/-!
# The number of squares in a sum of squares of real polynomials

A real sum of squares of total degree at most `2d` in `n` variables is a sum of `(n + d).choose d`
squares of polynomials of total degree at most `d` (`MvPolynomial.exists_eq_sum_sq_choose`).

The proof combines the two results on sums of squares proved earlier. By Reznick's theorem on
Newton polytopes, every summand of every representation of `f` has total degree at most `d`
(`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`), so its exponents lie in the set `M` of
exponents of degree at most `d`. By the Gram matrix criterion, `f` has a positive semidefinite Gram
matrix `Q` indexed by `M`, and `Q = Bᴴ B` for a *square* matrix `B` indexed by `M`; the rows of `B`
give a representation of `f` by `M.card` squares
(`MvPolynomial.exists_eq_sum_sq_card_of_support_subset`). Finally `M` has `(n + d).choose d`
elements.

## Main results

* `MvPolynomial.exists_eq_sum_sq_card_of_support_subset`: a sum of squares of polynomials with
  exponents in a finite set `M` is a sum of `M.card` such squares.
* `MvPolynomial.exists_eq_sum_sq_choose`: a sum of squares of total degree at most `2d` in `n`
  variables is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d`.

## References

* M. D. Choi, T. Y. Lam and B. Reznick, *Sums of squares of real polynomials*, in *K-theory and
  algebraic geometry: connections with quadratic forms and division algebras*, Proc. Sympos. Pure
  Math. 58.2 (1995), 103–126.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §5b, statement (2).
-/

public section

open Finset Matrix

namespace MvPolynomial

/-- A real sum of squares of polynomials whose exponents lie in a finite set `M` is a sum of
exactly `M.card` squares of such polynomials, one for each element of `M` (some of them may be
`0`). The polynomials are the rows of a square factor `B` of a Gram matrix `Q = Bᴴ B`
(Choi, Lam and Reznick 1995; Reznick 2000, §5b). -/
theorem exists_eq_sum_sq_card_of_support_subset {σ : Type*} {f : MvPolynomial σ ℝ}
    (M : Finset (σ →₀ ℕ))
    (hf : ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ), (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2) :
    ∃ q : M → MvPolynomial σ ℝ, (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2 := by
  classical
  obtain ⟨Q, hQ, hfQ⟩ := (exists_sum_sq_iff_exists_posSemidef f M).1 hf
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hQ
  refine ⟨fun i ↦ ∑ α : M, monomial (α : σ →₀ ℕ) (B i α), fun i ↦ ?_, ?_⟩
  · refine (support_sum_monomial_subset _ _ _).trans fun x hx ↦ ?_
    obtain ⟨α, -, rfl⟩ := mem_image.1 hx
    exact α.property
  · refine hfQ.trans ?_
    simpa [Matrix.mul_apply] using
      (sum_sq_sum_monomial univ univ (fun α : M ↦ (α : σ →₀ ℕ)) fun i α ↦ B i α).symm

/-- **The number of squares.** A sum of squares of total degree at most `2d` in `n` real variables
is a sum of `(n + d).choose d` squares of polynomials of total degree at most `d` (Reznick 2000,
§5b, statement (2)). -/
theorem exists_eq_sum_sq_choose {n d : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : IsSumSq f)
    (hd : f.totalDegree ≤ 2 * d) :
    ∃ q : Fin ((n + d).choose d) → MvPolynomial (Fin n) ℝ,
      (∀ i, (q i).totalDegree ≤ d) ∧ f = ∑ i, q i ^ 2 := by
  classical
  -- `M` is the set of exponents of degree at most `d`.
  let M : Finset (Fin n →₀ ℕ) := (univ : Finset {α : Fin n →₀ ℕ // α.degree ≤ d}).map
    (Function.Embedding.subtype _)
  have hM (α : Fin n →₀ ℕ) : α ∈ M ↔ α.degree ≤ d := by simp [M]
  obtain ⟨m, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hf
  -- By Reznick's theorem, every summand has total degree at most `d`.
  have hq (i : Fin m) : (q i).support ⊆ M := fun α hα ↦ (hM α).2 <| (le_totalDegree hα).trans <|
    by have := two_mul_totalDegree_le_totalDegree_sum_sq univ q (mem_univ i); omega
  obtain ⟨r, hr, he⟩ := exists_eq_sum_sq_card_of_support_subset M ⟨m, q, hq, rfl⟩
  have hcard : Fintype.card M = (n + d).choose d := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hM), ← Nat.card_eq_fintype_card,
      Finsupp.card_degree_le_eq_choose, Fintype.card_fin, add_comm, Nat.choose_symm_add]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ r (e.symm i), fun i ↦ Finset.sup_le fun α hα ↦ (hM α).1 (hr _ hα), ?_⟩
  exact he.trans (e.symm.sum_comp fun i ↦ r i ^ 2).symm

end MvPolynomial
