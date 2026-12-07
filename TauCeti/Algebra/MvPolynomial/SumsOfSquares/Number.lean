/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Data.Finsupp.Weight

/-!
# The number and degrees of squares in a polynomial

A real sum of squares of total degree at most `2d` in `n` variables can be written as a sum of
`(n + d).choose d` squares, each of total degree at most `d`.

The Newton-polytope theorem bounds the degree of each summand in any representation. Restricting
the Gram matrix to the monomials of degree at most `d`, a square Gram factor gives a representation
with one square per monomial. The number of these monomials is `(n + d).choose d`.

The support-controlled result `MvPolynomial.exists_eq_sum_sq_card_of_support_subset` also applies
to sparse polynomials: any finite set containing the supports of the summands bounds their number.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §5b, statement (2).
-/

public section

open Finset Matrix

namespace MvPolynomial

/-- In a sum of squares over a formally real semiring, twice the total degree of any summand
is at most the total degree of the sum. This includes infinitely many variables, since each
polynomial has finite support. -/
theorem two_mul_totalDegree_le_totalDegree_sum_sq {σ R ι : Type*} [CommSemiring R]
    [IsFormallyReal R] (s : Finset ι) (q : ι → MvPolynomial σ R) {k : ι} (hk : k ∈ s) :
    2 * (q k).totalDegree ≤ (∑ i ∈ s, q i ^ 2).totalDegree := by
  classical
  have hdeg (α : σ →₀ ℕ) (hα : α ∈ (q k).support) :
      2 * α.degree ≤ (∑ i ∈ s, q i ^ 2).totalDegree := by
    -- Sum only the coordinates in `α.support`, so no finiteness assumption on `σ` is needed.
    let L : (σ → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ α.support, LinearMap.proj j
    have hN : newtonPolytope (∑ i ∈ s, q i ^ 2) ⊆
        {x | L x ≤ ((∑ i ∈ s, q i ^ 2).totalDegree : ℝ)} := by
      refine (newtonPolytope_subset_iff (convex_halfSpace_le L.isLinear _)).2 fun β hβ ↦ ?_
      have hle : ∑ j ∈ α.support, β j ≤ (∑ i ∈ s, q i ^ 2).totalDegree :=
        (sum_le_sum_of_ne_zero fun j _ hj ↦ Finsupp.mem_support_iff.2 hj).trans
          (le_totalDegree hβ)
      have hle' : (∑ j ∈ α.support, (β j : ℝ)) ≤ (∑ i ∈ s, q i ^ 2).totalDegree := by
        exact_mod_cast hle
      simpa [L, LinearMap.sum_apply, TauCeti.exponentVector_apply] using hle'
    have hle := hN (two_smul_exponentVector_mem_newtonPolytope s q hk hα)
    have hL : L (TauCeti.exponentVector α) = (α.degree : ℝ) := by
      simp [L, LinearMap.sum_apply, Finsupp.degree_apply]
    simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, hL] at hle
    exact_mod_cast hle
  have hle : (q k).totalDegree ≤ (∑ i ∈ s, q i ^ 2).totalDegree / 2 := by
    refine Finset.sup_le fun α hα ↦ ?_
    have := hdeg α hα
    rw [Finsupp.degree_apply] at this
    exact Nat.le_div_iff_mul_le (by decide) |>.2 (by simpa [mul_comm, Finsupp.sum] using this)
  omega

/-- A sum of squares whose summands are supported in `M` can be represented by exactly `M.card`
squares with the same support constraint. Zero summands are allowed, including when `M` is empty.
This is the square Gram-factor bound on the number of squares (Reznick 2000, §5b). -/
theorem exists_eq_sum_sq_card_of_support_subset {σ : Type*} {f : MvPolynomial σ ℝ}
    (M : Finset (σ →₀ ℕ))
    (hf : ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
      (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2) :
    ∃ q : M → MvPolynomial σ ℝ, (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2 := by
  classical
  obtain ⟨Q, hQ, h⟩ := (exists_sum_sq_iff_exists_posSemidef f M).1 hf
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hQ
  refine ⟨fun i ↦ ∑ α : M, monomial (α : σ →₀ ℕ) (B i α), fun i ↦ ?_, ?_⟩
  · refine (support_sum_monomial_subset _ _ _).trans fun x hx ↦ ?_
    obtain ⟨α, -, rfl⟩ := mem_image.1 hx
    exact α.property
  · refine h.trans ?_
    simpa [Matrix.mul_apply] using
      (sum_sq_sum_monomial (univ : Finset M) (univ : Finset M)
        (fun α ↦ (α : σ →₀ ℕ)) (fun i α ↦ B i α)).symm

/-- A sum of squares of total degree at most `2d` in `n` real variables is a sum of
`(n + d).choose d` squares of polynomials of total degree at most `d`
(Reznick 2000, §5b, statement (2)). -/
theorem exists_eq_sum_sq_choose {n d : ℕ} {f : MvPolynomial (Fin n) ℝ} (hf : IsSumSq f)
    (hd : f.totalDegree ≤ 2 * d) :
    ∃ q : Fin ((n + d).choose d) → MvPolynomial (Fin n) ℝ,
      (∀ i, (q i).totalDegree ≤ d) ∧ f = ∑ i, q i ^ 2 := by
  classical
  let M : Finset (Fin n →₀ ℕ) :=
    (univ : Finset {α : Fin n →₀ ℕ // α.degree ≤ d}).image Subtype.val
  have hM (α : Fin n →₀ ℕ) : α ∈ M ↔ α.degree ≤ d := by simp [M]
  obtain ⟨m, q, hq⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hf
  have hqd (i : Fin m) : (q i).totalDegree ≤ d := by
    have h := two_mul_totalDegree_le_totalDegree_sum_sq univ q (mem_univ i)
    simp only [← hq] at h
    omega
  obtain ⟨r, hr, he⟩ := exists_eq_sum_sq_card_of_support_subset M
    ⟨m, q, fun i α hα ↦ (hM α).2 ((le_totalDegree hα).trans (hqd i)), hq⟩
  have hcard : Fintype.card M = (n + d).choose d := by
    have h := Finsupp.card_degree_le_eq_choose (Fin n) d
    have hequiv : M ≃ {α : Fin n →₀ ℕ // α.degree ≤ d} :=
      Equiv.subtypeEquivRight hM
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr hequiv] at h
    simp only [Fintype.card_fin] at h
    rw [add_comm d n] at h
    exact h.trans Nat.choose_symm_add
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i ↦ r (e.symm i), fun i ↦ ?_, ?_⟩
  · refine Finset.sup_le fun α hα ↦ ?_
    exact (hM α).1 (hr _ hα)
  · exact he.trans (e.symm.sum_comp fun i ↦ r i ^ 2).symm

end MvPolynomial
