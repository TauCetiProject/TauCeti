/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Basic
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Nonnegative polynomials of degree at most two are sums of squares

A real polynomial of total degree at most `2` that is nonnegative on `σ → ℝ` is a sum of squares of
polynomials (`MvPolynomial.isSumSq_of_totalDegree_le_two`), in any number of variables. This is
Hilbert's positive case of quadratic polynomials, beside the case of one variable
(`Polynomial.exists_eq_sq_add_sq_of_nonneg`); the Motzkin polynomial
(`TauCeti.not_isSumSq_motzkin`), of degree `6`, shows that the bound on the degree matters.

The proof goes through the Gram matrix criterion
(`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`). Write
`f = c + ∑ⱼ bⱼ xⱼ + ∑_{i, j} c_{ij} xᵢ xⱼ`, that is, `f = ∑_{a, b} G_{ab} y_a y_b` for a
symmetric matrix `G` indexed by `Option σ`, where `y_none = 1` and `y_(some j) = xⱼ`. For a vector
`v` with `v none = t ≠ 0`, the quadratic form of `G` at `v` is `t² f(v / t)`, which is nonnegative;
by continuity it is nonnegative everywhere, so `G` is positive semidefinite
(`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg_of_apply_eq_one`) and the criterion applies. In
infinitely many variables, `f` involves only finitely many of them.

## Main results

* `MvPolynomial.isSumSq_of_totalDegree_le_two`: a nonnegative real polynomial of total degree at
  most `2` is a sum of squares.

## References

* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §2 and §3a.
-/

public section

open Finset Matrix

namespace MvPolynomial

variable {σ : Type*}

/-- The exponents of the monomials `1` and `xⱼ`, indexed by `Option σ`: `none` gives the exponent
`0` of `1`, and `some j` the exponent of `xⱼ`. -/
private noncomputable def linearExponent : Option σ → σ →₀ ℕ :=
  fun a ↦ a.elim 0 (Finsupp.single · 1)

private theorem linearExponent_injective : Function.Injective (linearExponent (σ := σ)) := by
  rintro (_ | i) (_ | j) h <;> simp_all [linearExponent, Finsupp.single_eq_zero,
    Finsupp.single_left_inj, eq_comm (a := (0 : σ →₀ ℕ))]

/-- An exponent of degree at most `2` is the sum of two exponents of degree at most `1`. -/
private theorem exists_eq_linearExponent_add {α : σ →₀ ℕ} (hα : α.degree ≤ 2) :
    ∃ a b : Option σ, α = linearExponent a + linearExponent b := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset α) ≤ 2 := by
    rwa [Finsupp.card_toMultiset]
  rw [← Finsupp.toMultiset_toFinsupp α]
  interval_cases h : Multiset.card (Finsupp.toMultiset α)
  · exact ⟨none, none, by simp [Multiset.card_eq_zero.1 h, linearExponent]⟩
  · obtain ⟨i, hi⟩ := Multiset.card_eq_one.1 h
    exact ⟨some i, none, by simp [hi, linearExponent]⟩
  · obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.1 h
    refine ⟨some i, some j, ?_⟩
    rw [hij, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.toFinsupp_add]
    simp [linearExponent]

/-- A polynomial of total degree at most `2` is `∑_{a, b} U_{ab} y_a y_b` for some matrix `U`, where
`y_none = 1` and `y_(some j) = xⱼ`. -/
private theorem exists_eq_sum_monomial_linearExponent [Fintype σ] {R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : f.totalDegree ≤ 2) :
    ∃ U : Matrix (Option σ) (Option σ) R,
      f = ∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (U a b) := by
  have hmem : f ∈ Submodule.span R (Set.range fun p : Option σ × Option σ ↦
      monomial (linearExponent p.1 + linearExponent p.2) (1 : R)) := by
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    obtain ⟨a, b, rfl⟩ := exists_eq_linearExponent_add ((le_totalDegree hα).trans hf)
    rw [← mul_one (f.coeff _), ← smul_eq_mul, ← smul_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  refine ⟨fun a b ↦ c (a, b), ?_⟩
  rw [← hc, Fintype.sum_prod_type]
  simp [smul_monomial]

/-- The value of `y_a y_b` at `x`, where `y_none = 1` and `y_(some j) = xⱼ`. -/
private theorem eval_monomial_linearExponent_add (x : σ → ℝ) (a b : Option σ) (c : ℝ) :
    eval x (monomial (linearExponent a + linearExponent b) c) = c * a.elim 1 x * b.elim 1 x := by
  rw [eval_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]), mul_assoc]
  rcases a with _ | i <;> rcases b with _ | j <;> simp [linearExponent]

/-- **Nonnegative polynomials of degree at most two are sums of squares**, in finitely many
variables. -/
private theorem isSumSq_of_totalDegree_le_two_of_finite [Finite σ] {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 2) (hnn : ∀ x : σ → ℝ, 0 ≤ eval x f) : IsSumSq f := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨U, hU⟩ := exists_eq_sum_monomial_linearExponent hf
  -- The symmetric part `G` of `U` still represents `f`.
  set G : Matrix (Option σ) (Option σ) ℝ := (2⁻¹ : ℝ) • (U + Uᵀ)
  have hfG : f = ∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (G a b) := by
    have hT : ∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (Uᵀ a b) =
        ∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (U a b) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [add_comm, transpose_apply]
    calc f = (2⁻¹ : ℝ) • (∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (U a b) +
          ∑ a, ∑ b, monomial (linearExponent a + linearExponent b) (Uᵀ a b)) := by
          rw [hT, ← hU]
          module
      _ = _ := by
          simp_rw [← sum_add_distrib, ← map_add, smul_sum, smul_monomial]
          simp only [G, Matrix.smul_apply, Matrix.add_apply]
  -- At `v` with `v none = 1`, the quadratic form of `G` is `f` evaluated at `v ∘ some`.
  have hG : G.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg_of_apply_eq_one (.ext fun a b ↦ by simp [G, add_comm])
      none fun v hv ↦ ?_
    have hva (a : Option σ) : a.elim 1 (v ∘ some) = v a := by cases a <;> simp [hv]
    have := hnn (v ∘ some)
    simp only [hfG, eval_sum, eval_monomial_linearExponent_add, hva] at this
    convert this using 1
    simp only [dotProduct, mulVec, star_trivial, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  -- Transport `G` to the finite set of exponents `M` and apply the Gram matrix criterion.
  set M : Finset (σ →₀ ℕ) := univ.image linearExponent
  let e : Option σ ≃ M := .ofBijective (fun a ↦ ⟨linearExponent a, mem_image_of_mem _ (mem_univ a)⟩)
    ⟨fun a b h ↦ linearExponent_injective (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hα
      exact ⟨a, rfl⟩⟩
  -- `e` sends `a` to `linearExponent a` by construction.
  have he (a : Option σ) : (e a : σ →₀ ℕ) = linearExponent a := rfl
  obtain ⟨m, q, -, hq⟩ := (exists_sum_sq_iff_exists_posSemidef f M).2
    ⟨G.submatrix e.symm e.symm, hG.submatrix _, by
      rw [hfG]
      refine Fintype.sum_equiv e _ _ fun a ↦ Fintype.sum_equiv e _ _ fun b ↦ ?_
      simp only [submatrix_apply, Equiv.symm_apply_apply, he]⟩
  exact hq ▸ IsSumSq.sum_sq _ _

/-- **Nonnegative polynomials of degree at most two are sums of squares** (Reznick 2000, §3a): a
real polynomial of total degree at most `2` that is nonnegative on `σ → ℝ` is a sum
of squares of polynomials. -/
theorem isSumSq_of_totalDegree_le_two {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2)
    (hnn : ∀ x : σ → ℝ, 0 ≤ eval x f) : IsSumSq f := by
  classical
  obtain ⟨s, g, rfl⟩ := exists_finset_rename f
  have hg : g.totalDegree ≤ 2 := by
    have h := weightedTotalDegree_rename_of_injective (w := 1) (P := g) Subtype.val_injective
    rw [Pi.one_comp, weightedTotalDegree_one, weightedTotalDegree_one] at h
    exact h ▸ hf
  -- `g` is nonnegative, extending a point of `s → ℝ` by zero.
  have hgnn (x : s → ℝ) : 0 ≤ eval x g := by
    have hx : (fun i : σ ↦ if h : i ∈ s then x ⟨i, h⟩ else 0) ∘ (Subtype.val : s → σ) = x :=
      funext fun i ↦ by simp
    simpa only [eval_rename, hx] using hnn fun i ↦ if h : i ∈ s then x ⟨i, h⟩ else 0
  exact (isSumSq_of_totalDegree_le_two_of_finite hg hgnn).map (rename Subtype.val)

end MvPolynomial
