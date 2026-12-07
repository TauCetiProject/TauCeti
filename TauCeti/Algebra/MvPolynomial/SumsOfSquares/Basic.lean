/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Algebra.MvPolynomial.Support

/-!
# Gram matrices of sums of squares of polynomials

A real polynomial `f` in the variables `σ` is a sum of squares of polynomials whose exponents lie
in a finite set `M` exactly when `f = ∑_{α, β ∈ M} Q_{αβ} x^{α+β}` for a positive semidefinite
real matrix `Q` indexed by `M`, a *Gram matrix* of `f`
(`MvPolynomial.exists_sum_sq_iff_exists_posSemidef`). The criterion turns the question whether `f`
is a sum of squares with exponents in `M` into one about matrices: whether some positive
semidefinite matrix represents `f` in this way.

Both directions rest on one identity, valid over any commutative semiring: the sum over `i` of the
squares of `∑_{α ∈ t} c_{iα} x^{e α}` is `∑_{α, β ∈ t} (∑ᵢ c_{iα} c_{iβ}) x^{e α + e β}`
(`MvPolynomial.sum_sq_sum_monomial`). So a family of squares has the Gram matrix `Cᴴ C` (which is
`Cᵀ C` over `ℝ`), where `C` is the matrix of the coefficients of its members; conversely a positive
semidefinite `Q` is a sum `∑ₖ vₖ vₖᵀ` (Mathlib's `Matrix.posSemidef_iff_eq_sum_vecMulVec`), and `f`
is then the sum of the squares of the polynomials `∑_{α ∈ M} vₖ(α) x^α`.

## Main results

* `MvPolynomial.sum_sq_sum_monomial`: the Gram expansion of a sum of squares of sums of monomials.
* `MvPolynomial.exists_sum_sq_iff_exists_posSemidef`: the Gram matrix criterion.

## References

* M. D. Choi, T. Y. Lam and B. Reznick, *Sums of squares of real polynomials*, in *K-theory and
  algebraic geometry: connections with quadratic forms and division algebras*, Proc. Sympos. Pure
  Math. 58.2 (1995), 103–126.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §5b.
-/

public section

open Finset Matrix

namespace MvPolynomial

variable {σ : Type*}

/-- The Gram expansion of a sum of squares: the sum over `i ∈ s` of the squares of the polynomials
`∑ α ∈ t, monomial (e α) (c i α)` is
`∑ α ∈ t, ∑ β ∈ t, monomial (e α + e β) (∑ i ∈ s, c i α * c i β)`. -/
theorem sum_sq_sum_monomial {R ι κ : Type*} [CommSemiring R] (s : Finset ι) (t : Finset κ)
    (e : κ → σ →₀ ℕ) (c : ι → κ → R) :
    ∑ i ∈ s, (∑ α ∈ t, monomial (e α) (c i α)) ^ 2 =
      ∑ α ∈ t, ∑ β ∈ t, monomial (e α + e β) (∑ i ∈ s, c i α * c i β) := by
  simp_rw [sq, sum_mul_sum, monomial_mul_monomial, map_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)

/-- **The Gram matrix criterion.** A real polynomial `f` is a sum of squares of polynomials whose
exponents lie in a finite set `M` if and only if `f = ∑_{α, β ∈ M} Q_{αβ} x^{α + β}` for a positive
semidefinite real matrix `Q` indexed by `M` (Choi, Lam and Reznick 1995; Reznick 2000, §5b). -/
theorem exists_sum_sq_iff_exists_posSemidef (f : MvPolynomial σ ℝ) (M : Finset (σ →₀ ℕ)) :
    (∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ), (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2) ↔
      ∃ Q : Matrix M M ℝ, Q.PosSemidef ∧
        f = ∑ α : M, ∑ β : M, monomial ((α : σ →₀ ℕ) + (β : σ →₀ ℕ)) (Q α β) := by
  classical
  constructor
  · rintro ⟨m, q, hq, rfl⟩
    -- Each `q i` is the sum of its monomials with exponents in `M`.
    have hq' (i : Fin m) : q i = ∑ α : M, monomial (α : σ →₀ ℕ) ((q i).coeff α) := by
      rw [sum_coe_sort M fun α ↦ monomial α ((q i).coeff α)]
      exact (support_sum_monomial_coeff (q i)).symm.trans
        (sum_subset (hq i) fun α _ hα ↦ by rw [notMem_support_iff.1 hα, monomial_zero])
    -- The coefficient matrix `C` of the family gives the Gram matrix `Cᵀ C`.
    let C : Matrix (Fin m) M ℝ := Matrix.of fun i α ↦ (q i).coeff α
    refine ⟨Cᴴ * C, posSemidef_conjTranspose_mul_self C, ?_⟩
    calc ∑ i, q i ^ 2
        = ∑ i, (∑ α : M, monomial (α : σ →₀ ℕ) ((q i).coeff α)) ^ 2 :=
          sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hq' i)
      _ = _ := by
          rw [sum_sq_sum_monomial]
          simp [C, Matrix.mul_apply]
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hQ
    refine ⟨m, fun i ↦ ∑ α : M, monomial (α : σ →₀ ℕ) (v i α), fun i ↦ ?_, ?_⟩
    · refine (support_sum_monomial_subset _ _ _).trans fun x hx ↦ ?_
      obtain ⟨α, -, rfl⟩ := mem_image.1 hx
      exact α.property
    · rw [sum_sq_sum_monomial]
      simp [Matrix.sum_apply, vecMulVec_apply]

end MvPolynomial
