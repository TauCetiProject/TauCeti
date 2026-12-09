/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.AffineMap
import TauCeti.Algebra.MvPolynomial.NewtonPolytope
import TauCeti.Algebra.MvPolynomial.Support
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Analysis.Matrix.GramFactorization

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
semidefinite `Q` is `Bᴴ B` for a *square* matrix `B` indexed by `M`
(`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`), and `f` is then the sum of the `M.card`
squares of the polynomials `∑_{α ∈ M} B_{βα} x^α` for `β ∈ M`
(`MvPolynomial.exists_eq_sum_sq_of_posSemidef`).

Two squares do not suffice in two variables: over a nontrivial formally real commutative ring,
`x² + y² + 1` is not a sum of two squares of polynomials
(`MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`). If `x² + y² + 1 = a² + b²`, Reznick's theorem
on Newton polytopes, in the form of its degree bound
(`MvPolynomial.two_mul_totalDegree_le_totalDegree_sum_sq`), makes `a` and `b` affine; the
coefficients of `1, x, y` in `a` and `b` then form three orthonormal vectors `(aᵢ, bᵢ)` of the
plane, and the determinant of their Gram matrix, the identity matrix, would be `0`.

## Main results

* `MvPolynomial.sum_sq_sum_monomial`: the Gram expansion of a sum of squares of sums of monomials.
* `MvPolynomial.exists_eq_sum_sq_of_posSemidef`: a polynomial with a positive semidefinite Gram
  matrix indexed by `M` is a sum of `M.card` squares of polynomials with exponents in `M`.
* `MvPolynomial.exists_sum_sq_iff_exists_posSemidef`: the Gram matrix criterion.
* `MvPolynomial.X_sq_add_X_sq_add_one_ne_sq_add_sq`: `x² + y² + 1` is not a sum of two squares.

## References

* M. D. Choi, T. Y. Lam and B. Reznick, *Sums of squares of real polynomials*, in *K-theory and
  algebraic geometry: connections with quadratic forms and division algebras*, Proc. Sympos. Pure
  Math. 58.2 (1995), 103–126.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §4a and §5b.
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

/-- A real polynomial `f = ∑_{α, β ∈ M} Q_{αβ} x^{α + β}` with a positive semidefinite matrix `Q`
indexed by a finite set `M` is a sum of exactly `M.card` squares of polynomials whose exponents lie
in `M`, one for each element of `M` (some of them may be `0`) (Choi, Lam and Reznick 1995;
Reznick 2000, §5b). -/
theorem exists_eq_sum_sq_of_posSemidef (f : MvPolynomial σ ℝ) (M : Finset (σ →₀ ℕ))
    {Q : Matrix M M ℝ} (hQ : Q.PosSemidef)
    (hf : f = ∑ α : M, ∑ β : M, monomial ((α : σ →₀ ℕ) + (β : σ →₀ ℕ)) (Q α β)) :
    ∃ q : M → MvPolynomial σ ℝ, (∀ i, (q i).support ⊆ M) ∧ f = ∑ i, q i ^ 2 := by
  classical
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hQ
  refine ⟨fun i ↦ ∑ α : M, monomial (α : σ →₀ ℕ) (B i α), fun i ↦ ?_, ?_⟩
  · refine (support_sum_monomial_subset _ _ _).trans fun x hx ↦ ?_
    obtain ⟨α, -, rfl⟩ := mem_image.1 hx
    exact α.property
  · refine hf.trans ?_
    simpa [Matrix.mul_apply] using
      (sum_sq_sum_monomial univ univ (fun α : M ↦ (α : σ →₀ ℕ)) fun i α ↦ B i α).symm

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
  · rintro ⟨Q, hQ, hf⟩
    -- Reindex the `M.card` squares by `Fin M.card`.
    obtain ⟨q, hq, hfq⟩ := exists_eq_sum_sq_of_posSemidef f M hQ hf
    let e := Fintype.equivFin M
    exact ⟨_, q ∘ e.symm, fun i ↦ hq _, hfq.trans (e.symm.sum_comp fun i ↦ q i ^ 2).symm⟩

section TwoSquares

variable {R : Type*}

/-- **Two squares do not suffice in two variables**: `x² + y² + 1` is not a sum of two squares of
polynomials over a nontrivial formally real commutative ring, such as `ℤ` or `ℝ`. -/
theorem X_sq_add_X_sq_add_one_ne_sq_add_sq [CommRing R] [Nontrivial R] [IsFormallyReal R]
    (a b : MvPolynomial (Fin 2) R) : X 0 ^ 2 + X 1 ^ 2 + 1 ≠ a ^ 2 + b ^ 2 := by
  intro hab
  have hsum : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R) = ∑ i, ![a, b] i ^ 2 := by
    simp [Fin.sum_univ_two, hab]
  -- By Reznick's theorem, `a` and `b` have total degree at most `1`.
  have hdeg (i : Fin 2) : (![a, b] i).totalDegree ≤ 1 := by
    have h₂ : (X 0 ^ 2 + X 1 ^ 2 + 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
      grw [totalDegree_add, totalDegree_add, totalDegree_X_pow, totalDegree_X_pow]; simp
    have := hsum ▸ two_mul_totalDegree_le_totalDegree_sum_sq univ ![a, b] (mem_univ i)
    omega
  -- `a` and `b` are the polynomials of affine functionals `ℓ` and `m` on `R²`.
  obtain ⟨ℓ, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one (hdeg 0)
  obtain ⟨m, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one (hdeg 1)
  set a₀ := ℓ 0
  set a₁ := ℓ.linear (Pi.single 0 1)
  set a₂ := ℓ.linear (Pi.single 1 1)
  set b₀ := m 0
  set b₁ := m.linear (Pi.single 0 1)
  set b₂ := m.linear (Pi.single 1 1)
  have hev (x y : R) :
      x ^ 2 + y ^ 2 + 1 = (a₁ * x + a₂ * y + a₀) ^ 2 + (b₁ * x + b₂ * y + b₀) ^ 2 := by
    simpa [AffineMap.toMvPolynomial_eq_sum, Fin.sum_univ_two] using congrArg (eval ![x, y]) hab
  -- A formally real ring has no `2`-torsion, which replaces the divisions by `2`.
  have h₂ (x : R) (hx : 2 * x = 0) : x = 0 :=
    IsFormallyReal.eq_zero_of_nsmul_eq_zero two_ne_zero (by rwa [two_nsmul, ← two_mul])
  -- The values at `(0, 0)`, `(±1, 0)`, `(0, ±1)` and `(1, 1)` show that the Gram matrix of the
  -- three vectors `(aᵢ, bᵢ)` of `R²` is the identity matrix.
  have h₀₀ := hev 0 0
  have h₁₀ := hev 1 0
  have h₁₀' := hev (-1) 0
  have h₀₁ := hev 0 1
  have h₀₁' := hev 0 (-1)
  have g₀₀ : a₀ ^ 2 + b₀ ^ 2 = 1 := by linear_combination -h₀₀
  have g₁₁ : a₁ ^ 2 + b₁ ^ 2 = 1 :=
    sub_eq_zero.mp <| h₂ _ <| by linear_combination -(h₁₀ + h₁₀') + 2 * h₀₀
  have g₂₂ : a₂ ^ 2 + b₂ ^ 2 = 1 :=
    sub_eq_zero.mp <| h₂ _ <| by linear_combination -(h₀₁ + h₀₁') + 2 * h₀₀
  have g₀₁ : a₀ * a₁ + b₀ * b₁ = 0 := h₂ _ <| h₂ _ <| by linear_combination -(h₁₀ - h₁₀')
  have g₀₂ : a₀ * a₂ + b₀ * b₂ = 0 := h₂ _ <| h₂ _ <| by linear_combination -(h₀₁ - h₀₁')
  have g₁₂ : a₁ * a₂ + b₁ * b₂ = 0 := h₂ _ <| by
    linear_combination -hev 1 1 - g₀₀ - g₁₁ - g₂₂ - 2 * g₀₁ - 2 * g₀₂
  -- The Gram matrix of three vectors of `R²` has determinant `0`.
  have hdet : ∀ e₀₀ e₁₁ e₂₂ e₀₁ e₀₂ e₁₂ : R, a₀ ^ 2 + b₀ ^ 2 = e₀₀ → a₁ ^ 2 + b₁ ^ 2 = e₁₁ →
      a₂ ^ 2 + b₂ ^ 2 = e₂₂ → a₀ * a₁ + b₀ * b₁ = e₀₁ → a₀ * a₂ + b₀ * b₂ = e₀₂ →
      a₁ * a₂ + b₁ * b₂ = e₁₂ →
      e₀₀ * (e₁₁ * e₂₂ - e₁₂ ^ 2) - e₀₁ * (e₀₁ * e₂₂ - e₁₂ * e₀₂) +
        e₀₂ * (e₀₁ * e₁₂ - e₁₁ * e₀₂) = 0 := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    ring
  have := hdet 1 1 1 0 0 0 g₀₀ g₁₁ g₂₂ g₀₁ g₀₂ g₁₂
  norm_num at this

end TwoSquares

end MvPolynomial
