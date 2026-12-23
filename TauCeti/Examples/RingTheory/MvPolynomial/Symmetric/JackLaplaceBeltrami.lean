/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.RingTheory.MvPolynomial.Symmetric.LeadingTerm
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# The Jack polynomials of degree two as eigenfunctions of `D(α)`

Worked checks of Stanley's Laplace–Beltrami operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`) on
the symmetric polynomials of degree two in `N` variables `x₀, …, x_{N-1}`, over a commutative
ring. In degree two the monomial symmetric polynomials are `m_(2) = p₂ = ∑ᵢ xᵢ²` and
`m_(1,1) = e₂ = ∑_{i < j} xᵢ xⱼ`, and

* `D(α) m_(2) = (α + 2(N - 1)) m_(2) + 2 m_(1,1)` and `D(α) m_(1,1) = (2(N - 1) - 1) m_(1,1)`
  (`TauCeti.Examples.laplaceBeltrami_psum_two`, `TauCeti.Examples.laplaceBeltrami_esymm_two`).
  The diagonal coefficients agree with the general value `α n(λ') - n(λ) + (N - 1) |λ|` of
  `TauCeti.Jack.exists_sum_smul_msymm_eq_laplaceBeltrami_msymm`, and `2` is the one off-diagonal
  coefficient. So `m_(1,1)` is an eigenfunction for every `α`, as `P_(1,1)^(α) = m_(1,1)`
  requires.
* `P_(2)^(α) = m_(2) + (2 / (α + 1)) m_(1,1)` is an eigenfunction whenever `α + 1` is invertible.
  When `N ≥ 2`, `m_(2) + c m_(1,1)` is an eigenfunction if and only if `(α + 1) c = 2`
  (`TauCeti.Examples.laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul_iff`). The denominator
  `α + 1` is regular at `α = 2`, where `P_(2)^(2) = m_(2) + (2 / 3) m_(1,1)`, but at `α = -1`, in
  any ring in which `2 ≠ 0`, no eigenfunction of this shape exists.
* The integral forms `J_(2)^(α) = p₁² + α p₂ = (α + 1) P_(2)^(α)` and
  `J_(1,1)^(α) = p₁² - p₂ = 2 P_(1,1)^(α)` are eigenfunctions for every `α`, with no denominators
  (`TauCeti.Examples.laplaceBeltrami_psum_one_sq_add_smul_psum_two`,
  `TauCeti.Examples.laplaceBeltrami_psum_one_sq_sub_psum_two`). The factors `α + 1` and `2` are
  the normalisations `c_λ(α) = ∏_{s ∈ λ} (α a(s) + l(s) + 1)` of `(2)` and `(1, 1)`. At `α = -1`
  the two integral forms coincide.

The eigenfunction property of `m_(1,1)` is first proved over `ℤ[X]` at `α = X`, where it is half of
that of `J_(1,1)`, and then specialised along `X ↦ α`, since `D(α)` commutes with coefficient ring
maps (`TauCeti.Jack.laplaceBeltrami_map`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, and §10, for the Jack polynomials `P_λ^(α)` and `J_λ^(α)`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, Theorem 3.1 for the operator `D(α)` and its eigenvalues, and Theorem 5.6 for
  the normalisation `J_λ^(α) = c_λ(α) P_λ^(α)`.
-/

public section

namespace TauCeti.Examples

open MvPolynomial Finset TauCeti.Jack

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Summing `f i + f j` over the pairs `i < j` of `Fin N` counts each `f i` once for each of the
other `N - 1` indices. -/
private theorem sum_sum_Ioi_add_eq_sub_one_mul (f : Fin N → R) :
    ∑ i, ∑ j ∈ Ioi i, (f i + f j) = ((N : R) - 1) * ∑ i, f i := by
  rcases N with _ | n
  · simp
  · rw [Finset.sum_sum_Ioi_add, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- `D(α) f` from the values `d i` of its second Hasse derivatives and the divided differences
`g i j` of its pairs `i < j`. -/
private theorem laplaceBeltrami_eq_of_hasseDeriv_of_demazure (α : R) {f : MvPolynomial (Fin N) R}
    {d : Fin N → MvPolynomial (Fin N) R} {g : Fin N → Fin N → MvPolynomial (Fin N) R}
    (hd : ∀ i, hasseDeriv (Finsupp.single i 2) f = d i)
    (hg : ∀ i j (h : i ≠ j), demazure R h (X i ^ 2 * pderiv i f) = g i j) :
    laplaceBeltrami α f = α • ∑ i, X i ^ 2 * d i + ∑ i, ∑ j ∈ Ioi i, g i j := by
  rw [laplaceBeltrami_apply]
  simp_rw [hd]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
  have hij := (mem_Ioi.1 hj).ne
  exact (dite_eq_right hij).trans (hg i j hij)

private theorem hasseDeriv_single_two_psum_two (i : Fin N) :
    hasseDeriv (Finsupp.single i 2) (psum (Fin N) R 2) = 1 := by
  rw [psum, map_sum, sum_eq_single i (fun k _ hk ↦ ?_) (by simp), X_pow_eq_monomial,
    hasseDeriv_monomial]
  · simp
  · rw [X_pow_eq_monomial, hasseDeriv_monomial]
    simp [hk.symm]

private theorem hasseDeriv_single_two_psum_one_sq (i : Fin N) :
    hasseDeriv (Finsupp.single i 2) (psum (Fin N) R 1 ^ 2) = 1 := by
  classical
  have h₀ : hasseDeriv (Finsupp.single i 2) (psum (Fin N) R 1) = 0 := by
    simp [psum_one, Finsupp.single_eq_single_iff]
  -- Write `p₁² = ∑ₖ p₁ xₖ` and apply the Leibniz rule for multiplication by `xₖ`.
  rw [sq]
  nth_rw 2 [psum_one]
  rw [mul_sum, map_sum, sum_eq_single i (fun k _ hk ↦ ?_) (by simp), hasseDeriv_mul_X, h₀]
  · simp [psum_one, ← Finsupp.single_tsub, Finsupp.single_eq_single_iff]
  · rw [hasseDeriv_mul_X, h₀]
    simp [hk.symm]

/-- `D(α) p₂ = (α + 2(N - 1) - 1) p₂ + p₁²`, in power sums. -/
private theorem laplaceBeltrami_psum_two_eq_add_psum_one_sq (α : R) :
    laplaceBeltrami α (psum (Fin N) R 2) =
      (α + 2 * ((N : R) - 1) - 1) • psum (Fin N) R 2 + psum (Fin N) R 1 ^ 2 := by
  -- The pair `i < j` contributes `Δᵢⱼ (2 xᵢ³) = 2 (xᵢ² + xᵢ xⱼ + xⱼ²)`.
  have hpair (i j : Fin N) (h : i ≠ j) : demazure R h (X i ^ 2 * pderiv i (psum (Fin N) R 2)) =
      2 * (X i ^ 2 + X j ^ 2) + 2 * (X i * X j) := by
    rw [pderiv_psum, show X i ^ 2 * (((2 : ℕ) : MvPolynomial (Fin N) R) * X i ^ (2 - 1)) =
      X i ^ 3 + X i ^ 3 by push_cast; ring, map_add, demazure_X_left_pow]
    simp only [sum_range_succ, sum_range_zero]
    ring
  -- `p₁² = p₂ + 2 ∑_{i < j} xᵢ xⱼ`.
  have hsq : psum (Fin N) R 1 ^ 2 =
      psum (Fin N) R 2 + 2 * ∑ i, ∑ j ∈ Ioi i, (X i * X j : MvPolynomial (Fin N) R) := by
    rw [psum_one, psum, sq, sum_mul_sum_eq_sum_add_sum_filter_lt, mul_sum]
    simp_rw [filter_lt_eq_Ioi, mul_sum, sq]
    congr 1
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [laplaceBeltrami_eq_of_hasseDeriv_of_demazure α hasseDeriv_single_two_psum_two hpair]
  simp_rw [mul_one]
  rw [show ∑ i : Fin N, ∑ j ∈ Ioi i, (2 * (X i ^ 2 + X j ^ 2) + 2 * (X i * X j)) =
      2 * ∑ i : Fin N, ∑ j ∈ Ioi i, (X i ^ 2 + X j ^ 2) +
        2 * ∑ i : Fin N, ∑ j ∈ Ioi i, (X i * X j : MvPolynomial (Fin N) R) by
      simp only [mul_add, mul_sum, sum_add_distrib],
    sum_sum_Ioi_add_eq_sub_one_mul, hsq, ← psum]
  simp only [smul_eq_C_mul, map_sub, map_add, map_mul, map_natCast, map_ofNat, map_one]
  ring

/-- `D(α) p₁² = α p₂ + 2(N - 1) p₁²`. -/
private theorem laplaceBeltrami_psum_one_sq (α : R) :
    laplaceBeltrami α (psum (Fin N) R 1 ^ 2) =
      α • psum (Fin N) R 2 + (2 * ((N : R) - 1)) • psum (Fin N) R 1 ^ 2 := by
  -- The pair `i < j` contributes `Δᵢⱼ (2 p₁ xᵢ²) = 2 p₁ (xᵢ + xⱼ)`.
  have hpair (i j : Fin N) (h : i ≠ j) :
      demazure R h (X i ^ 2 * pderiv i (psum (Fin N) R 1 ^ 2)) =
        2 * psum (Fin N) R 1 * (X i + X j) := by
    rw [show X i ^ 2 * pderiv i (psum (Fin N) R 1 ^ 2) = psum (Fin N) R 1 * (X i ^ 2 + X i ^ 2) by
        simp only [pderiv_pow, pderiv_psum]; push_cast; ring,
      demazure_mul_of_rename_eq h (psum_isSymmetric (Fin N) R 1 _), map_add, demazure_X_left_sq]
    ring
  rw [laplaceBeltrami_eq_of_hasseDeriv_of_demazure α hasseDeriv_single_two_psum_one_sq hpair]
  simp_rw [mul_one, ← mul_sum]
  rw [sum_sum_Ioi_add_eq_sub_one_mul]
  simp only [psum, pow_one, smul_eq_C_mul, map_sub, map_mul, map_natCast, map_ofNat, map_one]
  ring

/-- **`J_(2)^(α) = p₁² + α p₂` is an eigenfunction of `D(α)`**, with eigenvalue `α + 2(N - 1)`,
over any commutative ring. -/
theorem laplaceBeltrami_psum_one_sq_add_smul_psum_two (α : R) :
    laplaceBeltrami α (psum (Fin N) R 1 ^ 2 + α • psum (Fin N) R 2) =
      (α + 2 * ((N : R) - 1)) • (psum (Fin N) R 1 ^ 2 + α • psum (Fin N) R 2) := by
  rw [map_add, map_smul, laplaceBeltrami_psum_one_sq, laplaceBeltrami_psum_two_eq_add_psum_one_sq]
  module

/-- **`J_(1,1)^(α) = p₁² - p₂` is an eigenfunction of `D(α)`**, with eigenvalue `2(N - 1) - 1`,
over any commutative ring. -/
theorem laplaceBeltrami_psum_one_sq_sub_psum_two (α : R) :
    laplaceBeltrami α (psum (Fin N) R 1 ^ 2 - psum (Fin N) R 2) =
      (2 * ((N : R) - 1) - 1) • (psum (Fin N) R 1 ^ 2 - psum (Fin N) R 2) := by
  rw [map_sub, laplaceBeltrami_psum_one_sq, laplaceBeltrami_psum_two_eq_add_psum_one_sq]
  module

/-- **`P_(1,1)^(α) = m_(1,1) = e₂` is an eigenfunction of `D(α)`**, with eigenvalue `2(N - 1) - 1`,
over any commutative ring. -/
theorem laplaceBeltrami_esymm_two (α : R) :
    laplaceBeltrami α (esymm (Fin N) R 2) = (2 * ((N : R) - 1) - 1) • esymm (Fin N) R 2 := by
  -- Over `ℤ[X]`, where `2` is cancellable, `e₂` is half of `J_(1,1)^(X) = 2 e₂`.
  have key : laplaceBeltrami (Polynomial.X : Polynomial ℤ) (esymm (Fin N) (Polynomial ℤ) 2) =
      (2 * ((N : Polynomial ℤ) - 1) - 1) • esymm (Fin N) (Polynomial ℤ) 2 := by
    have hJ : psum (Fin N) (Polynomial ℤ) 1 ^ 2 - psum (Fin N) (Polynomial ℤ) 2 =
        (2 : Polynomial ℤ) • esymm (Fin N) (Polynomial ℤ) 2 := by
      rw [psum_one_sq, add_sub_cancel_left, smul_eq_C_mul, map_ofNat]
    have h := laplaceBeltrami_psum_one_sq_sub_psum_two (N := N) (Polynomial.X : Polynomial ℤ)
    rw [hJ, map_smul, smul_comm] at h
    exact smul_right_injective _ (two_ne_zero (α := Polynomial ℤ)) h
  -- Specialise along `ℤ[X] → R`, `X ↦ α`.
  have h := congrArg (map (Polynomial.eval₂RingHom (Int.castRingHom R) α)) key
  rw [← laplaceBeltrami_map, map_esymm, smul_eq_C_mul, map_mul, map_C, map_esymm] at h
  simpa [smul_eq_C_mul] using h

/-- **`D(α)` on `m_(2) = p₂`**: `D(α) m_(2) = (α + 2(N - 1)) m_(2) + 2 m_(1,1)`, where
`m_(1,1) = e₂`. -/
theorem laplaceBeltrami_psum_two (α : R) :
    laplaceBeltrami α (psum (Fin N) R 2) =
      (α + 2 * ((N : R) - 1)) • psum (Fin N) R 2 + (2 : R) • esymm (Fin N) R 2 := by
  rw [laplaceBeltrami_psum_two_eq_add_psum_one_sq, psum_one_sq, smul_eq_C_mul _ (2 : R), map_ofNat]
  module

/-- `D(α) (m_(2) + c m_(1,1)) = (α + 2(N - 1)) m_(2) + (2 + c (2(N - 1) - 1)) m_(1,1)`. -/
theorem laplaceBeltrami_psum_two_add_smul_esymm_two (α c : R) :
    laplaceBeltrami α (psum (Fin N) R 2 + c • esymm (Fin N) R 2) =
      (α + 2 * ((N : R) - 1)) • psum (Fin N) R 2 +
        (2 + c * (2 * ((N : R) - 1) - 1)) • esymm (Fin N) R 2 := by
  rw [map_add, map_smul, laplaceBeltrami_psum_two, laplaceBeltrami_esymm_two]
  module

/-- **`P_(2)^(α)` is an eigenfunction of `D(α)`**: if `(α + 1) c = 2`, then `m_(2) + c m_(1,1)`
is an eigenfunction of `D(α)` with eigenvalue `α + 2(N - 1)`. -/
theorem laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul {α c : R} (h : (α + 1) * c = 2) :
    laplaceBeltrami α (psum (Fin N) R 2 + c • esymm (Fin N) R 2) =
      (α + 2 * ((N : R) - 1)) • (psum (Fin N) R 2 + c • esymm (Fin N) R 2) := by
  rw [laplaceBeltrami_psum_two_add_smul_esymm_two, smul_add, smul_smul]
  congr 2
  linear_combination -h

private theorem coeff_single_psum_two (n : ℕ) :
    (psum (Fin (n + 2)) R 2).coeff (Finsupp.single 0 2) = 1 := by
  simp [psum, coeff_X_pow, Finsupp.single_eq_single_iff]

private theorem coeff_single_add_single_psum_two (n : ℕ) :
    (psum (Fin (n + 2)) R 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
  simp only [psum, coeff_sum, coeff_X_pow]
  refine sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ ?_
  have h₀ := DFunLike.congr_fun h 0
  simp only [add_apply, Finsupp.single_apply, zero_ne_one, ↓reduceIte] at h₀
  split_ifs at h₀
  omega

private theorem coeff_single_esymm_two (n : ℕ) :
    (esymm (Fin (n + 2)) R 2).coeff (Finsupp.single 0 2) = 0 := by
  rw [esymm_eq_sum_monomial, coeff_sum]
  refine sum_eq_zero fun t _ ↦ ?_
  rw [coeff_monomial, ite_eq_right_iff]
  intro h
  have h₀ := DFunLike.congr_fun h 0
  simp only [sum_apply, Finsupp.single_apply, ↓reduceIte, sum_ite_eq] at h₀
  split_ifs at h₀
  omega

private theorem coeff_single_add_single_esymm_two (n : ℕ) :
    (esymm (Fin (n + 2)) R 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
  have h := coeff_esymm_map_X_sum_single (R := R) (subset_univ ({0, 1} : Finset (Fin (n + 2))))
  rw [card_pair (by simp), ← esymm_eq_multiset_esymm] at h
  simpa using h

/-- **The eigenfunctions `m_(2) + c m_(1,1)` of `D(α)`**: in at least two variables,
`m_(2) + c m_(1,1)` is an eigenfunction of `D(α)` with eigenvalue `ν` if and only if
`ν = α + 2(N - 1)` and `(α + 1) c = 2`. So when `α + 1` is invertible, `P_(2)^(α)` is the only such
eigenfunction, and when `α + 1 = 0` and `2 ≠ 0` there is none. -/
theorem laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul_iff (hN : 2 ≤ N) (α c ν : R) :
    laplaceBeltrami α (psum (Fin N) R 2 + c • esymm (Fin N) R 2) =
        ν • (psum (Fin N) R 2 + c • esymm (Fin N) R 2) ↔
      ν = α + 2 * ((N : R) - 1) ∧ (α + 1) * c = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨rfl, h⟩
    exact laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul h
  -- Compare the coefficients of `x₀²` and of `x₀ x₁`.
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [laplaceBeltrami_psum_two_add_smul_esymm_two] at h
  have h₁ := congrArg (fun p ↦ p.coeff (Finsupp.single 0 2)) h
  have h₂ := congrArg (fun p ↦ p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  simp only [smul_add, smul_eq_C_mul, ← mul_assoc, ← map_mul, AddMonoidAlgebra.coeff_add,
    add_apply, coeff_C_mul, coeff_single_psum_two, coeff_single_add_single_psum_two,
    coeff_single_esymm_two, coeff_single_add_single_esymm_two] at h₁ h₂
  exact ⟨by linear_combination -h₁, by linear_combination -h₂ + c * h₁⟩

/-- `P_(2)^(α) = m_(2) + (2 / (α + 1)) m_(1,1)` over a field in which `α ≠ -1`. -/
example {F : Type*} [Field F] {α : F} (hα : α + 1 ≠ 0) :
    laplaceBeltrami α (psum (Fin N) F 2 + (2 / (α + 1)) • esymm (Fin N) F 2) =
      (α + 2 * ((N : F) - 1)) • (psum (Fin N) F 2 + (2 / (α + 1)) • esymm (Fin N) F 2) :=
  laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul (mul_div_cancel₀ 2 hα)

/-- At `α = 2`, the zonal case, `P_(2)^(2) = m_(2) + (2 / 3) m_(1,1)`. -/
example : laplaceBeltrami (2 : ℚ) (psum (Fin N) ℚ 2 + (2 / 3 : ℚ) • esymm (Fin N) ℚ 2) =
    (2 * (N : ℚ)) • (psum (Fin N) ℚ 2 + (2 / 3 : ℚ) • esymm (Fin N) ℚ 2) := by
  rw [laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul (by norm_num)]
  congr 1
  ring

/-- At `α = -1`, in at least two variables and in a ring in which `2 ≠ 0`, no eigenfunction of
`D(α)` has the form `m_(2) + c m_(1,1)`: the coefficient `2 / (α + 1)` of `P_(2)^(α)` has a pole. -/
example (hN : 2 ≤ N) (h₂ : (2 : R) ≠ 0) :
    ¬ ∃ c ν : R, laplaceBeltrami (-1) (psum (Fin N) R 2 + c • esymm (Fin N) R 2) =
      ν • (psum (Fin N) R 2 + c • esymm (Fin N) R 2) := by
  rintro ⟨c, ν, h⟩
  have := ((laplaceBeltrami_psum_two_add_smul_esymm_two_eq_smul_iff hN (-1) c ν).1 h).2
  exact h₂ (by simpa using this.symm)

/-- `J_(2)^(α) = c_(2)(α) P_(2)^(α)` with `c_(2)(α) = α + 1`: if `(α + 1) c = 2`, then
`(α + 1) (m_(2) + c m_(1,1)) = p₁² + α p₂`. -/
example {α c : R} (h : (α + 1) * c = 2) :
    (α + 1) • (psum (Fin N) R 2 + c • esymm (Fin N) R 2) =
      psum (Fin N) R 1 ^ 2 + α • psum (Fin N) R 2 := by
  rw [psum_one_sq, smul_add, smul_smul, h, smul_eq_C_mul _ (2 : R), map_ofNat]
  module

/-- `J_(1,1)^(α) = c_(1,1)(α) P_(1,1)^(α)` with `c_(1,1)(α) = 2`: `2 m_(1,1) = p₁² - p₂`. -/
example : (2 : R) • esymm (Fin N) R 2 = psum (Fin N) R 1 ^ 2 - psum (Fin N) R 2 := by
  rw [psum_one_sq, smul_eq_C_mul, map_ofNat]
  ring

/-- At `α = -1` the integral forms `J_(2)^(α)` and `J_(1,1)^(α)` coincide. -/
example : psum (Fin N) R 1 ^ 2 + (-1 : R) • psum (Fin N) R 2 =
    psum (Fin N) R 1 ^ 2 - psum (Fin N) R 2 := by
  rw [neg_one_smul, sub_eq_add_neg]

end TauCeti.Examples
