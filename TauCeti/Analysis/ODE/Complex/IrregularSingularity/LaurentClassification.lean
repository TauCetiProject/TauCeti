/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal meromorphic classification of diagonal normal forms

A linear system `z^(r+1) Y′ = A(z) Y` at an irregular singular point of Poincaré rank `r` has,
when the eigenvalues of `A(0)` are distinct, a formal normal form `diag(Λ₁, …, Λₙ)` with
polynomials `Λⱼ` of degree at most `r`. A gauge transformation `T` over the Laurent series carries
the system with matrix `B` to the one with matrix `A` when `X^(r+1) T′ = A T - T B`. This file
determines when two diagonal normal forms are related by an invertible gauge transformation over
the Laurent series, and which gauge transformations carry a normal form to itself.

For diagonal matrices the gauge equation splits into the scalar equations
`X^(r+1) t′ = c t` with `c = Λᵢ - Λ'ⱼ`. Comparing the coefficients of lowest order in this equation
gives everything: if `t` has order `v` and leading coefficient `a`, and `c` has no coefficient below
`Xᵏ` with `k ≤ r`, then `cₖ a` is `v a` for `k = r` and `0` for `k < r`.

The classification holds over any integral domain, in any characteristic. The description of the
isotropy holds over any commutative ring `R` without additive torsion, in particular over every
commutative `ℂ`-algebra, when `r ≥ 1` and the differences `Λᵢ(0) - Λⱼ(0)`, `i ≠ j`, are not zero
divisors. For `r = 0` it fails: for `Λ = (0, 1)` the matrix whose only nonzero entry is `X⁻¹`, at
`(0, 1)`, is a gauge transformation of `diag(Λ)` to itself.

## Main definitions

* `TauCeti.laurentNormalForm Λ`: the matrix `diag(Λ₁, …, Λₙ)` over the Laurent series.

## Main results

* `TauCeti.coeff_mul_leadingCoeff_of_laurent_solution`: the comparison of the terms of lowest order
  in `X^(r+1) t′ = c t`.
* `TauCeti.exists_ne_zero_laurent_solution_iff`: over a domain, for a polynomial
  `c` of degree at most `r`, the equation `X^(r+1) t′ = c t` has a nonzero Laurent series solution
  if and only if `c = m X^r` for an integer `m`. The order of such a solution
  is such an `m` (`TauCeti.eq_order_mul_X_pow_of_laurent_solution`).
* `TauCeti.exists_laurent_solution_X_pow_succ`: the bound on the degree is needed, since `exp X`
  solves the equation for `c = X^(r+1)`.
* `TauCeti.formallyEquivalent_iff`: over an integral domain, two normal forms of degree at most `r`
  are related by an invertible gauge transformation over the Laurent series if and only if there is
  a permutation `σ` with `Λᵢ - Λ'_{σ i} = mᵢ X^r` for integers `mᵢ`.
* `TauCeti.laurentNormalForm_isotropy_iff`: for `r ≥ 1`, when the differences `Λᵢ(0) - Λⱼ(0)`,
  `i ≠ j`, are not zero divisors, the gauge transformations of a normal form to itself are the
  constant diagonal matrices.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: the formal invariants, p. 75,
  and the isotropies of a normal form, Definition 3.5.1, p. 91, and p. 92.
-/

public section

open HahnSeries
open scoped LaurentSeries Polynomial PowerSeries

namespace TauCeti

variable {R : Type*}

/-! ### The scalar equation -/

section Scalar

/-- **Lowest-order terms of `X^(r+1) t′ = c t`.** If the power series `c` has no coefficients below
`Xᵏ`, where `k ≤ r`, then for a Laurent series solution `t` the coefficient of `Xᵏ` in `c` times
the leading coefficient of `t` is `0` for `k < r`, and it is the order of `t` times the leading
coefficient for `k = r`. -/
theorem coeff_mul_leadingCoeff_of_laurent_solution [Ring R] {r k : ℕ} {c : R⟦X⟧} {t : R⸨X⸩}
    (h : single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R t = (c : R⸨X⸩) * t)
    (hk : k ≤ r) (hc : ∀ j < k, PowerSeries.coeff j c = 0) :
    PowerSeries.coeff k c * t.leadingCoeff = if k = r then t.order • t.leadingCoeff else 0 := by
  have hc' : ∀ n ∈ (c : R⸨X⸩).support, (k : ℤ) ≤ n := fun n hn ↦ by
    by_contra! hnk
    rw [mem_support, PowerSeries.coeff_coe] at hn
    split_ifs at hn with h0
    · exact hn rfl
    · exact hn (hc _ (by omega))
  have hright : ((c : R⸨X⸩) * t).coeff (k + t.order) = PowerSeries.coeff k c * t.leadingCoeff := by
    rw [coeff_mul_add_of_forall_le hc' fun n hn ↦ order_le_of_coeff_ne_zero hn,
      LaurentSeries.coeff_coe_powerSeries, leadingCoeff_eq]
  have hexp : (k : ℤ) + t.order - (r + 1 : ℕ) = t.order - (r - k : ℤ) - 1 := by
    push_cast
    ring
  rw [← hright, ← h, single_pow, one_pow, nsmul_one, coeff_single_mul, one_mul, hexp,
    LaurentSeries.coeff_derivative_sub_one]
  split_ifs with hkr
  · rw [hkr, sub_self, sub_zero, leadingCoeff_eq]
  · rw [coeff_eq_zero_of_lt_order (by omega), smul_zero]

/-- A Laurent series `t` with `X^(r+1) t′ = c t` vanishes when `r ≠ 0` and the constant coefficient
of the power series `c` is not a left zero divisor. -/
theorem eq_zero_of_laurent_solution [Ring R] {r : ℕ} (hr : r ≠ 0) {c : R⟦X⟧} {t : R⸨X⸩}
    (hc : IsLeftRegular (PowerSeries.constantCoeff c))
    (h : single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R t = (c : R⸨X⸩) * t) :
    t = 0 := by
  have h0 := coeff_mul_leadingCoeff_of_laurent_solution h (Nat.zero_le r) (by simp)
  rw [ite_eq_right hr.symm, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  exact leadingCoeff_eq_zero.mp (hc (h0.trans (mul_zero _).symm))

/-- The monomial `Xᵐ` solves `X^(r+1) t′ = m X^r t`, for every integer `m`. -/
theorem single_one_laurent_solution [Ring R] (r : ℕ) (m : ℤ) :
    single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R (single m 1) =
      ((((m : R[X]) * Polynomial.X ^ r : R[X]) : R⟦X⟧) : R⸨X⸩) * single m 1 := by
  rw [← Polynomial.C_eq_intCast, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_X, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow,
    PowerSeries.coe_X, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
    Ring.choose_one_right, C_apply]
  simp only [single_pow, single_mul_single, one_pow, nsmul_one, one_mul, mul_one, zero_add,
    zsmul_one]
  congr 1
  lia

/-- A nonzero Laurent series `t` over a ring without zero divisors solves `X^(r+1) t′ = c t`, with
`c` a polynomial of degree at most `r`, only if `c = m X^r`, where `m` is the order of `t`. -/
theorem eq_order_mul_X_pow_of_laurent_solution [Ring R] [NoZeroDivisors R] {r : ℕ} {c : R[X]}
    (hc : c.natDegree ≤ r) {t : R⸨X⸩} (ht : t ≠ 0)
    (h : single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R t =
      ((c : R⟦X⟧) : R⸨X⸩) * t) :
    c = (t.order : R[X]) * Polynomial.X ^ r := by
  have ha : t.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ht
  have hlow : ∀ k < r, c.coeff k = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h0 := coeff_mul_leadingCoeff_of_laurent_solution h hk.le fun j hj ↦ by
        rw [Polynomial.coeff_coe, ih j hj (hj.trans hk)]
      rw [Polynomial.coeff_coe, ite_eq_right hk.ne] at h0
      exact (mul_eq_zero.mp h0).resolve_right ha
  have htop : c.coeff r = t.order := by
    have h0 := coeff_mul_leadingCoeff_of_laurent_solution h le_rfl fun j hj ↦ by
      rw [Polynomial.coeff_coe, hlow j hj]
    rw [Polynomial.coeff_coe, ite_eq_left rfl, zsmul_eq_mul] at h0
    exact mul_right_cancel₀ ha h0
  ext k
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [hk, htop]
  · rcases lt_or_gt_of_ne hk with hk | hk
    · exact hlow k hk
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hc.trans_lt hk)

/-- **Laurent solutions of a scalar equation.** Over a domain, commutative or not, the
equation `X^(r+1) t′ = c t`, with `c` a polynomial of degree at most `r`, has a nonzero Laurent
series solution if and only if `c = m X^r` for an integer `m`. -/
theorem exists_ne_zero_laurent_solution_iff [Ring R] [IsDomain R] {r : ℕ} (c : R[X])
    (hc : c.natDegree ≤ r) :
    (∃ t : R⸨X⸩, t ≠ 0 ∧ single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R t =
        ((c : R⟦X⟧) : R⸨X⸩) * t) ↔
      ∃ m : ℤ, c = (m : R[X]) * Polynomial.X ^ r := by
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t.order, eq_order_mul_X_pow_of_laurent_solution hc ht h⟩, ?_⟩
  rintro ⟨m, rfl⟩
  exact ⟨single m 1, single_ne_zero (one_ne_zero (α := R)), single_one_laurent_solution r m⟩

/-- The bound on the degree of `c` in `TauCeti.exists_ne_zero_laurent_solution_iff` is needed:
over a nontrivial `ℚ`-algebra, `t = exp X` is a nonzero solution of `X^(r+1) t′ = X^(r+1) t`. -/
theorem exists_laurent_solution_X_pow_succ [CommRing R] [Nontrivial R] [Algebra ℚ R] (r : ℕ) :
    ∃ t : R⸨X⸩, t ≠ 0 ∧ single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R t =
      (((Polynomial.X ^ (r + 1) : R[X]) : R⟦X⟧) : R⸨X⸩) * t := by
  refine ⟨(PowerSeries.exp R : R⸨X⸩), fun h ↦ ?_, ?_⟩
  · have h0 := congrArg (fun f : R⸨X⸩ ↦ f.coeff ((0 : ℕ) : ℤ)) h
    simp only [LaurentSeries.coeff_coe_powerSeries] at h0
    simp at h0
  · rw [← PowerSeries.coe_derivative, PowerSeries.derivative_exp, Polynomial.coe_pow,
      Polynomial.coe_X, PowerSeries.coe_pow, PowerSeries.coe_X]

end Scalar

/-! ### Diagonal normal forms -/

section Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The diagonal normal form `diag(Λ₁, …, Λₙ)`, with polynomial entries, as a matrix of Laurent
series. -/
noncomputable def laurentNormalForm [Semiring R] (Λ : ι → R[X]) : Matrix ι ι R⸨X⸩ :=
  Matrix.diagonal fun i ↦ ((Λ i : R⟦X⟧) : R⸨X⸩)

/-- The normal form `laurentNormalForm Λ` is the diagonal matrix of the Laurent series `Λᵢ`. -/
theorem laurentNormalForm_def [Semiring R] (Λ : ι → R[X]) :
    laurentNormalForm Λ = Matrix.diagonal fun i ↦ ((Λ i : R⟦X⟧) : R⸨X⸩) := (rfl)

/-- The diagonal entries of `laurentNormalForm Λ` are the `Λᵢ`. -/
@[simp]
theorem laurentNormalForm_apply_eq [Semiring R] (Λ : ι → R[X]) (i : ι) :
    laurentNormalForm Λ i i = ((Λ i : R⟦X⟧) : R⸨X⸩) := by
  rw [laurentNormalForm_def, Matrix.diagonal_apply_eq]

/-- The off-diagonal entries of `laurentNormalForm Λ` vanish. -/
theorem laurentNormalForm_apply_ne [Semiring R] (Λ : ι → R[X]) {i j : ι} (h : i ≠ j) :
    laurentNormalForm Λ i j = 0 := by
  rw [laurentNormalForm_def, Matrix.diagonal_apply_ne _ h]

variable [CommRing R] [Fintype ι]

/-- **The gauge equation between diagonal normal forms is entrywise.** The equation
`X^(r+1) T′ = diag(Λ) T - T diag(Λ')` consists of the scalar equations
`X^(r+1) Tᵢⱼ′ = (Λᵢ - Λ'ⱼ) Tᵢⱼ`. -/
theorem laurentNormalForm_gauge_iff {r : ℕ} (Λ Λ' : ι → R[X]) (T : Matrix ι ι R⸨X⸩) :
    single (1 : ℤ) (1 : R) ^ (r + 1) • T.map (LaurentSeries.derivative R) =
        laurentNormalForm Λ * T - T * laurentNormalForm Λ' ↔
      ∀ i j, single (1 : ℤ) (1 : R) ^ (r + 1) * LaurentSeries.derivative R (T i j) =
        (((Λ i - Λ' j : R[X]) : R⟦X⟧) : R⸨X⸩) * T i j := by
  simp only [laurentNormalForm_def, ← Matrix.ext_iff, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, Polynomial.coe_sub,
    PowerSeries.coe_sub, sub_mul, mul_comm (T _ _)]

/-- **Formal meromorphic classification of normal forms.** Over a commutative ring without zero
divisors, for instance an integral domain, two diagonal normal forms with polynomial entries of
degree at most `r` are related by an invertible gauge transformation over the Laurent series,
`X^(r+1) T′ = diag(Λ) T - T diag(Λ')`, if and only if they agree up to a permutation of the indices
and up to integer multiples of `X^r`. -/
theorem formallyEquivalent_iff [NoZeroDivisors R] {r : ℕ} (Λ Λ' : ι → R[X])
    (hΛ : ∀ i, (Λ i).natDegree ≤ r) (hΛ' : ∀ i, (Λ' i).natDegree ≤ r) :
    (∃ T : Matrix ι ι R⸨X⸩, IsUnit T ∧
      single (1 : ℤ) (1 : R) ^ (r + 1) • T.map (LaurentSeries.derivative R) =
        laurentNormalForm Λ * T - T * laurentNormalForm Λ') ↔
      ∃ σ : ι ≃ ι, ∀ i, ∃ m : ℤ, Λ i - Λ' (σ i) = (m : R[X]) * Polynomial.X ^ r := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true ⟨1, isUnit_one, Subsingleton.elim _ _⟩
      ⟨Equiv.refl ι, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  simp only [laurentNormalForm_gauge_iff]
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨σ, hσ⟩ := Matrix.exists_perm_forall_ne_zero_of_det_ne_zero
      ((Matrix.isUnit_iff_isUnit_det T).mp hT).ne_zero
    refine ⟨σ.symm, fun i ↦ ⟨_, eq_order_mul_X_pow_of_laurent_solution
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (hΛ i) (hΛ' _))) (t := T i (σ.symm i)) ?_
      (h i _)⟩⟩
    simpa using hσ (σ.symm i)
  · rintro ⟨σ, hσ⟩
    choose m hm using hσ
    refine ⟨(Matrix.diagonal fun i ↦ single (m i) (1 : R)).submatrix (Equiv.refl ι) σ.symm, ?_,
      fun i j ↦ ?_⟩
    · rw [Matrix.isUnit_submatrix_equiv, Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      rw [← LaurentSeries.val_unitX_zpow]
      exact Units.isUnit _
    · rw [Matrix.submatrix_apply, Equiv.refl_apply]
      obtain ⟨k, rfl⟩ := σ.surjective j
      rw [Equiv.symm_apply_apply]
      rcases eq_or_ne i k with rfl | hik
      · rw [Matrix.diagonal_apply_eq, hm, single_one_laurent_solution]
      · rw [Matrix.diagonal_apply_ne _ hik, map_zero, mul_zero, mul_zero]

/-- **Isotropy of a normal form.** Let `r ≠ 0`, let `R` be a commutative ring without additive
torsion, for instance a commutative `ℂ`-algebra, and let the differences of the constant
coefficients `Λᵢ(0) - Λⱼ(0)`, `i ≠ j`, be no zero divisors, for instance units. Then the matrices
`U` of Laurent series with `X^(r+1) U′ = diag(Λ) U - U diag(Λ)` are exactly the constant diagonal
matrices. -/
theorem laurentNormalForm_isotropy_iff [IsAddTorsionFree R] {r : ℕ} (hr : r ≠ 0) {Λ : ι → R[X]}
    (hΛ : Pairwise fun i j ↦ IsLeftRegular ((Λ i).coeff 0 - (Λ j).coeff 0))
    (U : Matrix ι ι R⸨X⸩) :
    single (1 : ℤ) (1 : R) ^ (r + 1) • U.map (LaurentSeries.derivative R) =
        laurentNormalForm Λ * U - U * laurentNormalForm Λ ↔
      ∃ d : ι → R, U = Matrix.diagonal fun i ↦ HahnSeries.C (d i) := by
  rw [laurentNormalForm_gauge_iff]
  constructor
  · intro h
    have hdiag : ∀ i, ∃ c : R, HahnSeries.C c = U i i := fun i ↦ by
      refine LaurentSeries.derivative_eq_zero_iff_exists_C.mp ?_
      have hi := h i i
      rwa [sub_self, Polynomial.coe_zero, PowerSeries.coe_zero, zero_mul,
        ← LaurentSeries.val_unitX, ← Units.val_pow_eq_pow_val, Units.mul_right_eq_zero] at hi
    choose d hd using hdiag
    refine ⟨d, Matrix.ext fun i j ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, hd]
    · rw [Matrix.diagonal_apply_ne _ hij]
      refine eq_zero_of_laurent_solution hr ?_ (h i j)
      simpa using hΛ hij
  · rintro ⟨d, rfl⟩ i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Matrix.diagonal_apply_ne _ hij]

end Matrix

end TauCeti
