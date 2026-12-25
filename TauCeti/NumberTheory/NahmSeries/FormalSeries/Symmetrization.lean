/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Signed
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Matrix.Block.Diag
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# The product of a formal Nahm series with its image under `q ↦ q⁻¹`

Let `A` be a symmetric integral matrix and `F_A(t, q)` its formal Nahm series
(`TauCeti.formalNahmSeries`). Its coefficients have the denominators `∏ j, (q; q)_{n j}`, so it
cannot be evaluated when `q` is a root of unity. The product `F_A(t, q) F_A(t, q⁻¹)` can: its
coefficients are Laurent polynomials in `q` with integral coefficients,

`F_A(t, q) F_A(t, q⁻¹) = ∑ n, c(n) t ^ n`, with
`c(n) = (-1) ^ (diag(A - 1) ⬝ᵥ n) q ^ (-e(n)) ∏ j, [(A n)_j + A j j - 1, n j]_q`,

where `e(n) = (nᵀ (A - 1) n + diag(A - 1) ⬝ᵥ n) / 2`. The Gaussian binomials
`[r, k]_q` (`TauCeti.signedGaussianBinomial`) can have a negative upper index `r`, and then they
need not vanish.

More generally, let `σ^a` be the `q`-shift `t i ↦ q ^ a i * t i` (`MvPowerSeries.torusScale`). For
an integer vector `a` the product `σ^a F_A(t, q) F_A(t, q⁻¹)` has the same coefficients with upper
indices `(A n)_j + A j j + a j - 1`. This file defines the *symmetrization* `S_a(t, q)` of the
formal Nahm series by these coefficients, for every unit `q` of a commutative ring, and proves the
product formula when every `1 - q ^ n` with `n > 0` is a unit. The recurrences in the shift and the
symmetries below hold for every unit `q`, in particular for roots of unity.

## Main definitions

* `TauCeti.formalNahmSymmetrization A q a`: the series `S_a(t, q)`.

## Main results

* `TauCeti.torusScale_formalNahmSeries_mul_formalNahmSeries_inv`,
  `TauCeti.formalNahmSeries_mul_formalNahmSeries_inv`: the product formulas
  `σ^a F_A(t, q) F_A(t, q⁻¹) = S_a(t, q)` and `F_A(t, q) F_A(t, q⁻¹) = S_0(t, q)`.
  `TauCeti.torusScale_formalNahmSeries_mul_torusScale_formalNahmSeries_inv` shifts both factors, and
  `TauCeti.coeff_formalNahmSeries_mul_formalNahmSeries_one_sub` gives the coefficients of
  `F_A F_{1 - A}`, which is the same product.
* `TauCeti.formalNahmSymmetrization_sub_add_single`,
  `TauCeti.formalNahmSymmetrization_sub_torusScale_add_single`: the recurrences for a shift of the
  first and of the second factor in one variable.
* `TauCeti.formalNahmSymmetrization_inv`, `TauCeti.formalNahmSymmetrization_one_sub`: the
  symmetries under `q ↦ q⁻¹` and `A ↦ 1 - A`.
* `TauCeti.map_formalNahmSymmetrization`: compatibility with all ring homomorphisms. As the
  definition makes sense over `ℤ[q, q⁻¹]`, this is the integrality of the coefficients.
* `TauCeti.coeff_formalNahmSymmetrization_one`: at `q = 1` the coefficients are products of
  binomial coefficients.
* `TauCeti.formalNahmSymmetrization_submatrix`, `TauCeti.formalNahmSymmetrization_fromBlocks`:
  permutations of the coordinates and block diagonal sums.

## Proof of the product formula

For `m + n = k` the exponents of `q` from `F_A(t, q)` at `m` and `F_A(t, q⁻¹)` at `n` add up to a
constant plus a linear form in `n`, because the quadratic terms in `n` cancel. So the coefficient
at `k` is a product of one-variable sums, and each of these is a coefficient of the `q`-binomial
series `TauCeti.qBinomialSeries`.

## References

* S. Garoufalidis and C. Wheeler, *Explicit classes in Habiro cohomology*, arXiv:2505.19885,
  Proposition 1.14, (47).
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, proof of Theorem 5, (211)–(214), for the recurrences in the shifts.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing R] [CommRing S]

/-- The **symmetrization** `S_a(t, q)` of the formal Nahm series of an integral matrix `A`, at a
unit `q` and with a shift by the integer vector `a`. Its coefficient at `t ^ n` is
`(-1) ^ (diag(A - 1) ⬝ᵥ n) q ^ (-e(n)) ∏ j, [(A n)_j + A j j + a j - 1, n j]_q`, where
`e(n) = (nᵀ (A - 1) n + diag(A - 1) ⬝ᵥ n) / 2`. For symmetric `A` it is the product
`F_A(q ^ a t, q) F_A(t, q⁻¹)` whenever every `1 - q ^ n` with `n > 0` is a unit
(`torusScale_formalNahmSeries_mul_formalNahmSeries_inv`). -/
noncomputable def formalNahmSymmetrization (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) :
    MvPowerSeries ι R := fun n ↦
  (((-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
    q ^ (-formalExponent (A - 1) fun i ↦ (n i : ℤ)) : Rˣ) : R) *
    ∏ i, signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1) (n i)

/-- The coefficients of the symmetrization. -/
theorem coeff_formalNahmSymmetrization (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSymmetrization A q a) =
      (((-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
        q ^ (-formalExponent (A - 1) fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        ∏ i, signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1) (n i) :=
  (rfl)

/-- The symmetrization has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_formalNahmSymmetrization (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) :
    constantCoeff (formalNahmSymmetrization A q a) = 1 := by
  have h : (fun i ↦ (((0 : ι →₀ ℕ) i : ℕ) : ℤ)) = 0 := by ext; simp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalNahmSymmetrization, h]
  simp

/-- Without variables the symmetrization is `1`. -/
@[simp]
theorem formalNahmSymmetrization_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) :
    formalNahmSymmetrization A q a = 1 := by
  ext n
  obtain rfl : n = 0 := Subsingleton.elim _ _
  simp

/-- The symmetrization commutes with all coefficient homomorphisms. -/
@[simp]
theorem map_formalNahmSymmetrization (φ : R →+* S) (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) :
    map φ (formalNahmSymmetrization A q a) =
      formalNahmSymmetrization A (Units.map (φ : R →* S) q) a := by
  ext n
  have hu (u : Rˣ) : φ u = (Units.map (φ : R →* S) u : S) := (Units.coe_map _ u).symm
  rw [coeff_map, coeff_formalNahmSymmetrization, coeff_formalNahmSymmetrization, map_mul, map_prod,
    hu, map_mul, map_zpow, map_zpow]
  simp only [map_signedGaussianBinomial]
  congr 4
  ext
  simp

/-! ### The product formula -/

/-- The signs and powers of `q` in the product of the coefficients of `F_A(q ^ a t, q)` at `m` and
of `F_A(t, q⁻¹)` at `n`: apart from a factor that depends only on `m + n`, they are multiplicative
in the coordinates of `n`. -/
private theorem sign_mul_zpow_formalExponent {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G]
    [HasDistribNeg G] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : G) (a m n : ι → ℤ) :
    q ^ (a ⬝ᵥ m) * ((-1) ^ (A.diag ⬝ᵥ m) * q ^ formalExponent A m) *
        ((-1) ^ (A.diag ⬝ᵥ n) * q⁻¹ ^ formalExponent A n) =
      (-1) ^ (A.diag ⬝ᵥ (m + n)) * q ^ (formalExponent A (m + n) + a ⬝ᵥ (m + n)) *
        ∏ i, q ^ (-((A *ᵥ (m + n)) i + A i i + a i) * n i) := by
  have hmn : (A *ᵥ m) ⬝ᵥ n = m ⬝ᵥ A *ᵥ n := by
    rw [dotProduct_comm, hA.dotProduct_mulVec_comm]
  have hprod : ∑ i, (-((A *ᵥ (m + n)) i + A i i + a i) * n i) =
      -(m ⬝ᵥ A *ᵥ n + n ⬝ᵥ A *ᵥ n + A.diag ⬝ᵥ n + a ⬝ᵥ n) := by
    rw [← hmn, dotProduct_comm n, ← add_dotProduct, ← mulVec_add]
    simp only [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, diag_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hexp : a ⬝ᵥ m + formalExponent A m + -formalExponent A n =
      formalExponent A (m + n) + a ⬝ᵥ (m + n) +
        -(m ⬝ᵥ A *ᵥ n + n ⬝ᵥ A *ᵥ n + A.diag ⬝ᵥ n + a ⬝ᵥ n) := by
    rw [formalExponent_add_right hA, dotProduct_add]
    linear_combination -two_mul_formalExponent hA n
  rw [Finset.prod_zpow_eq_zpow_sum, hprod, _root_.inv_zpow', mul_left_comm (q ^ _),
    mul_mul_mul_comm, ← _root_.zpow_add, ← dotProduct_add, ← _root_.zpow_add, ← _root_.zpow_add,
    hexp, _root_.zpow_add _ (_ + _), mul_assoc]

omit [DecidableEq ι] in
/-- For `m + n = k`, the product of the coefficients of `F_A(q ^ a t, q)` at `m` and of
`F_A(t, q⁻¹)` at `n` is, up to a factor that depends only on `k`, a product of coefficients of
Euler series in the separate variables. -/
private theorem coeff_torusScale_mul_coeff_formalNahmSeries_inv {A : Matrix ι ι ℤ}
    (hA : A.IsSymm) (q : Rˣ) (a : ι → ℤ) {k m n : ι →₀ ℕ} (hk : m + n = k) :
    coeff m (torusScale q a (formalNahmSeries A q)) * coeff n (formalNahmSeries A q⁻¹) =
      (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (k i : ℤ)) *
        q ^ (formalExponent A (fun i ↦ (k i : ℤ)) + a ⬝ᵥ fun i ↦ (k i : ℤ)) : Rˣ) : R) *
      (coeff m (∏ i, PowerSeries.toMvPowerSeries i (qPochhammerInvSeries (q : R))) *
        coeff n (∏ i, PowerSeries.toMvPowerSeries i (PowerSeries.rescale
          ((q ^ (1 - ((A *ᵥ fun i ↦ (k i : ℤ)) i + A i i + a i)) : Rˣ) : R)
            (qPochhammerSeries (q : R))))) := by
  have hmn : (fun i ↦ (k i : ℤ)) = (fun i ↦ (m i : ℤ)) + fun i ↦ (n i : ℤ) := by
    ext; simp [← hk]
  have hresc (r : ℤ) : PowerSeries.rescale ((q ^ (1 - r) : Rˣ) : R) (qPochhammerSeries (q : R)) =
      PowerSeries.rescale ((q ^ (-r) : Rˣ) : R) (qPochhammerInvSeries ((q⁻¹ : Rˣ) : R)) := by
    rw [qPochhammerInvSeries_inv, PowerSeries.rescale_rescale, ← Units.val_mul,
      ← _root_.zpow_one_add, ← sub_eq_add_neg]
  have h := congrArg (Units.val (α := R)) (sign_mul_zpow_formalExponent hA q a
    (fun i ↦ (m i : ℤ)) fun i ↦ (n i : ℤ))
  rw [← hmn] at h
  simp only [coeff_torusScale_eq_zpow_dotProduct, coeff_formalNahmSeries, hresc,
    PowerSeries.coeff_prod_toMvPowerSeries, PowerSeries.coeff_rescale, coeff_qPochhammerInvSeries,
    Finset.prod_mul_distrib]
  simp only [Units.val_mul, Units.coe_prod, _root_.zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val] at h ⊢
  linear_combination (∏ i, Ring.inverse (qPochhammer (q : R) q (m i))) *
    (∏ i, Ring.inverse (qPochhammer ((q⁻¹ : Rˣ) : R) ((q⁻¹ : Rˣ) : R) (n i))) * h

/-- Reflection of the Gaussian binomials in the symmetrization. The exponent of `q` is written with
`nᵀ A n + diag(A) ⬝ᵥ n`, which for nonsymmetric `A` need not be twice the formal exponent. -/
private theorem prod_signedGaussianBinomial_sub (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ)
    (n : ι → ℕ) :
    ∏ i, signedGaussianBinomial q (n i - ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i)) (n i) =
      (((-1) ^ (∑ i, (n i : ℤ)) * q ^ (formalExponent 1 (fun i ↦ (n i : ℤ)) -
        ((fun i ↦ (n i : ℤ)) ⬝ᵥ (A *ᵥ fun i ↦ (n i : ℤ)) + (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) +
          a ⬝ᵥ fun i ↦ (n i : ℤ))) : Rˣ) : R) *
        ∏ i, signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1) (n i) := by
  have hr (i : ι) : signedGaussianBinomial q
      (n i - ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i)) (n i) =
        (((-1) ^ (n i : ℤ) * q ^ (-(((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - n i) * n i +
          (n i).choose 2)) : Rˣ) : R) *
          signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1) (n i) := by
    rw [← neg_sub, signedGaussianBinomial_neg, sub_add_cancel]
    simp
  have hsum : ∑ i, -(((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - n i) * n i + (n i).choose 2) =
      formalExponent 1 (fun i ↦ (n i : ℤ)) -
        ((fun i ↦ (n i : ℤ)) ⬝ᵥ (A *ᵥ fun i ↦ (n i : ℤ)) + (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) +
          a ⬝ᵥ fun i ↦ (n i : ℤ)) := by
    refine mul_left_cancel₀ two_ne_zero ?_
    rw [mul_sub, two_mul_formalExponent isSymm_one, one_mulVec, diag_one]
    simp only [dotProduct, Pi.one_apply, diag_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (n i : ℤ) ^ 2 = n i + 2 * (n i).choose 2 := by
      exact_mod_cast Nat.sq_eq_add_two_mul_choose_two (n i)
    linear_combination this
  rw [Finset.prod_congr rfl fun i _ ↦ hr i, Finset.prod_mul_distrib, ← Units.coe_prod,
    Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum, Finset.prod_zpow_eq_zpow_sum, hsum]

/-- The coefficients of the symmetrization in terms of the reflected Gaussian binomials. This is the
form in which they arise from the product of two formal Nahm series. -/
private theorem coeff_formalNahmSymmetrization_eq_reflect {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (q : Rˣ) (a : ι → ℤ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSymmetrization A q a) =
      (((-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
        q ^ (formalExponent A (fun i ↦ (n i : ℤ)) + a ⬝ᵥ fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        ∏ i, signedGaussianBinomial q (n i - ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i)) (n i) := by
  have hexp : formalExponent A (fun i ↦ (n i : ℤ)) + a ⬝ᵥ (fun i ↦ (n i : ℤ)) +
      (formalExponent 1 (fun i ↦ (n i : ℤ)) -
        ((fun i ↦ (n i : ℤ)) ⬝ᵥ (A *ᵥ fun i ↦ (n i : ℤ)) + (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) +
          a ⬝ᵥ fun i ↦ (n i : ℤ))) = -formalExponent (A - 1) fun i ↦ (n i : ℤ) := by
    rw [formalExponent_sub_left A isSymm_one, ← two_mul_formalExponent hA]
    ring
  have hsign : (-1 : Rˣ) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) =
      (-1) ^ (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) * (-1) ^ ∑ i, (n i : ℤ) := by
    rw [diag_sub, diag_one, sub_dotProduct, one_dotProduct, _root_.zpow_sub, ← _root_.inv_zpow,
      inv_neg_one]
  rw [prod_signedGaussianBinomial_sub, ← mul_assoc, ← Units.val_mul, mul_mul_mul_comm,
    ← hsign, ← _root_.zpow_add, hexp, coeff_formalNahmSymmetrization]

/-- **The product formula with a shift.** For a symmetric integral matrix `A` and a unit `q` such
that every `1 - q ^ n` with `n > 0` is a unit, `F_A(q ^ a t, q) F_A(t, q⁻¹)` is the symmetrization
`S_a(t, q)`. -/
theorem torusScale_formalNahmSeries_mul_formalNahmSeries_inv {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (a : ι → ℤ) :
    torusScale q a (formalNahmSeries A q) * formalNahmSeries A q⁻¹ =
      formalNahmSymmetrization A q a := by
  ext k
  rw [coeff_mul, Finset.sum_congr rfl fun p hp ↦
    coeff_torusScale_mul_coeff_formalNahmSeries_inv hA q a
      (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), ← Finset.mul_sum, ← coeff_mul,
    ← Finset.prod_mul_distrib, coeff_formalNahmSymmetrization_eq_reflect hA]
  simp only [← map_mul, mul_comm (qPochhammerInvSeries (q : R)),
    rescale_qPochhammerSeries_mul_qPochhammerInvSeries _ hq, PowerSeries.coeff_prod_toMvPowerSeries,
    coeff_qBinomialSeries, qPochhammer_zpow]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Ring.mul_inverse_cancel_right _ _ ((isUnit_qPochhammer_self_iff _ _).2 fun j _ ↦ hq j)]
  congr 1
  ring

/-- The product formula with shifts of both factors:
`F_A(q ^ a t, q) F_A(q ^ (-b) t, q⁻¹) = S_{a + b}(q ^ (-b) t, q)`. -/
theorem torusScale_formalNahmSeries_mul_torusScale_formalNahmSeries_inv {A : Matrix ι ι ℤ}
    (hA : A.IsSymm) {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (a b : ι → ℤ) :
    torusScale q a (formalNahmSeries A q) * torusScale q (-b) (formalNahmSeries A q⁻¹) =
      torusScale q (-b) (formalNahmSymmetrization A q (a + b)) := by
  rw [← torusScale_formalNahmSeries_mul_formalNahmSeries_inv hA hq, map_mul, torusScale_torusScale,
    neg_add_cancel_comm_assoc]

/-- **The product formula.** For a symmetric integral matrix `A` and a unit `q` such that every
`1 - q ^ n` with `n > 0` is a unit, `F_A(t, q) F_A(t, q⁻¹)` is the symmetrization `S_0(t, q)`. -/
theorem formalNahmSeries_mul_formalNahmSeries_inv {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) :
    formalNahmSeries A q * formalNahmSeries A q⁻¹ = formalNahmSymmetrization A q 0 := by
  simpa using torusScale_formalNahmSeries_mul_formalNahmSeries_inv hA hq 0

/-- **The product formula for `F_A F_{1 - A}`**, coefficient by coefficient. By
`formalNahmSeries_inv` the second factor is `F_A(t, q⁻¹)`. -/
theorem coeff_formalNahmSeries_mul_formalNahmSeries_one_sub {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {q : Rˣ} (hq : ∀ n, IsUnit (1 - (q : R) ^ (n + 1))) (n : ι →₀ ℕ) :
    coeff n (formalNahmSeries A q * formalNahmSeries (1 - A) q) =
      (((-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
        q ^ (-formalExponent (A - 1) fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        ∏ i, signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i - 1) (n i) := by
  rw [← formalNahmSeries_inv hA, formalNahmSeries_mul_formalNahmSeries_inv hA hq,
    coeff_formalNahmSymmetrization]
  simp

/-! ### Symmetries -/

/-- **Inversion of `q`**: `S_a(t, q⁻¹) = S_a(q ^ (-a) t, q)`. In particular `S_0` is invariant. -/
theorem formalNahmSymmetrization_inv {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ) (a : ι → ℤ) :
    formalNahmSymmetrization A q⁻¹ a = torusScale q (-a) (formalNahmSymmetrization A q a) := by
  ext n
  have hexp : formalExponent (A - 1) (fun i ↦ (n i : ℤ)) +
      ∑ i, -(n i * ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1 - n i)) =
        (-a) ⬝ᵥ (fun i ↦ (n i : ℤ)) + -formalExponent (A - 1) (fun i ↦ (n i : ℤ)) := by
    have h : ∑ i, -(n i * ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1 - n i)) =
        (-a) ⬝ᵥ (fun i ↦ (n i : ℤ)) - 2 * formalExponent (A - 1) fun i ↦ (n i : ℤ) := by
      rw [two_mul_formalExponent (hA.sub isSymm_one), sub_mulVec, one_mulVec]
      simp only [dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, diag_apply,
        Pi.sub_apply, Pi.neg_apply, Matrix.sub_apply, one_apply_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h]
    ring
  rw [coeff_torusScale_eq_zpow_dotProduct, coeff_formalNahmSymmetrization,
    coeff_formalNahmSymmetrization]
  simp only [signedGaussianBinomial_inv, Finset.prod_mul_distrib, ← Units.coe_prod]
  rw [Finset.prod_zpow_eq_zpow_sum, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
    _root_.inv_zpow', neg_neg, mul_assoc, ← _root_.zpow_add, hexp, _root_.zpow_add, mul_left_comm]

/-- Replacing `A` by `1 - A`: `S_{1 - A, a}(t, q) = S_{A, -a}(q ^ a t, q)`. In particular `S_0` does
not change. -/
theorem formalNahmSymmetrization_one_sub (A : Matrix ι ι ℤ) (q : Rˣ) (a : ι → ℤ) :
    formalNahmSymmetrization (1 - A) q a = torusScale q a (formalNahmSymmetrization A q (-a)) := by
  ext n
  have hidx (i : ι) : ((1 - A) *ᵥ fun i ↦ (n i : ℤ)) i + (1 - A) i i + a i - 1 =
      n i - ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + (-a) i) := by
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.sub_apply, one_apply_eq, Pi.neg_apply]
    ring
  have hexp : -formalExponent (1 - A - 1) (fun i ↦ (n i : ℤ)) +
      (formalExponent 1 (fun i ↦ (n i : ℤ)) -
        ((fun i ↦ (n i : ℤ)) ⬝ᵥ (A *ᵥ fun i ↦ (n i : ℤ)) + (A.diag ⬝ᵥ fun i ↦ (n i : ℤ)) +
          (-a) ⬝ᵥ fun i ↦ (n i : ℤ))) =
      a ⬝ᵥ (fun i ↦ (n i : ℤ)) + -formalExponent (A - 1) fun i ↦ (n i : ℤ) := by
    rw [formalExponent_sub_left A isSymm_one, sub_sub_cancel_left, formalExponent_def (-A),
      formalExponent_def A, neg_mulVec, diag_neg, dotProduct_neg, neg_dotProduct, neg_dotProduct]
    omega
  have hsign : (-1 : Rˣ) ^ ((1 - A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) * (-1) ^ ∑ i, (n i : ℤ) =
      (-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) := by
    have h : (1 - A - 1).diag ⬝ᵥ (fun i ↦ (n i : ℤ)) + ∑ i, (n i : ℤ) =
        -((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) := by
      rw [sub_sub_cancel_left, diag_neg, neg_dotProduct, diag_sub, diag_one, sub_dotProduct,
        one_dotProduct]
      ring
    rw [← _root_.zpow_add, h, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg_one]
  rw [coeff_torusScale_eq_zpow_dotProduct, coeff_formalNahmSymmetrization,
    coeff_formalNahmSymmetrization]
  simp only [hidx]
  rw [prod_signedGaussianBinomial_sub, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
    mul_mul_mul_comm, hsign, ← _root_.zpow_add, hexp, _root_.zpow_add, mul_left_comm]

/-! ### Recurrences in the shift -/

/-- The Pascal recursion for the Gaussian binomials in the symmetrization: raising the upper index
at `j` changes their product by a multiple of the product with the lower index at `j` lowered. -/
private theorem prod_signedGaussianBinomial_sub_prod (q : Rˣ) (r : ι → ℤ) (j : ι) (m : ι →₀ ℕ) :
    ∏ i, signedGaussianBinomial q (r i) ((Finsupp.single j 1 + m : ι →₀ ℕ) i) -
        ∏ i, signedGaussianBinomial q (r i + (Pi.single j 1 : ι → ℤ) i)
          ((Finsupp.single j 1 + m : ι →₀ ℕ) i) =
      -((q ^ (r j - m j) : Rˣ) : R) * ∏ i, signedGaussianBinomial q (r i) (m i) := by
  have hrest (e : ι → ℤ) (he : ∀ i ≠ j, e i = 0) : ∏ i ∈ Finset.univ.erase j,
      signedGaussianBinomial q (r i + e i) ((Finsupp.single j 1 + m : ι →₀ ℕ) i) =
        ∏ i ∈ Finset.univ.erase j, (signedGaussianBinomial q (r i) (m i) : R) :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp [he i (Finset.ne_of_mem_erase hi), Finset.ne_of_mem_erase hi]
  have h0 := hrest 0 fun _ _ ↦ rfl
  simp only [Pi.zero_apply, add_zero] at h0
  have hpascal := signedGaussianBinomial_succ' q (r j) (m j + 1)
  rw [add_sub_cancel_right, add_sub_add_right_eq_sub] at hpascal
  have hj : (((Finsupp.single j 1 + m : ι →₀ ℕ) j : ℕ) : ℤ) = m j + 1 := by simp [add_comm]
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [h0, hrest _ fun i hi ↦ Pi.single_eq_of_ne hi _, hj, Pi.single_eq_same, hpascal]
  ring

/-- The signs and powers of `q` in the recurrence `formalNahmSymmetrization_sub_add_single`. -/
private theorem sign_mul_zpow_single_add {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ) (c : ℤ) (j : ι)
    (m : ι → ℤ) :
    (-1) ^ ((A - 1).diag ⬝ᵥ (Pi.single j 1 + m)) *
        q ^ (-formalExponent (A - 1) (Pi.single j 1 + m)) *
        -q ^ ((A *ᵥ m) j + A j j + (c + A j j) - 1 - m j) =
      (-1) ^ A j j * q ^ (A j j + c) *
        ((-1) ^ ((A - 1).diag ⬝ᵥ m) * q ^ (-formalExponent (A - 1) m)) := by
  have hexp : -formalExponent (A - 1) (Pi.single j 1 + m) +
      ((A *ᵥ m) j + A j j + (c + A j j) - 1 - m j) =
        A j j + c + -formalExponent (A - 1) m := by
    rw [formalExponent_add_right (hA.sub isSymm_one), formalExponent_single_one,
      single_one_dotProduct, sub_mulVec, one_mulVec, Pi.sub_apply, Matrix.sub_apply, one_apply_eq]
    ring
  have hsign : -(-1 : Rˣ) ^ ((A - 1).diag ⬝ᵥ (Pi.single j 1 + m)) =
      (-1) ^ A j j * (-1) ^ ((A - 1).diag ⬝ᵥ m) := by
    rw [dotProduct_add, dotProduct_single_one, diag_apply, Matrix.sub_apply, one_apply_eq,
      _root_.zpow_add, _root_.zpow_sub_one]
    simp
  rw [mul_neg, mul_assoc, ← _root_.zpow_add, hexp, ← neg_mul, hsign, _root_.zpow_add,
    mul_mul_mul_comm]

/-- **The recurrence for a shift of the first factor**, at every unit `q`:
`S_a - S_{a + e_j} = (-1) ^ A j j * q ^ (A j j + a j) * t j * S_{a + A_{*, j}}`, where `A_{*, j}` is
the `j`-th column of the symmetric matrix `A`. -/
theorem formalNahmSymmetrization_sub_add_single {A : Matrix ι ι ℤ} (hA : A.IsSymm) (q : Rˣ)
    (a : ι → ℤ) (j : ι) :
    formalNahmSymmetrization A q a - formalNahmSymmetrization A q (a + Pi.single j 1) =
      C (((-1) ^ A j j * q ^ (A j j + a j) : Rˣ) : R) * X j *
        formalNahmSymmetrization A q (a + A.col j) := by
  ext n
  rw [mul_assoc, coeff_C_mul]
  by_cases hj : n j = 0
  · have h0 : coeff n (X j * formalNahmSymmetrization A q (a + A.col j)) = 0 :=
      X_dvd_iff.1 (dvd_mul_right _ _) n hj
    rw [h0, mul_zero, map_sub, sub_eq_zero, coeff_formalNahmSymmetrization,
      coeff_formalNahmSymmetrization]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne i j with rfl | hi
    · simp [hj]
    · simp [hi]
  obtain ⟨m, rfl⟩ : ∃ m, n = Finsupp.single j 1 + m :=
    le_iff_exists_add.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
  have hn : (fun i ↦ (((Finsupp.single j 1 + m : ι →₀ ℕ) i : ℕ) : ℤ)) =
      Pi.single j 1 + fun i ↦ (m i : ℤ) := by
    ext i
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h.symm]
  have hidx (b : ι → ℤ) (i : ι) : (A *ᵥ (Pi.single j 1 + fun i ↦ (m i : ℤ))) i + A i i + b i - 1 =
      (A *ᵥ fun i ↦ (m i : ℤ)) i + A i i + (b + A.col j) i - 1 := by
    rw [mulVec_add, mulVec_single_one, Pi.add_apply, Pi.add_apply]
    ring
  have hidx' (i : ι) : (A *ᵥ fun i ↦ (m i : ℤ)) i + A i i +
      (a + (Pi.single j 1 : ι → ℤ) + A.col j) i - 1 =
      (A *ᵥ fun i ↦ (m i : ℤ)) i + A i i + (a + A.col j) i - 1 + (Pi.single j 1 : ι → ℤ) i := by
    simp only [Pi.add_apply]
    ring
  rw [X_def, coeff_add_monomial_mul, one_mul, map_sub]
  simp only [coeff_formalNahmSymmetrization, hn, hidx, hidx']
  rw [← mul_sub, prod_signedGaussianBinomial_sub_prod, ← mul_assoc, ← mul_assoc, ← Units.val_neg,
    ← Units.val_mul, ← Units.val_mul]
  congr 2
  exact sign_mul_zpow_single_add hA q (a j) j _

/-- **The recurrence for a shift of the second factor**, at every unit `q`:
`S_a - σ_j⁻¹ S_{a + e_j} = (-1) ^ A j j * q ^ (-A j j) * t j * σ^{-A_{*, j}} S_{a + A_{*, j}}`,
where `σ_j` multiplies `t j` by `q`. -/
theorem formalNahmSymmetrization_sub_torusScale_add_single {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (q : Rˣ) (a : ι → ℤ) (j : ι) :
    formalNahmSymmetrization A q a -
        torusScale q (-Pi.single j 1) (formalNahmSymmetrization A q (a + Pi.single j 1)) =
      C (((-1) ^ A j j * q ^ (-A j j) : Rˣ) : R) * X j *
        torusScale q (-A.col j) (formalNahmSymmetrization A q (a + A.col j)) := by
  have h := congrArg (torusScale q a) (formalNahmSymmetrization_sub_add_single hA q⁻¹ a j)
  simp only [formalNahmSymmetrization_inv hA, map_sub, map_mul, torusScale_torusScale,
    torusScale_C, torusScale_X, neg_add, add_neg_cancel, add_neg_cancel_left, torusScale_zero,
    RingHom.id_apply] at h
  rw [h, ← mul_assoc (C _), ← map_mul, ← Units.val_mul, mul_assoc ((-1 : Rˣ) ^ _),
    _root_.inv_zpow', ← _root_.zpow_add]
  congr 6
  ring

/-! ### Special values -/

/-- At `q = 1` the coefficients of the symmetrization are, up to sign, products of binomial
coefficients with integral upper indices. -/
theorem coeff_formalNahmSymmetrization_one (A : Matrix ι ι ℤ) (a : ι → ℤ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSymmetrization A (1 : Rˣ) a) =
      (((-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        ∏ i, ((Ring.choose ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i + a i - 1) (n i) : ℤ) : R) := by
  simp [coeff_formalNahmSymmetrization]

/-- For `A = 0` every coefficient of `S_0` is `1`. -/
@[simp]
theorem coeff_formalNahmSymmetrization_zero_left (q : Rˣ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSymmetrization (0 : Matrix ι ι ℤ) q 0) = 1 := by
  rw [coeff_formalNahmSymmetrization_eq_reflect isSymm_zero]
  simp

/-- For `A = 1` every coefficient of `S_0` is `1`. -/
@[simp]
theorem coeff_formalNahmSymmetrization_one_left (q : Rˣ) (n : ι →₀ ℕ) :
    coeff n (formalNahmSymmetrization (1 : Matrix ι ι ℤ) q 0) = 1 := by
  rw [← sub_zero (1 : Matrix ι ι ℤ), formalNahmSymmetrization_one_sub]
  simp

/-! ### Permutations and block sums -/

/-- Permuting the coordinates of `A` and of the shift renames the variables of the
symmetrization. -/
theorem formalNahmSymmetrization_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) (q : Rˣ) (a : ι → ℤ) :
    formalNahmSymmetrization (A.submatrix e.symm e.symm) q (a ∘ e.symm) =
      rename e (formalNahmSymmetrization A q a) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m : ι →₀ ℕ, n = m.equivMapDomain e :=
    ⟨n.equivMapDomain e.symm, by ext; simp⟩
  have hn : (fun i ↦ ((m.equivMapDomain e) i : ℤ)) = (fun i ↦ (m i : ℤ)) ∘ e.symm := by
    ext; simp
  have hsub : A.submatrix e.symm e.symm - 1 = (A - 1).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.sub_apply, submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  rw [coeff_equivMapDomain_rename, coeff_formalNahmSymmetrization, coeff_formalNahmSymmetrization,
    hn, hsub, formalExponent_submatrix, diag_submatrix, comp_equiv_dotProduct_comp_equiv]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp [submatrix_mulVec_equiv, Function.comp_assoc]

/-- The symmetrization of a block diagonal sum is the product of the two symmetrizations, in
disjoint sets of variables. -/
theorem formalNahmSymmetrization_fromBlocks {A : Matrix ι ι ℤ} (hA : A.IsSymm) (B : Matrix κ κ ℤ)
    (q : Rˣ) (a : ι → ℤ) (b : κ → ℤ) :
    formalNahmSymmetrization (fromBlocks A 0 0 B) q (Sum.elim a b) =
      rename Function.Embedding.inl (formalNahmSymmetrization A q a) *
        rename Function.Embedding.inr (formalNahmSymmetrization B q b) := by
  ext n
  obtain ⟨⟨m, k⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective n
  have hn : (fun i ↦ ((m.sumElim k) i : ℤ)) =
      Sum.elim (fun i ↦ (m i : ℤ)) fun i ↦ (k i : ℤ) := by
    ext (i | i) <;> simp
  have hsub : fromBlocks A 0 0 B - 1 = fromBlocks (A - 1) 0 0 (B - 1) := by
    rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, coeff_sumElim_rename_inl_mul_rename_inr,
    coeff_formalNahmSymmetrization, hn, hsub, formalExponent_fromBlocks (hA.sub isSymm_one),
    diag_fromBlocks, sumElim_dotProduct_sumElim]
  simp only [coeff_formalNahmSymmetrization, Fintype.prod_sum_type, _root_.zpow_add, neg_add,
    Units.val_mul, Finsupp.sumElim_inl,
    Finsupp.sumElim_inr, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂]
  ring

end TauCeti
