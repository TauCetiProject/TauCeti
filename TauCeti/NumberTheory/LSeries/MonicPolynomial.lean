/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecificLimits.PowerSum
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The `L`-series of a multiplicative function on monic polynomials

Let `F` be a finite field and `λ : F[X] → R` a function that is multiplicative on monic
polynomials: `λ 1 = 1` and `λ (g * h) = λ g * λ h` for monic `g` and `h`
(`TauCeti.Polynomial.IsMonicMultiplicative`; the values off the monic polynomials do not matter).
Its `L`-series is the power series

`L(λ, T) = ∑_{d ≥ 0} (∑_{g monic, deg g = d} λ(g)) T ^ d` (`TauCeti.Polynomial.lSeries`),

whose degree-`d` coefficient sums over the `q ^ d` monic polynomials `X ^ d + ∑_{i < d} c_i X ^ i`
(`TauCeti.Polynomial.monicOfCoeff`). The character sums of Weil's theorem are coefficients of such
series. This file proves the four facts that make the series useful.

* **The Euler product.** Unique factorization in `F[X]` gives
  `L(λ, T) = ∏_P (1 - λ(P) T ^ deg P)⁻¹` over the monic irreducible `P`, as an infinite product
  in Mathlib's coefficientwise topology `PowerSeries.WithPiTopology`. Only the finitely many `P`
  of degree at most `n` affect the coefficient of `T ^ n`, so the finite products converge
  coefficientwise. The Euler factor `(1 - λ(P) T ^ deg P)⁻¹` is
  `TauCeti.Polynomial.lSeriesFactor λ P = ∑_k λ(P) ^ k T ^ (k deg P)`, which makes sense over any
  commutative semiring `R`; over a field it is the inverse.
* **The logarithmic derivative.** `T L'(λ, T) = (∑_{n ≥ 1} S_n(λ) T ^ n) L(λ, T)`, where
  `S_n(λ) = ∑_P deg P · λ(P) ^ (n / deg P)` over the monic irreducible `P` of degree dividing `n`
  (`TauCeti.Polynomial.lSeriesPowerSum`). Each Euler factor `E` satisfies `T E' = D E` with
  `D = deg P · λ(P) T ^ deg P · E`, and the identity for `L` is the limit of the finite products.
* **The polynomial criterion.** If the coefficient sums vanish from degree `d₀` on, then
  `L(λ, T)` is a polynomial of degree less than `d₀`.
* **Lifted sums and the root-power identity.** For a finite field extension `E / F` of degree `n`,
  each monic irreducible `P` of degree `d ∣ n` has `d` roots in `E` and equals the minimal
  polynomial of each of them, so `S_n(λ) = ∑_{α ∈ E} λ(minpoly F α) ^ (n / deg(minpoly F α))`
  (`TauCeti.Polynomial.extensionSum`). When `λ` is multiplicative on monic polynomials and
  `L(λ, T) = ∏ i, (1 - ω_i T)`, comparing logarithmic derivatives gives `S_n(λ) = -∑ i, ω_i ^ n`
  and `extensionSum E λ = -∑ i, ω_i ^ [E : F]`.

Multiplicativity on monic polynomials and the identities for a single Euler factor hold over every
semiring `F`, with values in a monoid or a semiring `R`; the derivative identities need `R`
commutative. The series `L(λ, T)` and the polynomial criterion hold for every finite commutative
semiring `F`, and the power sums `S_n(λ)` for every finite semiring `F`. The degree-`d` coefficient
sums over the polynomials `monicOfCoeff c`, `c : Fin d → F`
(`TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff`), which are the monic polynomials of
degree `d` when `F` is nontrivial (`TauCeti.Polynomial.coeff_lSeries`). All of these depend only
on the values of `λ` on monic polynomials. The Euler product and the logarithmic derivative of
`L(λ, T)` use unique factorization in `F[X]`, so they need a field.

## Main definitions

* `TauCeti.Polynomial.IsMonicMultiplicative λ`: `λ` is multiplicative on monic polynomials.
* `TauCeti.Polynomial.lSeries λ`: the `L`-series `L(λ, T)`.
* `TauCeti.Polynomial.lSeriesFactor λ P`: the Euler factor, `∑_k λ(P) ^ k T ^ (k deg P)` for
  `deg P > 0` and `1` for `deg P = 0`.
* `TauCeti.Polynomial.lSeriesPowerSum λ n`: the power sum `S_n(λ)`.
* `TauCeti.Polynomial.extensionSum E λ`: the lifted sum
  `∑_{α ∈ E} λ(minpoly F α) ^ ([E : F] / deg(minpoly F α))`.

## Main results

* `TauCeti.Polynomial.exists_lSeries_eq_prod_of_degree_lt`: an `L`-series that is a polynomial of
  degree `< d` over an algebraically closed field is `∏_{i < k} (1 - ω_i T)` with `k < d`.
* `TauCeti.Polynomial.norm_extensionSum_le`: if `L(λ, T) = ∏ i, (1 - ω_i T)` with every
  `‖ω_i‖ ≤ √q`, the lifted sum over an extension `E` is at most `k √#E` in norm.
* `TauCeti.norm_le_sqrt_of_forall_extension`: power sums bounded by `C √q ^ [E : F]` over all
  finite extensions `E` of a field with `q` elements force `‖ω_i‖ ≤ √q`.
* `TauCeti.Polynomial.isMonicMultiplicative_congr`, `TauCeti.Polynomial.lSeries_congr`,
  `TauCeti.Polynomial.lSeriesPowerSum_congr`, `TauCeti.Polynomial.extensionSum_congr`: functions
  that agree on monic polynomials have the same multiplicativity, `L`-series, power sums and
  lifted sums.
* `TauCeti.Polynomial.coeff_lSeriesFactor`, `TauCeti.Polynomial.constantCoeff_lSeriesFactor`,
  `TauCeti.Polynomial.lSeriesFactor_eq_one_add`, `TauCeti.Polynomial.lSeriesFactor_eq_inv`: the
  coefficients of an Euler factor, its constant coefficient `1`, the equation that it satisfies,
  and its value `(1 - λ(P) T ^ deg P)⁻¹` over a field.
* `TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff`, `TauCeti.Polynomial.coeff_lSeries`,
  `TauCeti.Polynomial.coeff_one_lSeries`, `TauCeti.Polynomial.constantCoeff_lSeries`: the
  coefficients of `L(λ, T)`, its degree-`1` coefficient `∑ a, λ (X - C a)`, and its constant
  coefficient `λ 1`, which is `1` for multiplicative `λ`.
* `TauCeti.Polynomial.lSeriesPowerSum_eq_sum_divisors`: `S_n(λ)` as a sum over the divisors `e` of
  `n` and the monic irreducibles of degree `e`.
* `TauCeti.Polynomial.coeff_prod_lSeriesFactor`: for a finite set `S` of monic irreducibles, the
  coefficient of `T ^ n` in `∏_{P ∈ S} lSeriesFactor λ P` is the sum of `λ` over the monic
  polynomials of degree `n` whose irreducible factors lie in `S`.
* `TauCeti.Polynomial.hasProd_lSeriesFactor`, `TauCeti.Polynomial.lSeries_eq_tprod_lSeriesFactor`,
  `TauCeti.Polynomial.hasProd_inv_one_sub_lSeries`, `TauCeti.Polynomial.lSeries_eq_tprod`: the
  Euler product.
* `TauCeti.Polynomial.X_mul_derivative_lSeries`,
  `TauCeti.Polynomial.X_mul_derivative_lSeries_mul_inv`: the logarithmic derivative.
* `TauCeti.Polynomial.exists_degree_lt_coe_eq_lSeries`: the polynomial criterion, from
  `PowerSeries.exists_degree_lt_coe_eq`.
* `TauCeti.Polynomial.lSeriesPowerSum_eq_extensionSum`, `TauCeti.Polynomial.extensionSum_self`,
  `TauCeti.Polynomial.lSeriesPowerSum_eq_neg_sum_pow`,
  `TauCeti.Polynomial.extensionSum_eq_neg_sum_pow`: lifted sums and the root-power identity.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, 1990, Chapter 11, §4.
-/

public section

open Finset Polynomial UniqueFactorizationMonoid

namespace TauCeti.Polynomial

/-! ### Multiplicative functions on monic polynomials -/

section Monoid

variable {F R : Type*} [Semiring F] [Monoid R]

/-- A function on `F[X]` is *multiplicative on monic polynomials* if it sends `1` to `1` and
`g * h` to `λ g * λ h` for all monic `g` and `h`. -/
def IsMonicMultiplicative (lam : F[X] → R) : Prop :=
  lam 1 = 1 ∧ ∀ g h : F[X], g.Monic → h.Monic → lam (g * h) = lam g * lam h

theorem isMonicMultiplicative_iff {lam : F[X] → R} :
    IsMonicMultiplicative lam ↔
      lam 1 = 1 ∧ ∀ g h : F[X], g.Monic → h.Monic → lam (g * h) = lam g * lam h :=
  Iff.rfl

theorem IsMonicMultiplicative.map_one {lam : F[X] → R} (hlam : IsMonicMultiplicative lam) :
    lam 1 = 1 :=
  hlam.1

theorem IsMonicMultiplicative.map_mul {lam : F[X] → R} (hlam : IsMonicMultiplicative lam)
    {g h : F[X]} (hg : g.Monic) (hh : h.Monic) : lam (g * h) = lam g * lam h :=
  hlam.2 g h hg hh

theorem IsMonicMultiplicative.map_pow {lam : F[X] → R} (hlam : IsMonicMultiplicative lam)
    {P : F[X]} (hP : P.Monic) (k : ℕ) : lam (P ^ k) = lam P ^ k := by
  induction k with
  | zero => simpa using hlam.map_one
  | succ k ih => rw [pow_succ, hlam.map_mul (hP.pow k) hP, ih, pow_succ]

/-- Multiplicativity on monic polynomials depends only on the values on monic polynomials. -/
theorem isMonicMultiplicative_congr {lam mu : F[X] → R} (h : ∀ g : F[X], g.Monic → lam g = mu g) :
    IsMonicMultiplicative lam ↔ IsMonicMultiplicative mu := by
  refine ⟨fun hlam ↦ ⟨(h 1 monic_one).symm.trans hlam.map_one, fun g k hg hk ↦ ?_⟩,
    fun hmu ↦ ⟨(h 1 monic_one).trans hmu.map_one, fun g k hg hk ↦ ?_⟩⟩
  · rw [← h _ (hg.mul hk), ← h g hg, ← h k hk, hlam.map_mul hg hk]
  · rw [h _ (hg.mul hk), h g hg, h k hk, hmu.map_mul hg hk]

end Monoid

theorem IsMonicMultiplicative.map_prod_pow {F R : Type*} [CommSemiring F] [CommMonoid R]
    {lam : F[X] → R} (hlam : IsMonicMultiplicative lam) {ι : Type*} (s : Finset ι) (P : ι → F[X])
    (e : ι → ℕ) (hP : ∀ i ∈ s, (P i).Monic) :
    lam (∏ i ∈ s, P i ^ e i) = ∏ i ∈ s, lam (P i) ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hlam.map_one
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,
      hlam.map_mul ((hP i (mem_insert_self i s)).pow _)
        (monic_prod_of_monic _ _ fun j hj ↦ (hP j (mem_insert_of_mem hj)).pow _),
      hlam.map_pow (hP i (mem_insert_self i s)), ih fun j hj ↦ hP j (mem_insert_of_mem hj)]

/-- Extend weights on monic irreducibles multiplicatively by unique factorization.
The values of `w` on other polynomials are immaterial. -/
theorem isMonicMultiplicative_prod_normalizedFactors {F : Type*} [CommRing F] [IsDomain F]
    [NormalizationMonoid F] [UniqueFactorizationMonoid F[X]]
    {R : Type*} [CommMonoid R] (w : F[X] → R) :
    IsMonicMultiplicative (fun g ↦ ((normalizedFactors g).map w).prod) := by
  rw [isMonicMultiplicative_iff]
  refine ⟨by simp, fun g h hg hh ↦ ?_⟩
  rw [normalizedFactors_mul hg.ne_zero hh.ne_zero, Multiset.map_add, Multiset.prod_add]

/-! ### Euler factors -/

section Semiring

variable {F R : Type*} [Semiring F] [Semiring R]

/-- The Euler factor of `L(λ, T)` at `P`: the coefficient of `T ^ m` is `λ(P) ^ (m / deg P)` if
`deg P ∣ m` and `0` otherwise. For `deg P > 0` it is the geometric series
`∑_k λ(P) ^ k T ^ (k deg P)`, the inverse of `1 - λ(P) T ^ deg P`
(`TauCeti.Polynomial.one_sub_mul_lSeriesFactor`). For `deg P = 0` it is `1`
(`TauCeti.Polynomial.lSeriesFactor_of_natDegree_eq_zero`). -/
noncomputable def lSeriesFactor (lam : F[X] → R) (P : F[X]) : PowerSeries R :=
  PowerSeries.mk fun m ↦ if P.natDegree ∣ m then lam P ^ (m / P.natDegree) else 0

@[simp]
theorem coeff_lSeriesFactor (lam : F[X] → R) (P : F[X]) (m : ℕ) :
    PowerSeries.coeff m (lSeriesFactor lam P) =
      if P.natDegree ∣ m then lam P ^ (m / P.natDegree) else 0 :=
  PowerSeries.coeff_mk _ _

/-- The constant coefficient of an Euler factor is `1`, also for `deg P = 0`. -/
@[simp]
theorem constantCoeff_lSeriesFactor (lam : F[X] → R) (P : F[X]) :
    PowerSeries.constantCoeff (lSeriesFactor lam P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lSeriesFactor]
  simp

theorem lSeriesFactor_of_natDegree_eq_zero (lam : F[X] → R) {P : F[X]} (hP : P.natDegree = 0) :
    lSeriesFactor lam P = 1 := by
  ext m
  simp [hP, PowerSeries.coeff_one]

/-- For `deg P > 0`, the coefficient of `T ^ i` in `λ(P) T ^ deg P · lSeriesFactor λ P` is
`λ(P) ^ (i / deg P)` if `deg P ∣ i` and `i ≠ 0`, and `0` otherwise. -/
theorem coeff_C_mul_X_pow_mul_lSeriesFactor_of_natDegree_pos (lam : F[X] → R) {P : F[X]}
    (hP : 0 < P.natDegree) (i : ℕ) :
    PowerSeries.coeff i
        (PowerSeries.C (lam P) * PowerSeries.X ^ P.natDegree * lSeriesFactor lam P) =
      if P.natDegree ∣ i ∧ i ≠ 0 then lam P ^ (i / P.natDegree) else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_lSeriesFactor]
  set d := P.natDegree
  by_cases hdi : d ∣ i
  · obtain ⟨k, rfl⟩ := hdi
    rcases k with _ | j
    · simp [hP.ne']
    · have h : d * (j + 1) - d = d * j := by rw [mul_add_one, Nat.add_sub_cancel]
      simp [h, Nat.mul_div_cancel_left _ hP, hP.ne', Nat.le_mul_of_pos_right _ j.succ_pos,
        pow_succ']
  · have h : ¬(d ≤ i ∧ d ∣ i - d) := fun h ↦
      hdi (by simpa [Nat.sub_add_cancel h.1] using Nat.dvd_add h.2 (dvd_refl d))
    split_ifs <;> simp_all

/-- For `deg P > 0`, the Euler factor `E` satisfies `E = 1 + λ(P) T ^ deg P · E`. -/
theorem lSeriesFactor_eq_one_add (lam : F[X] → R) {P : F[X]} (hP : 0 < P.natDegree) :
    lSeriesFactor lam P =
      1 + PowerSeries.C (lam P) * PowerSeries.X ^ P.natDegree * lSeriesFactor lam P := by
  ext m
  rw [map_add, coeff_C_mul_X_pow_mul_lSeriesFactor_of_natDegree_pos lam hP, coeff_lSeriesFactor,
    PowerSeries.coeff_one]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

/-- The Euler factor is the inverse of `1 - λ(P) T ^ deg P`. -/
theorem one_sub_mul_lSeriesFactor {R : Type*} [Ring R] (lam : F[X] → R) {P : F[X]}
    (hP : 0 < P.natDegree) :
    (1 - PowerSeries.C (lam P) * PowerSeries.X ^ P.natDegree) * lSeriesFactor lam P = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact lSeriesFactor_eq_one_add lam hP

/-- Over a field, the Euler factor is `(1 - λ(P) T ^ deg P)⁻¹`. -/
theorem lSeriesFactor_eq_inv {K : Type*} [Field K] (lam : F[X] → K) {P : F[X]}
    (hP : 0 < P.natDegree) :
    lSeriesFactor lam P = (1 - PowerSeries.C (lam P) * PowerSeries.X ^ P.natDegree)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one, mul_comm, one_sub_mul_lSeriesFactor lam hP]
  simp [hP.ne']

/-- The coefficients of `D_P = λ(P) deg P · X ^ deg P · lSeriesFactor λ P`. -/
theorem coeff_C_mul_X_pow_mul_lSeriesFactor (lam : F[X] → R) (P : F[X]) (i : ℕ) :
    PowerSeries.coeff i (PowerSeries.C (lam P * P.natDegree) * PowerSeries.X ^ P.natDegree *
        lSeriesFactor lam P) =
      if P.natDegree ∣ i ∧ i ≠ 0 then P.natDegree * lam P ^ (i / P.natDegree) else 0 := by
  rcases Nat.eq_zero_or_pos P.natDegree with hP | hP
  · simp [hP]
  have h : PowerSeries.C (lam P * P.natDegree) * PowerSeries.X ^ P.natDegree *
      lSeriesFactor lam P = PowerSeries.C (P.natDegree : R) *
        (PowerSeries.C (lam P) * PowerSeries.X ^ P.natDegree * lSeriesFactor lam P) := by
    rw [← Nat.cast_comm P.natDegree (lam P), map_mul]
    simp only [mul_assoc]
  rw [h, PowerSeries.coeff_C_mul, coeff_C_mul_X_pow_mul_lSeriesFactor_of_natDegree_pos lam hP]
  split_ifs <;> simp

end Semiring

/-! ### The logarithmic derivative of the Euler factors -/

section CommSemiring

variable {F R : Type*} [Semiring F] [CommSemiring R]

/-- The logarithmic derivative of an Euler factor: `X E' = D E` with
`D = λ(P) deg P · X ^ deg P · E`, where `E = lSeriesFactor λ P`. -/
theorem X_mul_derivative_lSeriesFactor (lam : F[X] → R) (P : F[X]) :
    PowerSeries.X * PowerSeries.derivative (R := R) (lSeriesFactor lam P) =
      PowerSeries.C (lam P * P.natDegree) * PowerSeries.X ^ P.natDegree * lSeriesFactor lam P *
        lSeriesFactor lam P := by
  rcases Nat.eq_zero_or_pos P.natDegree with hP | hP
  · simp [lSeriesFactor_of_natDegree_eq_zero lam hP, hP]
  set E := lSeriesFactor lam P
  set d := P.natDegree
  have hE : E = 1 + PowerSeries.C (lam P) * PowerSeries.X ^ d * E :=
    lSeriesFactor_eq_one_add lam hP
  have hX : PowerSeries.X * PowerSeries.derivative (R := R)
      (PowerSeries.C (lam P) * PowerSeries.X ^ d) =
        PowerSeries.C (lam P * d) * PowerSeries.X ^ d := by
    rw [PowerSeries.derivative_C_mul_X_pow, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hP]
  have hd := congrArg (fun f ↦ PowerSeries.X * PowerSeries.derivative (R := R) f) hE
  simp only [map_add, Derivation.map_one_eq_zero, zero_add, PowerSeries.X_mul_derivative_mul,
    hX] at hd
  -- Both sides solve `D = C (λ(P) deg P) X ^ deg P E + λ(P) X ^ deg P D`.
  refine TauCeti.eq_of_eq_add_C_mul_X_pow_mul
    (B := PowerSeries.C (lam P * d) * PowerSeries.X ^ d * E) (a := lam P) hP hd ?_
  calc PowerSeries.C (lam P * d) * PowerSeries.X ^ d * E * E
      = PowerSeries.C (lam P * d) * PowerSeries.X ^ d * E *
          (1 + PowerSeries.C (lam P) * PowerSeries.X ^ d * E) := by rw [← hE]
    _ = _ := by ring

/-- The logarithmic derivative of a finite Euler product:
`X (∏_{P ∈ S} E_P)' = (∑_{P ∈ S} D_P) ∏_{P ∈ S} E_P`. -/
theorem X_mul_derivative_prod_lSeriesFactor (lam : F[X] → R) (S : Finset F[X]) :
    PowerSeries.X * PowerSeries.derivative (R := R) (∏ P ∈ S, lSeriesFactor lam P) =
      (∑ P ∈ S, PowerSeries.C (lam P * P.natDegree) * PowerSeries.X ^ P.natDegree *
        lSeriesFactor lam P) * ∏ P ∈ S, lSeriesFactor lam P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert Q S hQ ih =>
    rw [prod_insert hQ, sum_insert hQ, PowerSeries.X_mul_derivative_mul, ih,
      X_mul_derivative_lSeriesFactor]
    ring

end CommSemiring

/-! ### The `L`-series -/

section LSeries

variable {F R : Type*} [CommSemiring F]

/-- The `L`-series of a function `λ` on `F[X]`: the coefficient of `T ^ d` sums `λ` over the
polynomials `monicOfCoeff c`, `c : Fin d → F`
(`TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff`). For a nontrivial `F` (for instance a
field) these are the monic polynomials of degree `d`, so
`L(λ, T) = ∑_d (∑_{g monic, deg g = d} λ(g)) T ^ d` (`TauCeti.Polynomial.coeff_lSeries`). -/
noncomputable def lSeries [Finite F] [AddCommMonoid R] (lam : F[X] → R) : PowerSeries R :=
  letI := Fintype.ofFinite F
  PowerSeries.mk fun d ↦ ∑ c : Fin d → F, lam (monicOfCoeff c)

/-- The `L`-series depends only on the values of `λ` on monic polynomials. -/
theorem lSeries_congr [Finite F] [AddCommMonoid R] {lam mu : F[X] → R}
    (h : ∀ g : F[X], g.Monic → lam g = mu g) : lSeries lam = lSeries mu := by
  rw [lSeries, lSeries]
  exact congrArg PowerSeries.mk (funext fun d ↦ sum_congr rfl fun c _ ↦ h _ (monic_monicOfCoeff c))

variable [Semiring R]

/-- The degree-`d` coefficient of `L(λ, T)` is the sum of `λ` over the polynomials
`monicOfCoeff c`, `c : Fin d → F`. -/
theorem coeff_lSeries_eq_sum_monicOfCoeff [Fintype F] (lam : F[X] → R) (d : ℕ) :
    PowerSeries.coeff d (lSeries lam) = ∑ c : Fin d → F, lam (monicOfCoeff c) := by
  rw [lSeries, PowerSeries.coeff_mk]
  convert rfl

variable [Finite F]

/-- For a nontrivial `F`, the degree-`d` coefficient of `L(λ, T)` is the sum of `λ` over the monic
polynomials of degree `d`. -/
@[simp]
theorem coeff_lSeries [Nontrivial F] (lam : F[X] → R) (d : ℕ) :
    PowerSeries.coeff d (lSeries lam) = ∑ g ∈ monicsOfDegree F d, lam g := by
  have := Fintype.ofFinite F
  rw [coeff_lSeries_eq_sum_monicOfCoeff, sum_monicsOfDegree]

/-- The constant coefficient of `L(λ, T)` is `λ 1`. -/
@[simp]
theorem constantCoeff_lSeries (lam : F[X] → R) :
    PowerSeries.constantCoeff (lSeries lam) = lam 1 := by
  have := Fintype.ofFinite F
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lSeries_eq_sum_monicOfCoeff]
  simp

/-- The `L`-series of a function multiplicative on monic polynomials has constant
coefficient `1`. -/
theorem constantCoeff_lSeries_of_isMonicMultiplicative {lam : F[X] → R}
    (hlam : IsMonicMultiplicative lam) : PowerSeries.constantCoeff (lSeries lam) = 1 := by
  rw [constantCoeff_lSeries, hlam.map_one]

/-! ### The polynomial criterion -/

/-- **The polynomial criterion.** If the coefficient sums of `L(λ, T)` vanish in every degree
`d ≥ d₀`, then `L(λ, T)` is a polynomial of degree less than `d₀` (the zero polynomial if
`d₀ = 0`). -/
theorem exists_degree_lt_coe_eq_lSeries (lam : F[X] → R) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, PowerSeries.coeff d (lSeries lam) = 0) :
    ∃ p : R[X], p.degree < d₀ ∧ (p : PowerSeries R) = lSeries lam :=
  (lSeries lam).exists_degree_lt_coe_eq h

end LSeries

/-- The degree-`1` coefficient of `L(λ, T)` is `∑ a : F, λ (X - C a)`. -/
theorem coeff_one_lSeries {F R : Type*} [CommRing F] [Fintype F] [Semiring R] (lam : F[X] → R) :
    PowerSeries.coeff 1 (lSeries lam) = ∑ a : F, lam (X - C a) := by
  rw [coeff_lSeries_eq_sum_monicOfCoeff, ← (Equiv.funUnique (Fin 1) F).symm.sum_comp]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ fun a ↦ ?_
  congr 1
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact Subsingleton.elim _ _
  · rw [Equiv.neg_apply, ← monicOfCoeff_coeff (monic_X_sub_C (-a)) (natDegree_X_sub_C (-a))]
    congr 1
    ext i
    simp [Fin.eq_zero i]

/-! ### The power sums -/

section PowerSum

variable {F R : Type*} [Semiring F] [Finite F] [Semiring R]

open Classical in
/-- The power sum `S_n(λ) = ∑_P deg P · λ(P) ^ (n / deg P)` over the monic irreducible `P` whose
degree divides `n`; it is `0` for `n = 0` (`TauCeti.Polynomial.lSeriesPowerSum_zero`). -/
noncomputable def lSeriesPowerSum (lam : F[X] → R) (n : ℕ) : R :=
  ∑ P ∈ n.divisors.biUnion fun e ↦ (finite_monicIrreduciblesOfDegree F e).toFinset,
    (P.natDegree : R) * lam P ^ (n / P.natDegree)

@[simp]
theorem lSeriesPowerSum_zero (lam : F[X] → R) : lSeriesPowerSum lam 0 = 0 := by
  simp [lSeriesPowerSum]

/-- `S_n(λ)` summed degree by degree: over the divisors `e` of `n`, and over the monic irreducible
`P` of degree `e`. -/
theorem lSeriesPowerSum_eq_sum_divisors (lam : F[X] → R) (n : ℕ) :
    lSeriesPowerSum lam n = ∑ e ∈ n.divisors,
      ∑ P ∈ (finite_monicIrreduciblesOfDegree F e).toFinset, (e : R) * lam P ^ (n / e) := by
  classical
  rw [lSeriesPowerSum, sum_biUnion]
  · refine sum_congr rfl fun e _ ↦ sum_congr rfl fun P hP ↦ ?_
    rw [(mem_monicIrreduciblesOfDegree_iff.1 ((Set.Finite.mem_toFinset _).1 hP)).2.2]
  · intro e₁ _ e₂ _ he
    refine disjoint_left.2 fun P hP₁ hP₂ ↦ he ?_
    rw [Set.Finite.mem_toFinset, mem_monicIrreduciblesOfDegree_iff] at hP₁ hP₂
    exact hP₁.2.2.symm.trans hP₂.2.2

/-- The power sums depend only on the values of `λ` on monic polynomials. -/
theorem lSeriesPowerSum_congr {lam mu : F[X] → R} (h : ∀ g : F[X], g.Monic → lam g = mu g)
    (n : ℕ) : lSeriesPowerSum lam n = lSeriesPowerSum mu n := by
  rw [lSeriesPowerSum_eq_sum_divisors, lSeriesPowerSum_eq_sum_divisors]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun P hP ↦ ?_
  rw [h P (mem_monicIrreduciblesOfDegree_iff.1 ((Set.Finite.mem_toFinset _).1 hP)).1]

/-- `S_n(λ)` is the sum over any finset `S` whose elements are exactly the monic irreducible `P`
with `deg P ∣ n`, for `n ≠ 0`; for `n = 0` such an `S` is empty. -/
theorem lSeriesPowerSum_eq_sum (lam : F[X] → R) {n : ℕ} {S : Finset F[X]}
    (hS : ∀ P, P ∈ S ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n ∧ n ≠ 0) :
    lSeriesPowerSum lam n = ∑ P ∈ S, (P.natDegree : R) * lam P ^ (n / P.natDegree) := by
  classical
  rw [lSeriesPowerSum]
  refine sum_congr (ext fun P ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_biUnion, Nat.mem_divisors, Set.Finite.mem_toFinset,
    mem_monicIrreduciblesOfDegree_iff, hS]
  constructor
  · rintro ⟨e, he, hPm, hPirr, rfl⟩
    exact ⟨hPm, hPirr, he⟩
  · rintro ⟨hPm, hPirr, he⟩
    exact ⟨_, he, hPm, hPirr, rfl⟩

/-- Once `S` contains every monic irreducible of degree at most `i`, the coefficient of `T ^ i`
in `∑_{P ∈ S} D_P` is `S_i(λ)`. -/
theorem sum_ite_eq_lSeriesPowerSum (lam : F[X] → R) {S : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {i : ℕ}
    (hi : ∀ P : F[X], P.Monic → Irreducible P → P.natDegree ≤ i → P ∈ S) :
    ∑ P ∈ S, (if P.natDegree ∣ i ∧ i ≠ 0 then (P.natDegree : R) * lam P ^ (i / P.natDegree)
      else 0) = lSeriesPowerSum lam i := by
  rw [← sum_filter]
  refine (lSeriesPowerSum_eq_sum lam fun P ↦ ?_).symm
  rw [mem_filter]
  exact ⟨fun ⟨hP, h⟩ ↦ ⟨(hS P hP).1, (hS P hP).2, h⟩, fun ⟨hPm, hPirr, hdi, hi0⟩ ↦
    ⟨hi P hPm hPirr (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdi), hdi, hi0⟩⟩

end PowerSum

section Field

variable {F R : Type*} [Field F] [Finite F] [CommSemiring R]

/-! ### The finite Euler product -/

/-- **The finite Euler product.** For a finite set `S` of monic irreducible polynomials, the
coefficient of `T ^ n` in `∏_{P ∈ S} lSeriesFactor λ P` is the sum of `λ` over the monic
polynomials of degree `n` whose irreducible factors lie in `S`. -/
theorem coeff_prod_lSeriesFactor [DecidableEq F] {lam : F[X] → R}
    (hlam : IsMonicMultiplicative lam) {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (n : ℕ) :
    PowerSeries.coeff n (∏ P ∈ S, lSeriesFactor lam P) =
      ∑ g ∈ (monicsOfDegree F n).filter (fun g ↦ (normalizedFactors g).toFinset ⊆ S), lam g := by
  rw [PowerSeries.coeff_prod]
  simp only [coeff_lSeriesFactor, prod_ite_zero, ← sum_filter]
  rw [← sum_finsuppAntidiag_eq_sum_monicsOfDegree hS n lam]
  exact sum_congr rfl fun l _ ↦ (hlam.map_prod_pow _ _ _ fun P hP ↦ (hS P hP).1).symm

/-- Once `S` contains every monic irreducible of degree at most `n`, the coefficient of `T ^ n`
in the finite Euler product over `S` is that of `L(λ, T)`. -/
theorem coeff_prod_lSeriesFactor_eq_coeff_lSeries {lam : F[X] → R}
    (hlam : IsMonicMultiplicative lam) {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    {n : ℕ} (hn : ∀ P : F[X], P.Monic → Irreducible P → P.natDegree ≤ n → P ∈ S) :
    PowerSeries.coeff n (∏ P ∈ S, lSeriesFactor lam P) = PowerSeries.coeff n (lSeries lam) := by
  classical
  rw [coeff_prod_lSeriesFactor hlam hS, coeff_lSeries, filter_true_of_mem]
  intro g hg P hP
  have hgm := mem_monicsOfDegree.1 hg
  have hPg : P ∈ normalizedFactors g := Multiset.mem_toFinset.1 hP
  refine hn P (hgm.1.monic_of_mem_normalizedFactors hPg) (irreducible_of_normalized_factor P hPg) ?_
  rw [← hgm.2]
  exact natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hPg) hgm.1.ne_zero

/-! ### The Euler product -/

section EulerProduct

open PowerSeries.WithPiTopology

variable [TopologicalSpace R]

/-- **The Euler product**, with the factors `lSeriesFactor λ P` over the monic irreducible `P`,
in the coefficientwise topology. -/
theorem hasProd_lSeriesFactor {lam : F[X] → R} (hlam : IsMonicMultiplicative lam) :
    HasProd (fun P : {P : F[X] // P.Monic ∧ Irreducible P} ↦ lSeriesFactor lam P)
      (lSeries lam) := by
  classical
  simp only [HasProd, SummationFilter.unconditional_filter]
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  obtain ⟨S, -, hSn⟩ := exists_finset_monic_irreducible_mem_of_natDegree_le F n
  refine tendsto_atTop_of_eventually_const (i₀ := S.subtype _) fun s hs ↦ ?_
  have hS : ∀ P ∈ s.map (Function.Embedding.subtype _), P.Monic ∧ Irreducible P := by
    intro P hP
    obtain ⟨Q, -, rfl⟩ := mem_map.1 hP
    exact Q.property
  have hprod : ∏ P ∈ s, lSeriesFactor lam (P : F[X]) =
      ∏ P ∈ s.map (Function.Embedding.subtype _), lSeriesFactor lam P := by
    simp only [prod_map, Function.Embedding.coe_subtype]
  rw [hprod]
  exact coeff_prod_lSeriesFactor_eq_coeff_lSeries hlam hS fun P hPm hPirr hPn ↦
    mem_map.2 ⟨⟨P, hPm, hPirr⟩, hs (mem_subtype.2 (hSn P hPm hPirr hPn)), rfl⟩

/-- **The Euler product** as an infinite product of the factors `lSeriesFactor λ P`, for values
in a Hausdorff space. -/
theorem lSeries_eq_tprod_lSeriesFactor [T2Space R] {lam : F[X] → R}
    (hlam : IsMonicMultiplicative lam) :
    lSeries lam = ∏' P : {P : F[X] // P.Monic ∧ Irreducible P}, lSeriesFactor lam P :=
  (hasProd_lSeriesFactor hlam).tprod_eq.symm

/-- **The Euler product** `L(λ, T) = ∏_P (1 - λ(P) T ^ deg P)⁻¹` over the monic irreducible `P`,
for values in a field. -/
theorem hasProd_inv_one_sub_lSeries {K : Type*} [Field K] [TopologicalSpace K] {lam : F[X] → K}
    (hlam : IsMonicMultiplicative lam) :
    HasProd (fun P : {P : F[X] // P.Monic ∧ Irreducible P} ↦
      (1 - PowerSeries.C (lam P) * PowerSeries.X ^ (P : F[X]).natDegree)⁻¹) (lSeries lam) := by
  convert hasProd_lSeriesFactor hlam using 2 with P
  exact (lSeriesFactor_eq_inv lam P.property.2.natDegree_pos).symm

/-- **The Euler product** as an infinite product, for values in a Hausdorff topological field. -/
theorem lSeries_eq_tprod {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    {lam : F[X] → K} (hlam : IsMonicMultiplicative lam) :
    lSeries lam = ∏' P : {P : F[X] // P.Monic ∧ Irreducible P},
      (1 - PowerSeries.C (lam P) * PowerSeries.X ^ (P : F[X]).natDegree)⁻¹ := by
  rw [lSeries_eq_tprod_lSeriesFactor hlam]
  exact tprod_congr fun P ↦ lSeriesFactor_eq_inv lam P.property.2.natDegree_pos

end EulerProduct

/-! ### The logarithmic derivative of the `L`-series -/

/-- **The logarithmic derivative** of the `L`-series: `X L' = (∑_n S_n(λ) X ^ n) L`. -/
theorem X_mul_derivative_lSeries {lam : F[X] → R} (hlam : IsMonicMultiplicative lam) :
    PowerSeries.X * PowerSeries.derivative (R := R) (lSeries lam) =
      PowerSeries.mk (lSeriesPowerSum lam) * lSeries lam := by
  classical
  ext n
  obtain ⟨S, hS, hSn⟩ := exists_finset_monic_irreducible_mem_of_natDegree_le F n
  have hA : ∀ j ≤ n, PowerSeries.coeff j (∏ P ∈ S, lSeriesFactor lam P) =
      PowerSeries.coeff j (lSeries lam) := fun j hj ↦
    coeff_prod_lSeriesFactor_eq_coeff_lSeries hlam hS fun P hPm hPirr hPd ↦
      hSn P hPm hPirr (hPd.trans hj)
  have hB : ∀ i ≤ n, PowerSeries.coeff i (∑ P ∈ S, PowerSeries.C (lam P * P.natDegree) *
      PowerSeries.X ^ P.natDegree * lSeriesFactor lam P) = lSeriesPowerSum lam i := by
    intro i hi
    rw [map_sum, sum_congr rfl fun P _ ↦ coeff_C_mul_X_pow_mul_lSeriesFactor lam P i]
    exact sum_ite_eq_lSeriesPowerSum lam hS fun P hPm hPirr hPd ↦ hSn P hPm hPirr (hPd.trans hi)
  rw [PowerSeries.coeff_X_mul_derivative, ← hA n le_rfl, ← PowerSeries.coeff_X_mul_derivative,
    X_mul_derivative_prod_lSeriesFactor lam S, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij hij ↦ ?_
  have := mem_antidiagonal.1 hij
  rw [hA ij.2 (by omega), hB ij.1 (by omega), PowerSeries.coeff_mk]

/-- **The logarithmic derivative** of the `L`-series over a field:
`X L' / L = ∑_n S_n(λ) X ^ n`. -/
theorem X_mul_derivative_lSeries_mul_inv {K : Type*} [Field K] {lam : F[X] → K}
    (hlam : IsMonicMultiplicative lam) :
    PowerSeries.X * PowerSeries.derivative (R := K) (lSeries lam) * (lSeries lam)⁻¹ =
      PowerSeries.mk (lSeriesPowerSum lam) := by
  rw [X_mul_derivative_lSeries hlam, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  rw [constantCoeff_lSeries_of_isMonicMultiplicative hlam]
  exact one_ne_zero

end Field

/-! ### Lifted sums and the root-power identity -/

section ExtensionSum

open TauCeti.FiniteField

variable {F : Type*} [Field F]

/-- The lifted sum `∑_{α ∈ E} λ(minpoly F α) ^ ([E : F] / deg(minpoly F α))` over a finite
extension `E / F`. Over a finite field `F` this equals the `L`-series power sum
`lSeriesPowerSum lam (Module.finrank F E)`
(`TauCeti.Polynomial.lSeriesPowerSum_eq_extensionSum`). -/
noncomputable def extensionSum (E : Type*) [Field E] [Finite E] [Algebra F E] {R : Type*}
    [Semiring R] (lam : F[X] → R) : R :=
  letI := Fintype.ofFinite E
  ∑ α : E, lam (minpoly F α) ^ (Module.finrank F E / (minpoly F α).natDegree)

/-- The defining sum of `TauCeti.Polynomial.extensionSum`, using any `Fintype` enumeration of
`E`. -/
theorem extensionSum_def (E : Type*) [Field E] [Fintype E] [Algebra F E] {R : Type*} [Semiring R]
    (lam : F[X] → R) :
    extensionSum E lam =
      ∑ α : E, lam (minpoly F α) ^ (Module.finrank F E / (minpoly F α).natDegree) := by
  unfold extensionSum
  congr!

/-- `TauCeti.Polynomial.extensionSum` depends only on the values of `λ` on monic irreducible
polynomials. -/
theorem extensionSum_congr (E : Type*) [Field E] [Finite E] [Algebra F E] {R : Type*} [Semiring R]
    {lam mu : F[X] → R} (h : ∀ g : F[X], g.Monic → Irreducible g → lam g = mu g) :
    extensionSum E lam = extensionSum E mu := by
  have := Fintype.ofFinite E
  rw [extensionSum_def, extensionSum_def]
  refine sum_congr rfl fun α _ ↦ ?_
  have hα : IsIntegral F α := .of_finite F α
  rw [h _ (minpoly.monic hα) (minpoly.irreducible hα)]

/-- Over the trivial extension `F / F`, `extensionSum F lam = ∑ α : F, lam (X - C α)`. -/
@[simp]
theorem extensionSum_self [Fintype F] {R : Type*} [Semiring R] (lam : F[X] → R) :
    extensionSum F lam = ∑ α : F, lam (X - C α) := by
  rw [extensionSum_def]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [minpoly.eq_X_sub_C', Module.finrank_self, natDegree_X_sub_C, Nat.div_one, pow_one]

/-- Over the trivial extension `F / F`, `extensionSum F lam` is the coefficient of `T` in
`L(λ, T)`. -/
theorem extensionSum_self_eq_coeff_one [Finite F] {R : Type*} [Semiring R] (lam : F[X] → R) :
    extensionSum F lam = PowerSeries.coeff 1 (lSeries lam) := by
  have := Fintype.ofFinite F
  rw [extensionSum_self, coeff_one_lSeries]

/-- **Lifted sums equal `L`-series power sums.** For a finite extension `E / F` of finite fields,
`S_{[E:F]}(λ) = ∑_{α ∈ E} λ(minpoly F α) ^ ([E : F] / deg(minpoly F α))`. -/
theorem lSeriesPowerSum_eq_extensionSum [Finite F] (E : Type*) [Field E] [Finite E] [Algebra F E]
    {R : Type*} [Semiring R] (lam : F[X] → R) :
    lSeriesPowerSum lam (Module.finrank F E) = extensionSum E lam := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have : Module.Finite F E := .of_finite
  set n := Module.finrank F E
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  let S : Finset F[X] := Finset.univ.image (minpoly F : E → F[X])
  have hS : ∀ P : F[X], P ∈ S ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n ∧ n ≠ 0 := by
    intro P
    simp only [S, mem_image, mem_univ, true_and, ne_eq, hn, not_false_eq_true, and_true]
    constructor
    · rintro ⟨α, rfl⟩
      have hα : IsIntegral F α := .of_finite F α
      refine ⟨minpoly.monic hα, minpoly.irreducible hα, ?_⟩
      rw [← IntermediateField.adjoin.finrank hα]
      exact ⟨Module.finrank (IntermediateField.adjoin F {α}) E,
        (Module.finrank_mul_finrank F (IntermediateField.adjoin F {α}) E).symm⟩
    · rintro ⟨hPm, hPirr, hdvd⟩
      obtain ⟨α, hα⟩ := hPirr.exists_aeval_eq_zero_of_natDegree_dvd_finrank hdvd
      exact ⟨α, (minpoly.eq_of_irreducible_of_monic hPirr hα hPm).symm⟩
  rw [lSeriesPowerSum_eq_sum lam hS, extensionSum_def,
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E)) (t := S) (g := minpoly F)
      (fun α _ ↦ mem_image_of_mem _ (mem_univ α))
      fun α : E ↦ lam (minpoly F α) ^ (Module.finrank F E / (minpoly F α).natDegree)]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨α₀, -, rfl⟩ := mem_image.1 hP
  have hfib : (Finset.univ.filter fun α : E ↦ minpoly F α = minpoly F α₀) =
      (finite_orbit F α₀).toFinset := by
    ext α
    simp only [mem_filter, mem_univ, true_and, Set.Finite.mem_toFinset]
    exact (mem_orbit_iff_minpoly_eq F).symm
  rw [Finset.sum_congr rfl fun α hα ↦ by rw [(mem_filter.1 hα).2], Finset.sum_const, hfib,
    ← Set.ncard_eq_toFinset_card _ (finite_orbit F α₀), ← Nat.card_coe_set_eq,
    natCard_orbit_eq_natDegree_minpoly F α₀, nsmul_eq_mul]

/-- **The root-power identity for `lSeriesPowerSum`.** If `λ` is multiplicative on monic
polynomials and `L(λ, T) = ∏ i, (1 - ω_i T)` over a commutative ring `R`, then
`S_n(λ) = -∑ i, ω_i ^ n` for every `n ≠ 0`. -/
theorem lSeriesPowerSum_eq_neg_sum_pow [Finite F] {R : Type*} [CommRing R] {lam : F[X] → R}
    (hlam : IsMonicMultiplicative lam) {ι : Type*} [Fintype ι] (ω : ι → R)
    (hL : lSeries lam = ∏ i : ι, (1 - PowerSeries.C (ω i) * PowerSeries.X))
    {n : ℕ} (hn : n ≠ 0) :
    lSeriesPowerSum lam n = -∑ i : ι, ω i ^ n := by
  let s : Multiset R := Finset.univ.val.map ω
  let Q : PowerSeries R := 1 - PowerSeries.X
  let G : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else -1
  have hQG : Q * G = PowerSeries.X * PowerSeries.derivative (R := R) Q := by
    ext m
    rcases m with _ | m
    · simp [Q, G]
    · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_X_mul_derivative]
      rcases m with _ | m
      · simp [Q, G]
      · simp [Q, G, PowerSeries.coeff_X]
  have hs : (s.map fun a : R ↦ PowerSeries.rescale a (Q.map (algebraMap R R))).prod =
      lSeries lam := by
    rw [hL, Finset.prod_eq_multiset_prod]
    dsimp only [s]
    rw [Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ ↦ ?_)
    simp [Q, PowerSeries.map_id, PowerSeries.rescale_X]
  have hlog := PowerSeries.X_mul_derivative_multiset_prod_rescale hQG s
  rw [hs, X_mul_derivative_lSeries hlam] at hlog
  have hunit : IsUnit (lSeries lam) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_lSeries_of_isMonicMultiplicative hlam]
    exact isUnit_one
  have hser : PowerSeries.mk (lSeriesPowerSum lam) =
      PowerSeries.mk fun m ↦ algebraMap R R (PowerSeries.coeff m G) * (s.map (· ^ m)).sum :=
    hunit.mul_left_cancel (by rw [mul_comm (lSeries lam), hlog])
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  simp only [PowerSeries.coeff_mk, G, hn, ↓reduceIte, map_neg, map_one, neg_one_mul,
    s, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] at hcoeff
  exact hcoeff

/-- **The root-power identity.** If `λ` is multiplicative on monic polynomials and
`L(λ, T) = ∏ i, (1 - ω_i T)` over a commutative ring `R`, then
`extensionSum E lam = -∑ i, ω_i ^ [E : F]` for every finite extension `E / F`. -/
theorem extensionSum_eq_neg_sum_pow [Finite F] (E : Type*) [Field E] [Finite E] [Algebra F E]
    {R : Type*} [CommRing R] {lam : F[X] → R} (hlam : IsMonicMultiplicative lam)
    {ι : Type*} [Fintype ι] (ω : ι → R)
    (hL : lSeries lam = ∏ i : ι, (1 - PowerSeries.C (ω i) * PowerSeries.X)) :
    extensionSum E lam = -∑ i : ι, ω i ^ Module.finrank F E := by
  have : Module.Finite F E := .of_finite
  rw [← lSeriesPowerSum_eq_extensionSum,
    lSeriesPowerSum_eq_neg_sum_pow hlam ω hL Module.finrank_pos.ne']

/-- **The lifted sum from the reciprocal roots.** If `λ` is multiplicative on monic polynomials
and `L(λ, T) = ∏ i, (1 - ω_i T)` over a normed field with every `‖ω_i‖ ≤ √q`, `q` the size of
`F`, then `‖extensionSum E lam‖ ≤ k √#E` for every finite extension `E / F`, `k` being the
number of factors. -/
theorem norm_extensionSum_le [Finite F] (E : Type*) [Field E] [Finite E] [Algebra F E]
    {𝕜 : Type*} [NormedField 𝕜] {lam : F[X] → 𝕜} (hlam : IsMonicMultiplicative lam)
    {ι : Type*} [Fintype ι] (ω : ι → 𝕜)
    (hL : lSeries lam = ∏ i : ι, (1 - PowerSeries.C (ω i) * PowerSeries.X))
    (hω : ∀ i, ‖ω i‖ ≤ √(Nat.card F)) :
    ‖extensionSum E lam‖ ≤ Fintype.card ι * √(Nat.card E) := by
  have : Module.Finite F E := .of_finite
  rw [extensionSum_eq_neg_sum_pow E hlam ω hL, norm_neg, Module.natCard_eq_pow_finrank (K := F),
    Nat.cast_pow, Real.sqrt_pow (Nat.cast_nonneg _)]
  exact TauCeti.norm_sum_pow_le hω

/-- **Reciprocal roots from bounds over all extensions.** Let `F` be a finite field with `q`
elements and `ω_i` elements of a normed field of characteristic zero. If the `[E : F]`-th power
sum of the `ω_i` is at most `C √q ^ [E : F]` in norm for every finite extension `E : Type` of
`F`, then every `ω_i` has norm at most `√q`. -/
theorem _root_.TauCeti.norm_le_sqrt_of_forall_extension {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    [Finite F] {ι : Type*} [Fintype ι] {ω : ι → 𝕜} {C : ℝ}
    (h : ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
      ‖∑ i, ω i ^ Module.finrank F E‖ ≤ C * √(Nat.card F) ^ Module.finrank F E) (i : ι) :
    ‖ω i‖ ≤ √(Nat.card F) := by
  refine norm_le_of_norm_sum_pow_le (C := C) (Real.sqrt_nonneg _) (n₀ := 1) (fun n hn ↦ ?_) i
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero n := ⟨by omega⟩
  let _ : Fintype (FiniteField.Extension F (ringChar F) n) := Fintype.ofFinite _
  simpa only [FiniteField.finrank_extension] using h (FiniteField.Extension F (ringChar F) n)

end ExtensionSum

section Splitting

/-- **Splitting an `L`-polynomial.** If `λ` is multiplicative on monic polynomials and its
`L`-series over an algebraically closed field `K` is a polynomial of degree less than `d`, then
`L(λ, T) = ∏_{i < k} (1 - ω_i T)` with `k < d`. -/
theorem exists_lSeries_eq_prod_of_degree_lt {F K : Type*} [CommSemiring F] [Finite F] [Field K]
    [IsAlgClosed K] {lam : F[X] → K} (hlam : IsMonicMultiplicative lam) {P : K[X]} {d : ℕ}
    (hP : P.degree < d) (hPL : (P : PowerSeries K) = lSeries lam) :
    ∃ (k : ℕ) (ω : Fin k → K), k < d ∧
      lSeries lam = ∏ i, (1 - PowerSeries.C (ω i) * PowerSeries.X) := by
  have h0 : P.coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff hPL
    rwa [_root_.Polynomial.constantCoeff_coe, constantCoeff_lSeries_of_isMonicMultiplicative hlam]
      at h
  have hp0 : P ≠ 0 := by rintro rfl; simp at h0
  let l := P.roots.toList
  refine ⟨l.length, fun i ↦ l[i.val]⁻¹, ?_, ?_⟩
  · rw [Multiset.length_toList]
    exact (card_roots' P).trans_lt ((natDegree_lt_iff_degree_lt hp0).2 hP)
  · dsimp only
    rw [← hPL, Fin.prod_univ_fun_getElem l fun α ↦ 1 - PowerSeries.C α⁻¹ * PowerSeries.X,
      Multiset.prod_map_toList]
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_coeff_zero_eq_one h0]
    rw [← _root_.Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def, _root_.Polynomial.coeToPowerSeries.ringHom_apply]

end Splitting

end TauCeti.Polynomial
