/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Conductor
public import TauCeti.NumberTheory.KloostermanSum.LowMoments

/-!
# Euler factors of the Kloosterman moment motives

Let `p` be a prime and `Z_k(p; T)` the generating series of the `k`-th symmetric-power moments of
the rank-two Kloosterman sums over the finite fields of characteristic `p`. Fresán, Sabbah and Yu
[FSY, §5.1] read off the Euler factor at `p` of the `L`-function of the `k`-th moment motive from
`Z_k(p; T)` by removing the factors that come from the boundary of `𝔾_m` and adding the
inertia-invariant lines of the motive at `p`. This file defines these factors as power series
over `ℂ`; they are the local factors of the moment `L`-functions.

* **Odd `k`** [FSY, (5.13)]. The inverse Euler factor is
  `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹ ∏_{a ∈ Θ⁺_p} (1 - λ_a T)`, where `Θ⁺_p` is
  `TauCeti.kloostermanThetaPlus k p` and `λ_a = ((-1)^{(1 + ap)/2} 2 a' / p) p^{(k + 1)/2}`, with
  `a' = a / p^{v_p(a)}` and Legendre's symbol, is the Frobenius eigenvalue on the extra
  inertia-invariant line indexed by `a` [FSY, Theorem 5.8].
* **Even `k`, odd `p`** [FSY, (5.22)]. The inverse Euler factor is
  `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹ (1 - p^{k/2} T)^{-δ_{4 ∣ k}}`. At `p = 2` the even Euler
  factor is unknown and is set to `1`, so that the attached Dirichlet series is the Euler product
  over the odd primes.

That `L_k(p; T)⁻¹` is the reciprocal characteristic polynomial of Frobenius on the
inertia invariants of the `ℓ`-adic realization of the motive, independent of `ℓ`, needs the
cohomology of the Kloosterman sheaves and is not proved here. What is proved here: every factor has
constant coefficient `1`, there are no extra lines when `k < p²` (in particular at every prime
`p > k`), and the factors are computed in the low cases, from the evaluations of `Z_k` for
`k ≤ 4`. For `k = 1, 2, 4` every factor is `1`, and for `k = 3` the inverse Euler factor at `p` is
`1 - (p | 3) p² T`, the inverse Euler factor at `p` of `L(s - 2, χ_{-3})`.

## Main definitions

* `TauCeti.kloostermanThetaPlusEigenvalue k p a`: the eigenvalue `λ_a`.
* `TauCeti.kloostermanOddEulerFactorInv k p`, `TauCeti.kloostermanOddEulerFactor k p`: the inverse
  Euler factor and the Euler factor of the odd moment motive at a prime `p`; the latter is `1` at
  non-primes.
* `TauCeti.kloostermanEvenEulerFactorInv k p`, `TauCeti.kloostermanEvenEulerFactor k p`: the
  same for the even moment motive at an odd prime `p`; the latter is `1` at `p = 2` and at
  non-primes.

## Main results

* `TauCeti.constantCoeff_kloostermanOddEulerFactor`,
  `TauCeti.constantCoeff_kloostermanEvenEulerFactor`: every Euler factor has constant
  coefficient `1`.
* `TauCeti.kloostermanOddEulerFactorInv_of_lt_sq`, `TauCeti.kloostermanOddEulerFactorInv_two_right`:
  `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹` when `k < p²` and when `p = 2`.
* `TauCeti.kloostermanOddEulerFactor_one`, `TauCeti.kloostermanEvenEulerFactor_two`,
  `TauCeti.kloostermanEvenEulerFactor_four`: the Euler factors for `k = 1, 2, 4` are all `1`.
* `TauCeti.kloostermanOddEulerFactorInv_three`: `L_3(p; T)⁻¹ = 1 - (p | 3) p² T`.

## References

* [FSY] J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. **171** (2022), 1649–1747, §5.1: Theorem 5.8 and (5.13) for odd `k`, Theorem 5.17 and (5.22)
  for even `k`.
-/

public section

noncomputable section

open PowerSeries Finset

namespace TauCeti

variable {p : ℕ}

/-! ### The odd moment motives -/

/-- The Frobenius eigenvalue `λ_a = ((-1)^{(1 + ap)/2} 2 a' / p) p^{(k + 1)/2}`, with
`a' = a / p^{v_p(a)}` and Legendre's symbol, on the inertia-invariant line of the `k`-th odd moment
motive at an odd prime `p` indexed by `a ∈ Θ⁺_p` [FSY, Theorem 5.8 and Remark 5.12]. It unfolds by
`kloostermanThetaPlusEigenvalue_def`. -/
def kloostermanThetaPlusEigenvalue (k p : ℕ) [Fact p.Prime] (a : ℕ) : ℂ :=
  legendreSym p ((-1) ^ ((1 + a * p) / 2) * 2 * (ordCompl[p] a : ℕ)) * (p : ℂ) ^ ((k + 1) / 2)

theorem kloostermanThetaPlusEigenvalue_def (k p : ℕ) [Fact p.Prime] (a : ℕ) :
    kloostermanThetaPlusEigenvalue k p a =
      legendreSym p ((-1) ^ ((1 + a * p) / 2) * 2 * (ordCompl[p] a : ℕ)) *
        (p : ℂ) ^ ((k + 1) / 2) :=
  (rfl)

/-- The inverse Euler factor `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹ ∏_{a ∈ Θ⁺_p} (1 - λ_a T)` of the
`k`-th odd moment motive at a prime `p` [FSY, (5.13)], where `λ_a` is
`kloostermanThetaPlusEigenvalue k p a`. It unfolds by `kloostermanOddEulerFactorInv_def`. -/
def kloostermanOddEulerFactorInv (k p : ℕ) [Fact p.Prime] : ℂ⟦X⟧ :=
  symPowerKloostermanMomentSeries p k * (1 - X)⁻¹ *
    ∏ a ∈ kloostermanThetaPlus k p, (1 - C (kloostermanThetaPlusEigenvalue k p a) * X)

theorem kloostermanOddEulerFactorInv_def (k p : ℕ) [Fact p.Prime] :
    kloostermanOddEulerFactorInv k p =
      symPowerKloostermanMomentSeries p k * (1 - X)⁻¹ *
        ∏ a ∈ kloostermanThetaPlus k p, (1 - C (kloostermanThetaPlusEigenvalue k p a) * X) :=
  (rfl)

/-- The Euler factor `L_k(p; T)` of the `k`-th odd moment motive at a prime `p`, the inverse of
`kloostermanOddEulerFactorInv k p`, and `1` at non-primes. -/
def kloostermanOddEulerFactor (k p : ℕ) : ℂ⟦X⟧ :=
  if hp : p.Prime then
    haveI := Fact.mk hp
    (kloostermanOddEulerFactorInv k p)⁻¹
  else 1

theorem kloostermanOddEulerFactor_of_prime (k p : ℕ) [Fact p.Prime] :
    kloostermanOddEulerFactor k p = (kloostermanOddEulerFactorInv k p)⁻¹ := by
  rw [kloostermanOddEulerFactor, dite_eq_left Fact.out]

theorem kloostermanOddEulerFactor_of_not_prime (k : ℕ) (hp : ¬p.Prime) :
    kloostermanOddEulerFactor k p = 1 := by
  rw [kloostermanOddEulerFactor, dite_eq_right hp]

@[simp]
theorem constantCoeff_kloostermanOddEulerFactorInv (k p : ℕ) [Fact p.Prime] :
    constantCoeff (kloostermanOddEulerFactorInv k p) = 1 := by
  simp [kloostermanOddEulerFactorInv_def, map_prod]

/-- Every odd Euler factor has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_kloostermanOddEulerFactor (k p : ℕ) :
    constantCoeff (kloostermanOddEulerFactor k p) = 1 := by
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [kloostermanOddEulerFactor_of_prime, constantCoeff_inv,
      constantCoeff_kloostermanOddEulerFactorInv, inv_one]
  · rw [kloostermanOddEulerFactor_of_not_prime k hp, map_one]

/-- There are no extra inertia-invariant lines when `k < p²`, in particular at every prime
`p > k`: then `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹`. -/
theorem kloostermanOddEulerFactorInv_of_lt_sq {k : ℕ} [Fact p.Prime] (h : k < p ^ 2) :
    kloostermanOddEulerFactorInv k p = symPowerKloostermanMomentSeries p k * (1 - X)⁻¹ := by
  rw [kloostermanOddEulerFactorInv_def, kloostermanThetaPlus_eq_empty_of_lt_sq h, prod_empty,
    mul_one]

/-- At `p = 2` there are no extra lines, `Θ⁺_2 = ∅`, and `L_k(2; T)⁻¹ = Z_k(2; T) (1 - T)⁻¹`. -/
theorem kloostermanOddEulerFactorInv_two_right (k : ℕ) :
    kloostermanOddEulerFactorInv k 2 = symPowerKloostermanMomentSeries 2 k * (1 - X)⁻¹ := by
  rw [kloostermanOddEulerFactorInv_def, kloostermanThetaPlus_two, prod_empty, mul_one]

/-- `(1 - X) (1 - X)⁻¹ = 1` in `ℂ⟦X⟧`. -/
private theorem one_sub_X_mul_inv : (1 - X : ℂ⟦X⟧) * (1 - X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- For `k = 1` every inverse Euler factor is `1`. -/
theorem kloostermanOddEulerFactorInv_one (p : ℕ) [Fact p.Prime] :
    kloostermanOddEulerFactorInv 1 p = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [kloostermanOddEulerFactorInv_of_lt_sq (by nlinarith), symPowerKloostermanMomentSeries_one,
    one_sub_X_mul_inv]

/-- For `k = 1` every Euler factor is `1`. -/
@[simp]
theorem kloostermanOddEulerFactor_one : kloostermanOddEulerFactor 1 = 1 := by
  funext p
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [kloostermanOddEulerFactor_of_prime, kloostermanOddEulerFactorInv_one, inv_one,
      Pi.one_apply]
  · rw [kloostermanOddEulerFactor_of_not_prime 1 hp, Pi.one_apply]

/-- For `k = 3` the inverse Euler factor at `p` is `1 - (p | 3) p² T`; in particular it is `1` at
`p = 3`. -/
theorem kloostermanOddEulerFactorInv_three (p : ℕ) [Fact p.Prime] :
    kloostermanOddEulerFactorInv 3 p = 1 - C ((legendreSym 3 p : ℂ) * p ^ 2) * X := by
  have hp := (Fact.out : p.Prime).two_le
  rw [kloostermanOddEulerFactorInv_of_lt_sq (by nlinarith), symPowerKloostermanMomentSeries_three,
    mul_right_comm, one_sub_X_mul_inv, one_mul]

/-- For `k = 3` the Euler factor at `p` is `(1 - (p | 3) p² T)⁻¹`. -/
theorem kloostermanOddEulerFactor_three (p : ℕ) [Fact p.Prime] :
    kloostermanOddEulerFactor 3 p = (1 - C ((legendreSym 3 p : ℂ) * p ^ 2) * X)⁻¹ := by
  rw [kloostermanOddEulerFactor_of_prime, kloostermanOddEulerFactorInv_three]

/-! ### The even moment motives -/

/-- The inverse Euler factor `L_k(p; T)⁻¹ = Z_k(p; T) (1 - T)⁻¹ (1 - p^{k/2} T)^{-δ_{4 ∣ k}}` of
the `k`-th even moment motive at an odd prime `p` [FSY, (5.22)]. At `p = 2` the formula is not
the inverse Euler factor and is not used by `kloostermanEvenEulerFactor`. It unfolds by
`kloostermanEvenEulerFactorInv_def`. -/
def kloostermanEvenEulerFactorInv (k p : ℕ) [Fact p.Prime] : ℂ⟦X⟧ :=
  symPowerKloostermanMomentSeries p k * (1 - X)⁻¹ *
    if 4 ∣ k then (1 - C ((p : ℂ) ^ (k / 2)) * X)⁻¹ else 1

theorem kloostermanEvenEulerFactorInv_def (k p : ℕ) [Fact p.Prime] :
    kloostermanEvenEulerFactorInv k p =
      symPowerKloostermanMomentSeries p k * (1 - X)⁻¹ *
        if 4 ∣ k then (1 - C ((p : ℂ) ^ (k / 2)) * X)⁻¹ else 1 :=
  (rfl)

/-- The Euler factor `L_k(p; T)` of the `k`-th even moment motive at an odd prime `p`, the inverse
of `kloostermanEvenEulerFactorInv k p`; it is `1` at `p = 2` and at non-primes, so that the attached
Dirichlet series is the Euler product over the odd primes. -/
def kloostermanEvenEulerFactor (k p : ℕ) : ℂ⟦X⟧ :=
  if hp : p.Prime ∧ p ≠ 2 then
    haveI := Fact.mk hp.1
    (kloostermanEvenEulerFactorInv k p)⁻¹
  else 1

theorem kloostermanEvenEulerFactor_of_prime (k p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    kloostermanEvenEulerFactor k p = (kloostermanEvenEulerFactorInv k p)⁻¹ := by
  rw [kloostermanEvenEulerFactor, dite_eq_left ⟨Fact.out, hp⟩]

theorem kloostermanEvenEulerFactor_of_not_prime (k : ℕ) (hp : ¬p.Prime) :
    kloostermanEvenEulerFactor k p = 1 := by
  rw [kloostermanEvenEulerFactor, dite_eq_right (hp ·.1)]

/-- The even Euler factor at `p = 2` is set to `1`. -/
@[simp]
theorem kloostermanEvenEulerFactor_two_right (k : ℕ) : kloostermanEvenEulerFactor k 2 = 1 := by
  rw [kloostermanEvenEulerFactor, dite_eq_right (·.2 rfl)]

@[simp]
theorem constantCoeff_kloostermanEvenEulerFactorInv (k p : ℕ) [Fact p.Prime] :
    constantCoeff (kloostermanEvenEulerFactorInv k p) = 1 := by
  rw [kloostermanEvenEulerFactorInv_def]
  split_ifs <;> simp

/-- Every even Euler factor has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_kloostermanEvenEulerFactor (k p : ℕ) :
    constantCoeff (kloostermanEvenEulerFactor k p) = 1 := by
  rw [kloostermanEvenEulerFactor]
  split_ifs with hp
  · rw [constantCoeff_inv, constantCoeff_kloostermanEvenEulerFactorInv, inv_one]
  · exact map_one _

/-- For `k = 2` every inverse Euler factor is `1`. -/
theorem kloostermanEvenEulerFactorInv_two (p : ℕ) [Fact p.Prime] :
    kloostermanEvenEulerFactorInv 2 p = 1 := by
  rw [kloostermanEvenEulerFactorInv_def, ite_eq_right (by decide),
    symPowerKloostermanMomentSeries_two,
    one_sub_X_mul_inv, mul_one]

/-- For `k = 2` every Euler factor is `1`. -/
@[simp]
theorem kloostermanEvenEulerFactor_two : kloostermanEvenEulerFactor 2 = 1 := by
  funext p
  rw [kloostermanEvenEulerFactor, Pi.one_apply]
  split_ifs with hp
  · rw [kloostermanEvenEulerFactorInv_two, inv_one]
  · rfl

/-- For `k = 4` the inverse Euler factor at every odd prime is `1`: the factor `1 - p² T` of
`Z_4(p; T)` is the weight-`4` boundary factor. -/
theorem kloostermanEvenEulerFactorInv_four (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    kloostermanEvenEulerFactorInv 4 p = 1 := by
  rw [kloostermanEvenEulerFactorInv_def, ite_eq_left dvd_rfl, symPowerKloostermanMomentSeries_four,
    ite_eq_right hp, mul_right_comm (1 - X), one_sub_X_mul_inv, one_mul]
  exact PowerSeries.mul_inv_cancel _ (by simp)

/-- For `k = 4` every Euler factor is `1`. -/
@[simp]
theorem kloostermanEvenEulerFactor_four : kloostermanEvenEulerFactor 4 = 1 := by
  funext p
  rw [kloostermanEvenEulerFactor, Pi.one_apply]
  split_ifs with hp
  · have := Fact.mk hp.1
    rw [kloostermanEvenEulerFactorInv_four p hp.2, inv_one]
  · rfl

end TauCeti
