/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.Basic
public import TauCeti.Algebra.Polynomial.Chern
import TauCeti.Algebra.Polynomial.Reverse

/-!
# The last coefficient of a projective-bundle presentation is a Segre coefficient

Let `K` be a complex vector bundle of rank `k` with Chern classes `c₁, …, c_k` over a base `T`, let
`π : P(K) → T` be its bundle of lines and `ζ = c₁(O(1))`. The cohomology of `P(K)` is presented
by the projective bundle formula as `R[ζ] / (ζ^k + c₁ ζ^(k-1) + ⋯ + c_k)` over the cohomology `R`
of `T`, and the Gysin map `π_!` is the coefficient of `ζ^(k-1)` in the basis `1, ζ, …, ζ^(k-1)`.
In Tau Ceti this presentation is `AdjoinRoot g` for the reflection
`g = reflect k (TauCeti.chernPolynomial c)` of the total Chern polynomial
`c(t) = 1 + c₁ t + ⋯ + c_k t^k`, and the coefficient is `AdjoinRoot.lastCoeff`. The coefficient ring
`R` is an arbitrary commutative ring, for instance the even-degree cohomology of `T`, which
contains the Chern classes.

This file computes these pushforwards algebraically, in terms of the Segre series
`s(t) = c(t)⁻¹ = PowerSeries.invOfUnit (chernPolynomial c) 1`:

* `π_!(ζ^n) = s_(n+1-k)`, and `0` when `n + 1 < k`
  (`TauCeti.lastCoeff_root_pow_reflect_chernPolynomial`); in generating-series form, the series
  `∑ π_!(ζ^n) tⁿ` is `t^(k-1) s(t)` (`TauCeti.mk_lastCoeff_root_pow_reflect_chernPolynomial`).
  For `n ≤ k - 1` this is `AdjoinRoot.lastCoeff_root_pow`: the fibre degree is one at `n = k - 1`;
* for a second bundle `W` of rank `w` with Chern classes `d`, the top Chern class
  `c_top(W ⊗ O(1)) = ∑ⱼ dⱼ ζ^(w-j)` is the reflection of `chernPolynomial d` evaluated at `ζ`, and
  `π_!(c_top(W ⊗ O(1)) ζ^m)` is the coefficient of index `m - (k - w) + 1` of
  `c(W)(t) / c(K)(t) = TauCeti.chernQuotientSeries c d`, the Segre series of the virtual bundle
  `K - W`, and `0` when that index is negative
  (`TauCeti.lastCoeff_aeval_reflect_chernPolynomial_mul_root_pow`).

Since the answer depends on `K` and `W` only through `c(W)/c(K)`, it is unchanged when both are
stabilized by a common bundle (`TauCeti.chernQuotientSeries_eq_of_mul_of_mul`). The rank `k` may be
zero; the presentation is then the zero ring and every pushforward vanishes. A negative virtual
rank `k - w` needs no projective space of negative rank: the formula holds for all `k` and `w`.

The general step is `Polynomial.linearMap_aeval_reflect` applied to `AdjoinRoot.lastCoeff`: pairing
the reversed coefficients of a polynomial `p` of degree at most `N` with the last coefficients of
the powers of the root gives the coefficient of `t^N` in `p(t) ∑ lastCoeff(xⁿ) tⁿ`.

## Main results

* `TauCeti.mk_lastCoeff_root_pow_reflect_chernPolynomial`: `∑ π_!(ζ^n) tⁿ = t^(k-1) c(t)⁻¹`.
* `TauCeti.lastCoeff_root_pow_reflect_chernPolynomial`: `π_!(ζ^n) = s_(n+1-k)`.
* `TauCeti.lastCoeff_aeval_reflect_chernPolynomial_mul_root_pow`:
  `π_!(c_top(W ⊗ O(1)) ζ^m) = s_(m-k+w+1)(K - W)`.

## References

* W. Fulton, *Intersection Theory*, Second edition, Springer, 1998, §3.1 (Segre classes as
  pushforwards of powers of `c₁(O(1))` from the bundle of lines) and Remark 3.2.4 (the relation
  `ζ^k + c₁ ζ^(k-1) + ⋯ + c_k = 0`).
* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832, Proposition 15.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The generating series of the pushforwards `π_!(ζⁿ)` satisfies the recurrence of the Segre
classes: its product with the total Chern polynomial `c(t)` is `t^(k-1)`. -/
private theorem mk_lastCoeff_root_pow_mul_chernPolynomial (c : Fin k → R) (hk : 0 < k) :
    PowerSeries.mk (fun n ↦ AdjoinRoot.lastCoeff (monic_reflect_chernPolynomial c)
        (AdjoinRoot.root (reflect k (chernPolynomial c)) ^ n)) *
        (chernPolynomial c : PowerSeries R) = PowerSeries.X ^ (k - 1) := by
  nontriviality R
  have hg := monic_reflect_chernPolynomial c
  have hdeg := natDegree_reflect_chernPolynomial c
  ext N
  rw [mul_comm, PowerSeries.coeff_X_pow]
  rcases lt_or_ge N k with hN | hN
  · -- Below degree `k`, only `x^(k-1)` has a nonzero last coefficient, paired with `c₀ = 1`.
    have hterm : ∀ p ∈ Finset.antidiagonal N,
        PowerSeries.coeff p.1 (chernPolynomial c : PowerSeries R) *
          PowerSeries.coeff p.2 (PowerSeries.mk fun n ↦ AdjoinRoot.lastCoeff hg
            (AdjoinRoot.root (reflect k (chernPolynomial c)) ^ n)) =
          if p = (0, k - 1) then 1 else 0 := by
      intro p hp
      have hp : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
      rw [PowerSeries.coeff_mk, AdjoinRoot.lastCoeff_root_pow hg (by omega), hdeg]
      rcases p with ⟨_ | i, j⟩
      · simp only [Polynomial.coeff_coe, chernPolynomial_coeff_zero, one_mul, Prod.mk.injEq,
          true_and]
        exact if_congr (by omega) rfl rfl
      · simp [show j + 1 ≠ k by omega]
    rw [PowerSeries.coeff_mul, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    exact if_congr (by rw [Finset.mem_antidiagonal]; omega) rfl rfl
  · -- From degree `k` on, the coefficient is the last coefficient of `x^(N-k) g(x) = 0`.
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hc := natDegree_chernPolynomial_le c
    rw [← linearMap_aeval_reflect (AdjoinRoot.lastCoeff hg)
        (AdjoinRoot.root (reflect k (chernPolynomial c))) (hc.trans hN),
      reflect_add_eq_mul_X_pow hc, map_mul, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, zero_mul, map_zero]
    simp [show k + m ≠ k - 1 by omega]

/-- The generating series of the Gysin pushforwards `π_!(ζⁿ)` from the bundle of lines of a rank
`k > 0` bundle with Chern classes `c` is `t^(k-1) s(t)`, where `s(t) = c(t)⁻¹` is the Segre
series. -/
theorem mk_lastCoeff_root_pow_reflect_chernPolynomial (c : Fin k → R) (hk : 0 < k) :
    PowerSeries.mk (fun n ↦ AdjoinRoot.lastCoeff (monic_reflect_chernPolynomial c)
        (AdjoinRoot.root (reflect k (chernPolynomial c)) ^ n)) =
      PowerSeries.X ^ (k - 1) * PowerSeries.invOfUnit (chernPolynomial c) 1 := by
  rw [← mk_lastCoeff_root_pow_mul_chernPolynomial c hk, mul_assoc,
    PowerSeries.mul_invOfUnit _ _ (by simp), mul_one]

/-- In the presentation of the cohomology of a bundle of lines `P(K)` with `K` of rank `k`, every
element vanishes when `k = 0`. -/
private theorem eq_zero_of_fin_zero (c : Fin 0 → R)
    (a : AdjoinRoot (reflect 0 (chernPolynomial c))) : a = 0 := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    exact AdjoinRoot.mk_eq_zero.mpr (by simp [chernPolynomial_fin_zero, reflect_one])

/-- **Pushforward of `c_top(W ⊗ O(1)) ζ^m` from a projective bundle.** Let `K` and `W` be bundles of
ranks `k` and `w` with Chern classes `c` and `d`. In the presentation of the cohomology of the
bundle of lines `P(K)`, the top Chern class `∑ⱼ dⱼ ζ^(w-j)` of `W ⊗ O(1)` times `ζ^m` pushes
forward to the coefficient of index `m - (k - w) + 1` of the Segre series `c(W)(t) / c(K)(t)` of
the virtual bundle `K - W`, and to `0` when that index is negative. -/
theorem lastCoeff_aeval_reflect_chernPolynomial_mul_root_pow {w : ℕ} (c : Fin k → R)
    (d : Fin w → R) (m : ℕ) :
    AdjoinRoot.lastCoeff (monic_reflect_chernPolynomial c)
        (aeval (AdjoinRoot.root (reflect k (chernPolynomial c))) (reflect w (chernPolynomial d)) *
          AdjoinRoot.root (reflect k (chernPolynomial c)) ^ m) =
      if k ≤ w + m + 1 then PowerSeries.coeff (w + m + 1 - k) (chernQuotientSeries c d) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [eq_zero_of_fin_zero c (_ * _), map_zero,
      chernQuotientSeries_eq_of_mul c d d (by rw [chernPolynomial_fin_zero, one_mul]),
      Polynomial.coeff_coe, Nat.sub_zero, chernPolynomial_coeff_eq_zero d (by omega)]
    simp
  · have hd := natDegree_chernPolynomial_le d
    -- The generating series of the pushforwards turns `c(W)(t)` into `t^(k-1) c(W)(t) / c(K)(t)`.
    have hgen : (chernPolynomial d : PowerSeries R) * PowerSeries.mk (fun n ↦
        AdjoinRoot.lastCoeff (monic_reflect_chernPolynomial c)
          (AdjoinRoot.root (reflect k (chernPolynomial c)) ^ n)) =
        PowerSeries.X ^ (k - 1) * chernQuotientSeries c d := by
      rw [mk_lastCoeff_root_pow_reflect_chernPolynomial c hk, ← chernQuotientSeries_mul c d,
        mul_mul_mul_comm, PowerSeries.mul_invOfUnit _ _ (by simp), mul_one, mul_comm]
    rw [← aeval_X_pow (R := R) (x := AdjoinRoot.root (reflect k (chernPolynomial c))), ← map_mul,
      ← reflect_add_eq_mul_X_pow hd, linearMap_aeval_reflect _ _ (hd.trans le_self_add), hgen,
      PowerSeries.coeff_X_pow_mul']
    exact if_congr (by omega) (by rw [show w + m - (k - 1) = w + m + 1 - k by omega]) rfl

/-- **Pushforward of powers of `c₁(O(1))` from a projective bundle.** In the presentation of the
cohomology of the bundle of lines of a rank `k` bundle with Chern classes `c`, the Gysin
pushforward of `ζⁿ` is the Segre class `s_(n+1-k)`, the coefficient of the inverse
`c(t)⁻¹` of the total Chern polynomial, and `0` when `n + 1 < k`. -/
theorem lastCoeff_root_pow_reflect_chernPolynomial (c : Fin k → R) (n : ℕ) :
    AdjoinRoot.lastCoeff (monic_reflect_chernPolynomial c)
        (AdjoinRoot.root (reflect k (chernPolynomial c)) ^ n) =
      if k ≤ n + 1 then
        PowerSeries.coeff (n + 1 - k) (PowerSeries.invOfUnit (chernPolynomial c) 1)
      else 0 := by
  have h := lastCoeff_aeval_reflect_chernPolynomial_mul_root_pow c (Fin.elim0 : Fin 0 → R) n
  rwa [chernPolynomial_fin_zero, reflect_one, pow_zero, map_one, one_mul, zero_add,
    chernQuotientSeries_fin_zero] at h

end TauCeti
