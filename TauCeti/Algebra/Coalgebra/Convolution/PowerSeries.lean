/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Coalgebra.Convolution.Ideal

/-!
# Convolution series with coefficients in a power series ring

Let `C` be a coalgebra over `k` and `R` a commutative `k`-algebra. A linear map `γ : C → R⟦t⟧`
with values in `(t ^ a)` has `n`-th convolution power with values in `(t ^ (a n))`
(`TauCeti.X_pow_dvd_convPow_apply`). So if `γ` has values in `(t)`, its reduction modulo `t ^ M`
is nilpotent for convolution (`TauCeti.isNilpotent_convPostcomp_mkₐ`).

For such `γ` and rational coefficients `cₙ`, when `R` is a `ℚ`-algebra, the series `∑ cₙ γⁿ`
converges `t`-adically: the `m`-th coefficient of the partial sum `∑_{n < M} cₙ γⁿ` no longer
changes once `M > m` (`TauCeti.coeff_sum_range_smul_pow_apply_of_lt`). The limit is
`TauCeti.convSeries`, and modulo `t ^ M` it is the finite partial sum
(`TauCeti.convPostcomp_mkₐ_convSeries`). For the exponential and logarithm coefficients these
reductions are the finite exponential `IsNilpotent.exp` and logarithm `IsNilpotent.log`.

## Main declarations

* `TauCeti.convSeries`: the `t`-adic sum `∑ cₙ γⁿ` in the convolution algebra.
* `TauCeti.coeff_convSeries_apply`: its `m`-th coefficient is that of `∑_{n ≤ m} cₙ γⁿ`.
* `TauCeti.convPostcomp_mkₐ_convSeries`: its reduction modulo `t ^ M` is `∑_{n < M} cₙ γⁿ`.
-/

public section

open WithConv PowerSeries Finset
open scoped PowerSeries

namespace TauCeti

variable {k C R : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [CommRing R] [Algebra k R]

section Levels

/-- The `n`-th convolution power of a linear map with values in `(t ^ a)` has values in
`(t ^ (a * n))`. -/
theorem X_pow_dvd_convPow_apply {γ : WithConv (C →ₗ[k] R⟦X⟧)} {a : ℕ}
    (hγ : ∀ c, X ^ a ∣ γ.ofConv c) (n : ℕ) (c : C) : X ^ (a * n) ∣ (γ ^ n).ofConv c := by
  have hmem := LinearMap.convPow_apply_mem_ideal_pow
    (fun c => Ideal.mem_span_singleton.2 (hγ c)) n c
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at hmem

/-- The `n`-th convolution power of a linear map with values in `(t)` has values in `(t ^ n)`. -/
theorem X_pow_dvd_convPow_apply_of_X_dvd {γ : WithConv (C →ₗ[k] R⟦X⟧)}
    (hγ : ∀ c, X ∣ γ.ofConv c) (n : ℕ) (c : C) : X ^ n ∣ (γ ^ n).ofConv c := by
  simpa using X_pow_dvd_convPow_apply (a := 1) (by simpa using hγ) n c

/-- Modulo `t ^ M`, a linear map with values in `(t)` has vanishing `M`-th convolution power. -/
theorem convPostcomp_mkₐ_pow_eq_zero {γ : WithConv (C →ₗ[k] R⟦X⟧)}
    (hγ : ∀ c, X ∣ γ.ofConv c) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ M = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 fun c =>
    Ideal.mem_span_singleton.2 (X_pow_dvd_convPow_apply_of_X_dvd hγ M c)

/-- Modulo `t ^ M`, a linear map with values in `(t)` is nilpotent. -/
theorem isNilpotent_convPostcomp_mkₐ {γ : WithConv (C →ₗ[k] R⟦X⟧)}
    (hγ : ∀ c, X ∣ γ.ofConv c) (M : ℕ) :
    IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ) :=
  ⟨M, convPostcomp_mkₐ_pow_eq_zero hγ M⟩

/-- Modulo `t ^ M`, a linear map `g` with `g - 1` valued in `(t)` is unipotent. -/
theorem isNilpotent_convPostcomp_mkₐ_sub_one {g : WithConv (C →ₗ[k] R⟦X⟧)}
    (hg : ∀ c, X ∣ (g - 1).ofConv c) (M : ℕ) :
    IsNilpotent ((Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp g - 1) := by
  simpa only [map_sub, map_one] using isNilpotent_convPostcomp_mkₐ hg M

end Levels

section Series

variable [Algebra ℚ R]

/-- The series `∑ cₙ γⁿ`, taking its `m`-th coefficient from the partial sum up to `n = m`. For
`γ` with values in `(t)` this is the `t`-adic limit of the partial sums. -/
noncomputable def convSeries (c : ℕ → ℚ) (γ : WithConv (C →ₗ[k] R⟦X⟧)) :
    WithConv (C →ₗ[k] R⟦X⟧) :=
  toConv
    { toFun x := PowerSeries.mk fun m => coeff m ((∑ n ∈ range (m + 1), c n • γ ^ n).ofConv x)
      map_add' a b := by ext m; simp [sum_add_distrib]
      map_smul' r a := by ext m; simp }

/-- The `m`-th coefficient of the series `∑ cₙ γⁿ` is that of the partial sum `∑_{n ≤ m} cₙ γⁿ`.
-/
theorem coeff_convSeries_apply (c : ℕ → ℚ) (γ : WithConv (C →ₗ[k] R⟦X⟧)) (m : ℕ) (x : C) :
    coeff m ((convSeries c γ).ofConv x) =
      coeff m ((∑ n ∈ range (m + 1), c n • γ ^ n).ofConv x) := by
  simp [convSeries]

/-- For `γ` with values in `(t)`, the `m`-th coefficient of the partial sum `∑_{n < M} cₙ γⁿ`
stabilizes once the sum contains the term `n = m`. -/
theorem coeff_sum_range_smul_pow_apply_of_lt (c : ℕ → ℚ) {γ : WithConv (C →ₗ[k] R⟦X⟧)}
    (hγ : ∀ x, X ∣ γ.ofConv x) {m M : ℕ} (hmM : m < M) (x : C) :
    coeff m ((∑ n ∈ range M, c n • γ ^ n).ofConv x) =
      coeff m ((∑ n ∈ range (m + 1), c n • γ ^ n).ofConv x) := by
  induction M, Nat.succ_le_of_lt hmM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have hcoeff : coeff m ((γ ^ M).ofConv x) = 0 :=
      (X_pow_dvd_iff.1 (X_pow_dvd_convPow_apply_of_X_dvd hγ M x)) m (by omega)
    rw [← ih (by omega)]
    simp [sum_range_succ, hcoeff]

/-- **Truncation of the series.** Modulo `t ^ M`, the series `∑ cₙ γⁿ` of a linear map with
values in `(t)` is its partial sum `∑_{n < M} cₙ γⁿ`. -/
theorem convPostcomp_mkₐ_convSeries (c : ℕ → ℚ) {γ : WithConv (C →ₗ[k] R⟦X⟧)}
    (hγ : ∀ x, X ∣ γ.ofConv x) (M : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp (convSeries c γ) =
      ∑ n ∈ range M,
        c n • (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ n := by
  have hsum : ∑ n ∈ range M,
      c n • (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp γ ^ n =
        (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
          (∑ n ∈ range M, c n • γ ^ n) := by
    simp [map_sum, map_rat_smul]
  rw [hsum, ← sub_eq_zero, ← map_sub]
  refine Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.2 fun x =>
    Ideal.mem_span_singleton.2 (X_pow_dvd_iff.2 fun m hm => ?_)
  rw [ofConv_sub, LinearMap.sub_apply, map_sub, coeff_convSeries_apply,
    coeff_sum_range_smul_pow_apply_of_lt c hγ hm, sub_self]

end Series

end TauCeti
