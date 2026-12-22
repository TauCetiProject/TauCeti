/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.NumberTheory.ArithmeticFunction.Defs
import TauCeti.NumberTheory.ArithmeticFunction.OfPowerSeries
import TauCeti.NumberTheory.ArithmeticFunction.SmoothCoprime
import TauCeti.NumberTheory.LSeries.Polynomial.Eval
import TauCeti.NumberTheory.LSeries.Single
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers

/-!
# Finite products of Euler factors as Dirichlet series

Fix `Q : ℕ`, and call `n` `Q`-smooth when `n ∈ Nat.factoredNumbers Q.primeFactors`, that is, when
`n ≠ 0` and every prime factor of `n` is a prime factor of `Q`. A function `A : ℂ → ℂ` is a smooth
factor (`TauCeti.LSeries.IsSmoothFactor Q A`) if `A(s) = D^s ∑ α(n) n^(-s)` for a `Q`-smooth `D`
and a nonzero arithmetic function `α` supported on the `Q`-smooth numbers, whose Dirichlet series
converges absolutely everywhere. Nonzero constants, powers `n^(j s + w)` of `Q`-smooth `n` with
`j` natural, and nonzero polynomials in `q^(-s)` times a natural power `(q^s)^j`, for `Q`-smooth
`q > 1`, are smooth factors, and so are finite products of smooth factors. In particular, finite
products of Euler factors such as `1 - a p^(-s) + c p^(-2s)` at the prime factors `p` of `Q` are
smooth factors.

Smooth factors arise when an identity `A_f(s) B_f(s) = A_g(s) B_g(s)` between products of
L-functions collects the factors at the prime factors of `Q` into `A_f` and `A_g`, while the
coefficients `b_f`, `b_g` of the Dirichlet series `B_f` and `B_g` are supported on the integers
coprime to `Q`, with `b_f(1) = b_g(1) = 1`, and `B_f`, `B_g` converge absolutely on the right
half-plane where the identity holds. Clearing the powers `D^s`, both sides become absolutely
convergent Dirichlet series, which have the same coefficients. These coefficients separate into
their `Q`-smooth and coprime parts
(`ArithmeticFunction.mul_eq_mul_iff_of_smooth_support_of_coprime_support`), so `b_f = b_g`
(`TauCeti.LSeries.IsSmoothFactor.eq_of_mul_eq_mul`).

## Main definitions

* `TauCeti.LSeries.IsSmoothFactor Q A`: `A(s) = D^s ∑ α(n) n^(-s)` as above.

## Main results

All in the namespace `TauCeti.LSeries`:

* `isSmoothFactor_iff`: the witnesses `D` and `α` of a smooth factor.
* `IsSmoothFactor.mul`, `IsSmoothFactor.prod`: products of smooth factors.
* `isSmoothFactor_const`, `isSmoothFactor_cpow`, `isSmoothFactor_eval`: nonzero constants, powers
  `n^(j s + w)` of `Q`-smooth `n` for natural `j`, and nonzero polynomials in `q^(-s)` times a
  natural power `(q^s)^j`, for `Q`-smooth `q > 1`.
* `isSmoothFactor_eulerFactor`, `isSmoothFactor_eulerFactor_sub`, `isSmoothFactor_one_sub_cpow`,
  `isSmoothFactor_one_sub_cpow_sub`: the Euler factors `1 - a q^(-s) + c q^(-2s)`,
  `1 - a q^(s-w) + c q^(2(s-w))`, `1 - c q^(j s + w)` and `1 - c q^(w - j s)`, for `Q`-smooth
  `q > 1` and, in the last two, a nonzero natural `j`.
* `IsSmoothFactor.eq_of_mul_eq_mul`: smooth factors cancel from an identity
  `A₁(s) L(b₁, s) = A₂(s) L(b₂, s)` on a right half-plane on which the L-series of `b₁` and `b₂`
  converge absolutely, for `b₁`, `b₂` supported on the integers coprime to `Q` with
  `b₁(1) = b₂(1) = 1`.

## References

* T. M. Apostol, *Introduction to analytic number theory*, Chapter 11, for Dirichlet series and
  Euler products.
-/

public section

open ArithmeticFunction Polynomial
open scoped LSeries.notation

namespace TauCeti.LSeries

/-- A function `A` of the shape `D ^ s ∑ α(n) n^(-s)`, where
`D ∈ Nat.factoredNumbers Q.primeFactors` and `α ≠ 0` is supported on
`Nat.factoredNumbers Q.primeFactors`, with a Dirichlet series converging absolutely everywhere.
Here `n ∈ Nat.factoredNumbers Q.primeFactors` means that `n ≠ 0` and every prime factor of `n` is a
prime factor of `Q`; at `Q = 0` this allows only `n = 1`. -/
def IsSmoothFactor (Q : ℕ) (A : ℂ → ℂ) : Prop :=
  ∃ D ∈ Nat.factoredNumbers Q.primeFactors, ∃ α : ArithmeticFunction ℂ, α ≠ 0 ∧
    Function.support α ⊆ Nat.factoredNumbers Q.primeFactors ∧ (∀ s, LSeriesSummable ↗α s) ∧
    ∀ s, A s = (D : ℂ) ^ s * LSeries ↗α s

variable {Q : ℕ}

/-- `A` is a smooth factor for `Q` exactly when `A(s) = D^s ∑ α(n) n^(-s)` for a `Q`-smooth `D`
and a nonzero `α` supported on the `Q`-smooth numbers, whose Dirichlet series converges absolutely
everywhere. -/
theorem isSmoothFactor_iff {A : ℂ → ℂ} :
    IsSmoothFactor Q A ↔ ∃ D ∈ Nat.factoredNumbers Q.primeFactors, ∃ α : ArithmeticFunction ℂ,
      α ≠ 0 ∧ Function.support α ⊆ Nat.factoredNumbers Q.primeFactors ∧
        (∀ s, LSeriesSummable ↗α s) ∧ ∀ s, A s = (D : ℂ) ^ s * LSeries ↗α s :=
  Iff.rfl

/-- A function equal at every point to a smooth factor is a smooth factor. -/
theorem IsSmoothFactor.congr {A B : ℂ → ℂ} (hA : IsSmoothFactor Q A) (h : ∀ s, A s = B s) :
    IsSmoothFactor Q B :=
  funext h ▸ hA

/-- A product of smooth factors is a smooth factor. -/
theorem IsSmoothFactor.mul {A B : ℂ → ℂ} (hA : IsSmoothFactor Q A) (hB : IsSmoothFactor Q B) :
    IsSmoothFactor Q fun s ↦ A s * B s := by
  obtain ⟨D, hD, α, hα, hαQ, hαs, hA⟩ := hA
  obtain ⟨E, hE, β, hβ, hβQ, hβs, hB⟩ := hB
  refine ⟨D * E, Nat.mul_mem_factoredNumbers hD hE, α * β, mul_ne_zero hα hβ,
    support_mul_subset (fun _ ha _ hb ↦ Nat.mul_mem_factoredNumbers ha hb) hαQ hβQ,
    fun s ↦ LSeriesSummable_mul (hαs s) (hβs s), fun s ↦ ?_⟩
  dsimp only
  rw [hA, hB, LSeries_mul' (hαs s) (hβs s), Nat.cast_mul, Complex.natCast_mul_cpow]
  ring

/-- A nonzero constant is a smooth factor. -/
theorem isSmoothFactor_const {c : ℂ} (hc : c ≠ 0) : IsSmoothFactor Q fun _ ↦ c := by
  refine ⟨1, by simp [Nat.mem_factoredNumbers], single 1 c, single_ne_zero one_ne_zero hc,
    (support_single_subset 1 c).trans (by simp [Nat.mem_factoredNumbers]),
    LSeriesSummable_single 1 c, fun s ↦ ?_⟩
  rw [LSeries_single one_ne_zero, Nat.cast_one, Complex.one_cpow, Complex.one_cpow, one_mul,
    mul_one]

/-- A finite product of smooth factors is a smooth factor. -/
theorem IsSmoothFactor.prod {ι : Type*} {T : Finset ι} {A : ι → ℂ → ℂ}
    (h : ∀ i ∈ T, IsSmoothFactor Q (A i)) : IsSmoothFactor Q fun s ↦ ∏ i ∈ T, A i s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (isSmoothFactor_const one_ne_zero).congr fun _ ↦ by simp
  | insert i T hiT ih =>
    exact ((h i (Finset.mem_insert_self i T)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).congr fun s ↦
      (Finset.prod_insert (f := fun j ↦ A j s) hiT).symm

/-- A power `n ^ (j s + w)` of a `Q`-smooth `n`, for `j : ℕ`, is a smooth factor. -/
theorem isSmoothFactor_cpow {n : ℕ} (hn : n ∈ Nat.factoredNumbers Q.primeFactors) (j : ℕ)
    (w : ℂ) {e : ℂ → ℂ} (he : ∀ s, e s = j * s + w) :
    IsSmoothFactor Q fun s ↦ (n : ℂ) ^ e s := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers hn)
  refine ⟨n ^ j, Nat.pow_mem_factoredNumbers hn j, single 1 ((n : ℂ) ^ w),
    single_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hn0)),
    (support_single_subset 1 _).trans (by simp [Nat.mem_factoredNumbers]),
    LSeriesSummable_single 1 _, fun s ↦ ?_⟩
  dsimp only
  rw [he, LSeries_single one_ne_zero, Nat.cast_one, Complex.one_cpow, mul_one,
    Complex.cpow_add _ _ hn0, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]

/-- The value at `X = q^(-s)` of a nonzero polynomial, times a natural power `(q^s)^j`, for a
`Q`-smooth `q > 1`, is a smooth factor. -/
theorem isSmoothFactor_eval {q : ℕ} (hq : q ∈ Nat.factoredNumbers Q.primeFactors) (hq1 : 1 < q)
    (j : ℕ) {P : ℂ[X]} (hP : P ≠ 0) {A : ℂ → ℂ}
    (hA : ∀ s, A s = ((q : ℂ) ^ s) ^ j * P.eval ((q : ℂ) ^ (-s))) :
    IsSmoothFactor Q A := by
  refine ⟨q ^ j, Nat.pow_mem_factoredNumbers hq j, ofPowerSeries q (P : PowerSeries ℂ),
    (map_ne_zero_iff _ (ofPowerSeries_injective hq1)).mpr (mt Polynomial.coe_eq_zero_iff.mp hP),
    (support_ofPowerSeries_subset q _).trans ?_, LSeriesSummable_ofPowerSeries_coe q P,
    fun s ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Nat.pow_mem_factoredNumbers hq i
  rw [hA, LSeries_ofPowerSeries_coe hq1, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

/-- The Euler factor `1 - a X + c X²` at `X = q^(-s)`, for a `Q`-smooth `q > 1`. -/
theorem isSmoothFactor_eulerFactor {q : ℕ} (hq : q ∈ Nat.factoredNumbers Q.primeFactors)
    (hq1 : 1 < q) (a c : ℂ) :
    IsSmoothFactor Q fun s ↦ 1 - a * (q : ℂ) ^ (-s) + c * (q : ℂ) ^ (-2 * s) := by
  refine isSmoothFactor_eval hq hq1 0 (P := 1 - C a * X + C c * X ^ 2) (fun h ↦ ?_) fun s ↦ ?_
  · simpa using congr(($h).coeff 0)
  · -- `q^(-2s) = (q^(-s))²`
    have h2s : -2 * s = 2 * -s := by ring
    rw [h2s, Complex.cpow_ofNat_mul]
    simp

/-- The Euler factor `1 - a X + c X²` at `X = q^(s - w)`, for a `Q`-smooth `q > 1`. -/
theorem isSmoothFactor_eulerFactor_sub {q : ℕ} (hq : q ∈ Nat.factoredNumbers Q.primeFactors)
    (hq1 : 1 < q) (a c w : ℂ) :
    IsSmoothFactor Q fun s ↦ 1 - a * (q : ℂ) ^ (s - w) + c * (q : ℂ) ^ (2 * (s - w)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine isSmoothFactor_eval hq hq1 2
    (P := X ^ 2 - C (a * (q : ℂ) ^ (-w)) * X + C (c * ((q : ℂ) ^ (-w)) ^ 2)) (fun h ↦ ?_)
    fun s ↦ ?_
  · have := congr(($h).coeff 2)
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at this
    norm_num at this
  · have hs : (q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    have hw : (q : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    rw [Complex.cpow_ofNat_mul, Complex.cpow_sub _ _ hq0, Complex.cpow_neg, Complex.cpow_neg]
    field_simp

/-- `1 - c q^(j s + w)` for a `Q`-smooth `q > 1` and a nonzero natural `j`. -/
theorem isSmoothFactor_one_sub_cpow {q : ℕ} (hq : q ∈ Nat.factoredNumbers Q.primeFactors)
    (hq1 : 1 < q) (c w : ℂ) {j : ℕ} (hj : j ≠ 0) {e : ℂ → ℂ} (he : ∀ s, e s = j * s + w) :
    IsSmoothFactor Q fun s ↦ 1 - c * (q : ℂ) ^ e s := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine isSmoothFactor_eval hq hq1 j (P := X ^ j - C (c * (q : ℂ) ^ w)) (fun h ↦ ?_) fun s ↦ ?_
  · have := congr(($h).coeff j)
    simp only [coeff_sub, coeff_X_pow, coeff_C, hj, ↓reduceIte, coeff_zero] at this
    norm_num at this
  · have hs : (q : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    rw [he, Complex.cpow_add _ _ hq0, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow, mul_sub,
      mul_inv_cancel₀ (pow_ne_zero _ hs)]
    ring

/-- `1 - c q^(w - j s)` for a `Q`-smooth `q > 1` and a nonzero natural `j`. -/
theorem isSmoothFactor_one_sub_cpow_sub {q : ℕ} (hq : q ∈ Nat.factoredNumbers Q.primeFactors)
    (hq1 : 1 < q) (c w : ℂ) {j : ℕ} (hj : j ≠ 0) {e : ℂ → ℂ} (he : ∀ s, e s = w - j * s) :
    IsSmoothFactor Q fun s ↦ 1 - c * (q : ℂ) ^ e s := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine isSmoothFactor_eval hq hq1 0 (P := 1 - C (c * (q : ℂ) ^ w) * X ^ j) (fun h ↦ ?_)
    fun s ↦ ?_
  · have := congr(($h).coeff 0)
    simp only [coeff_sub, coeff_one, coeff_C_mul_X_pow, Ne.symm hj, ↓reduceIte, coeff_zero] at this
    norm_num at this
  · -- `q^(w - j s) = q^w (q^(-s))^j`
    have hjs : w - j * s = w + j * -s := by ring
    simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X, eval_C, pow_zero, one_mul]
    rw [he, hjs, Complex.cpow_add _ _ hq0, Complex.cpow_nat_mul]
    ring

/-- **Smooth factors cancel from an identity of Dirichlet series.** Let `A₁`, `A₂` be smooth factors
for `Q`, and let `b₁`, `b₂` be supported on the integers coprime to `Q`, with `b₁ 1 = b₂ 1 = 1` and
with L-series converging absolutely to `B₁(s)` and `B₂(s)` on the half-plane `Re s > x`. If
`A₁(s) B₁(s) = A₂(s) B₂(s)` there, then `b₁ = b₂`. Writing `A₁(s) = D^s L(α, s)` and
`A₂(s) = E^s L(β, s)`, the Dirichlet series of `single E 1 * α * b₁` and `single D 1 * β * b₂`
agree on the half-plane, so these arithmetic functions are equal, and their coprime factors are
`b₁` and `b₂`. -/
theorem IsSmoothFactor.eq_of_mul_eq_mul {A₁ A₂ B₁ B₂ : ℂ → ℂ} (hA₁ : IsSmoothFactor Q A₁)
    (hA₂ : IsSmoothFactor Q A₂) {b₁ b₂ : ArithmeticFunction ℂ}
    (hb₁ : Function.support b₁ ⊆ {n | n.Coprime Q}) (hb₂ : Function.support b₂ ⊆ {n | n.Coprime Q})
    (h₁ : b₁ 1 = 1) (h₂ : b₂ 1 = 1) {x : ℝ}
    (hB₁ : ∀ s : ℂ, x < s.re → LSeriesHasSum ↗b₁ s (B₁ s))
    (hB₂ : ∀ s : ℂ, x < s.re → LSeriesHasSum ↗b₂ s (B₂ s))
    (h : ∀ s : ℂ, x < s.re → A₁ s * B₁ s = A₂ s * B₂ s) : b₁ = b₂ := by
  obtain ⟨D, hD, α, hα, hαQ, hαs, hA₁⟩ := hA₁
  obtain ⟨E, hE, β, -, hβQ, hβs, hA₂⟩ := hA₂
  have hD0 := Nat.ne_zero_of_mem_factoredNumbers hD
  have hE0 := Nat.ne_zero_of_mem_factoredNumbers hE
  have hsum {m : ℕ} {γ b : ArithmeticFunction ℂ} (hγ : ∀ s, LSeriesSummable ↗γ s) {s : ℂ}
      (hb : LSeriesSummable ↗b s) : LSeriesSummable ↗(single m (1 : ℂ) * γ * b) s :=
    LSeriesSummable_mul (LSeriesSummable_mul (LSeriesSummable_single m 1 s) (hγ s)) hb
  have hx : x < ((x + 1 : ℝ) : ℂ).re := by simp
  -- dividing by `D^s E^s`, the identity becomes one of Dirichlet series
  have hmul : single E (1 : ℂ) * α * b₁ = single D (1 : ℂ) * β * b₂ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ArithmeticFunction.map_zero]
    refine LSeries.eq_of_LSeries_eventually_eq
      ((hsum hαs (hB₁ _ hx).LSeriesSummable).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
      ((hsum hβs (hB₂ _ hx).LSeriesSummable).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
      ?_ hn
    filter_upwards [Filter.eventually_gt_atTop x] with y hy
    have hy' : x < (y : ℂ).re := by rwa [Complex.ofReal_re]
    have H := h _ hy'
    rw [hA₁, hA₂] at H
    have hDy : (D : ℂ) ^ (y : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hD0))
    have hEy : (E : ℂ) ^ (y : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hE0))
    rw [mul_assoc (single E _), mul_assoc (single D _), LSeries_single_mul hE0,
      LSeries_single_mul hD0, LSeries_mul' (hαs _) (hB₁ _ hy').LSeriesSummable,
      LSeries_mul' (hβs _) (hB₂ _ hy').LSeriesSummable, (hB₁ _ hy').LSeries_eq,
      (hB₂ _ hy').LSeries_eq, Complex.cpow_neg, Complex.cpow_neg]
    field_simp
    linear_combination H
  -- the `Q`-smooth factors are `single E 1 * α` and `single D 1 * β`
  have hT : ∀ a ∈ Nat.factoredNumbers Q.primeFactors, ∀ b ∈ Nat.factoredNumbers Q.primeFactors,
      a * b ∈ Nat.factoredNumbers Q.primeFactors :=
    fun _ ha _ hb ↦ Nat.mul_mem_factoredNumbers ha hb
  exact ((mul_eq_mul_iff_of_smooth_support_of_coprime_support
    (support_mul_subset hT ((support_single_subset E 1).trans (Set.singleton_subset_iff.mpr hE))
      hαQ)
    (support_mul_subset hT ((support_single_subset D 1).trans (Set.singleton_subset_iff.mpr hD))
      hβQ)
    hb₁ hb₂ h₁ h₂ (mul_ne_zero (single_ne_zero hE0 one_ne_zero) hα)).mp hmul).2

end TauCeti.LSeries
