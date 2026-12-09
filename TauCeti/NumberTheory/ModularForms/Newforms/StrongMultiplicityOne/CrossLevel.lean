/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.SmoothCoprime
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.DilateSq
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

/-!
# Strong multiplicity one across levels from the coefficients at the primes

Let `f` and `g` be newforms of the same weight `k` and of levels `N` and `M`, whose Fourier
coefficients `a_p` agree at every prime `p ∤ N M` outside a finite set. Nothing is assumed about
their nebentypes `χ` and `χ'`. Then `N = M`, `χ = χ'`, and `f = g` as functions on `ℍ` (Miyake,
Theorem 4.6.19). By
`HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq` it suffices to
show that `χ` and `χ'` induce the same character modulo `lcm N M`.

The value of a nebentypus at a good prime `ℓ` is not determined by `a_ℓ`. It is recovered from the
nebentypus identity
`Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_rootNumber_mul_LFunction_eq`. For a
nonzero common multiple `Q` of `N` and `M` such that `a_p(f) = a_p(g)` at every prime `p ∤ Q`, write
`χ` and `χ'` also for the nebentypes raised to level `Q`. On `Re s > k / 2 + 1` the identity has the
shape `A_f(s) B_f(s) = A_g(s) B_g(s)`, where

`B_f(s) = L(2s - k, χ⁻¹) L(4s - 2k - 1, χ'⁻²) L(2s - k + 1, χ'⁻¹) L(4s - 2k + 2, χ⁻²)`

is a product of Dirichlet L-functions of characters modulo `Q`, `B_g` is the same with `χ` and
`χ'` exchanged, and `A_f`, `A_g` are finite products of constants, powers `n^s` and Euler factors
at the primes dividing `Q`. So `A_f(s) = D^s ∑ α(n) n^(-s)` for some `D` and some finitely
supported `α` on the `Q`-smooth numbers `Nat.factoredNumbers Q.primeFactors`, the positive
integers all of whose prime factors divide `Q`; and `α ≠ 0`,
because arithmetic functions have no zero divisors (`ArithmeticFunction.instNoZeroDivisors`). The
coefficients `b_f` of `B_f` are supported on the integers prime to `Q`, with `b_f(1) = 1`.
Clearing the powers `D^s` and comparing coefficients, the `Q`-smooth and the coprime parts
separate (`ArithmeticFunction.eq_of_mul_eq_mul_of_coprime`), so `b_f = b_g`. At the square of a
prime `ℓ ∤ Q`,

`b_f(ℓ²) = χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` and `b_g(ℓ²) = χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)`,

so `(χ(ℓ)⁻¹ - χ'(ℓ)⁻¹) (ℓ^k - ℓ^(k-1)) = 0`, and `χ(ℓ) = χ'(ℓ)`.

## Main results

All in the namespace `HeckeRing.GL2.Newform`:

* `χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq`: if `a_p(f) = a_p(g)` at every
  prime `p ∤ Q` outside a finite set, for a common multiple `Q` of the levels, the nebentypes
  induce the same character modulo `Q`.
* `exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq`: **strong
  multiplicity one across levels**, from the coefficients at the primes alone: `N = M`, the
  nebentypes agree, and `f = g` as functions on `ℍ`.

## References

* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.19.
-/

public section

open UpperHalfPlane LSeries DirichletCharacter Filter Polynomial
open scoped LSeries.notation

namespace HeckeRing.GL2.Newform

/-! ### Dirichlet series with `Q`-smooth frequencies -/

/-- The L-series of the function with value `c` at `m ≠ 0` and `0` elsewhere is `c m^(-s)`. -/
private theorem LSeries_pi_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries (Pi.single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_single m fun n hn ↦ by simp [LSeries.term_def, Pi.single_eq_of_ne hn],
    LSeries.term_of_ne_zero hm, Pi.single_eq_same, Complex.cpow_neg, div_eq_mul_inv]

/-- The L-series of a function supported at one point converges everywhere. -/
private theorem LSeriesSummable_pi_single (m : ℕ) (c s : ℂ) :
    LSeriesSummable (Pi.single m c) s :=
  summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by
    simp [LSeries.term_def, Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn)]

/-- The arithmetic function with value `c` at `m ≠ 0` and `0` elsewhere. -/
private noncomputable def single (m : ℕ) (c : ℂ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (Pi.single m c)

private theorem LSeries_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries ↗(single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [← LSeries_pi_single hm]
  exact LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) s

private theorem LSeriesSummable_single (m : ℕ) (c s : ℂ) : LSeriesSummable ↗(single m c) s :=
  (LSeriesSummable_congr s fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn).mpr
    (LSeriesSummable_pi_single m c s)

private theorem single_apply_self {m : ℕ} (hm : m ≠ 0) (c : ℂ) : single m c m = c := by
  simp [single, TauCeti.toArithmeticFunction_apply _ hm]

private theorem single_ne_zero {m : ℕ} (hm : m ≠ 0) {c : ℂ} (hc : c ≠ 0) : single m c ≠ 0 :=
  fun h ↦ hc (by rw [← single_apply_self hm c, h, zero_apply])

private theorem support_single (m : ℕ) (c : ℂ) : Function.support (single m c) ⊆ {m} :=
  fun n hn ↦ by_contra fun h ↦ hn (by simp [single, toArithmeticFunction, Pi.single_eq_of_ne h])

/-- The coefficients of the Dirichlet series `∑ cᵢ (q^i)^(-s)`, the polynomial `∑ cᵢ Xⁱ` at
`X = q^(-s)`. -/
private noncomputable def polyCoeff (q : ℕ) (P : ℂ[X]) : ArithmeticFunction ℂ :=
  toArithmeticFunction (∑ i ∈ P.support, Pi.single (q ^ i) (P.coeff i))

private theorem polyCoeff_apply_pow {q : ℕ} (hq : 1 < q) (P : ℂ[X]) (i : ℕ) :
    polyCoeff q P (q ^ i) = P.coeff i := by
  rw [polyCoeff, TauCeti.toArithmeticFunction_apply _ (pow_ne_zero _ (by omega)),
    Finset.sum_apply]
  simp_rw [Pi.single_apply, (Nat.pow_right_injective hq).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · exact (Polynomial.notMem_support_iff.mp hi).symm

private theorem polyCoeff_ne_zero {q : ℕ} (hq : 1 < q) {P : ℂ[X]} (hP : P ≠ 0) :
    polyCoeff q P ≠ 0 := by
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
  exact fun h ↦ Polynomial.mem_support_iff.mp hi (by
    rw [← polyCoeff_apply_pow hq P i, h, zero_apply])

private theorem support_polyCoeff (q : ℕ) (P : ℂ[X]) :
    Function.support (polyCoeff q P) ⊆ Set.range (q ^ ·) := fun n hn ↦ by
  by_contra h
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hn (by simp)
  refine hn ?_
  rw [polyCoeff, TauCeti.toArithmeticFunction_apply _ hn0, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (fun e ↦ h ⟨i, e.symm⟩) _

private theorem LSeries_polyCoeff {q : ℕ} (hq : q ≠ 0) (P : ℂ[X]) (s : ℂ) :
    LSeries ↗(polyCoeff q P) s = P.eval ((q : ℂ) ^ (-s)) := by
  rw [polyCoeff, LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) s,
    LSeries_sum fun _ _ ↦ LSeriesSummable_pi_single _ _ s, eval_eq_sum, sum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LSeries_pi_single (pow_ne_zero _ hq), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

private theorem LSeriesSummable_polyCoeff (q : ℕ) (P : ℂ[X]) (s : ℂ) :
    LSeriesSummable ↗(polyCoeff q P) s :=
  (LSeriesSummable_congr s fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn).mpr
    (LSeriesSummable.sum fun _ _ ↦ LSeriesSummable_pi_single _ _ s)

/-- A function `A` of the shape `D ^ s ∑ α(n) n^(-s)`, where
`D ∈ Nat.factoredNumbers Q.primeFactors` and `α ≠ 0` is supported on
`Nat.factoredNumbers Q.primeFactors`, with a Dirichlet series converging absolutely everywhere.
Here `n ∈ Nat.factoredNumbers Q.primeFactors` means that `n ≠ 0` and every prime factor of `n` is a
prime factor of `Q`; at `Q = 0` this allows only `n = 1`. -/
private def IsSmoothFactor (Q : ℕ) (A : ℂ → ℂ) : Prop :=
  ∃ D ∈ Nat.factoredNumbers Q.primeFactors, ∃ α : ArithmeticFunction ℂ, α ≠ 0 ∧
    Function.support α ⊆ Nat.factoredNumbers Q.primeFactors ∧ (∀ s, LSeriesSummable ↗α s) ∧
    ∀ s, A s = (D : ℂ) ^ s * LSeries ↗α s

variable {Q : ℕ}

/-- Powers of `Q`-smooth numbers are `Q`-smooth. -/
private theorem pow_mem_factoredNumbers {n : ℕ} (hn : n ∈ Nat.factoredNumbers Q.primeFactors)
    (j : ℕ) : n ^ j ∈ Nat.factoredNumbers Q.primeFactors := by
  induction j with
  | zero => simp [Nat.mem_factoredNumbers]
  | succ j ih => exact pow_succ n j ▸ Nat.mul_mem_factoredNumbers ih hn

/-- A convolution of functions supported on the `Q`-smooth numbers is supported on them. -/
private theorem support_mul_subset {α β : ArithmeticFunction ℂ}
    (hα : Function.support α ⊆ Nat.factoredNumbers Q.primeFactors)
    (hβ : Function.support β ⊆ Nat.factoredNumbers Q.primeFactors) :
    Function.support (α * β) ⊆ Nat.factoredNumbers Q.primeFactors := fun n hn ↦ by
  rw [Function.mem_support, ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨d, e⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← (Nat.mem_divisorsAntidiagonal.mp hde).1]
  exact Nat.mul_mem_factoredNumbers (hα (left_ne_zero_of_mul hne))
    (hβ (right_ne_zero_of_mul hne))

private theorem IsSmoothFactor.congr {A B : ℂ → ℂ} (hA : IsSmoothFactor Q A)
    (h : ∀ s, A s = B s) : IsSmoothFactor Q B :=
  funext h ▸ hA

private theorem IsSmoothFactor.mul {A B : ℂ → ℂ} (hA : IsSmoothFactor Q A)
    (hB : IsSmoothFactor Q B) : IsSmoothFactor Q fun s ↦ A s * B s := by
  obtain ⟨D, hD, α, hα, hαQ, hαs, hA⟩ := hA
  obtain ⟨E, hE, β, hβ, hβQ, hβs, hB⟩ := hB
  refine ⟨D * E, Nat.mul_mem_factoredNumbers hD hE, α * β, mul_ne_zero hα hβ,
    support_mul_subset hαQ hβQ, fun s ↦ ArithmeticFunction.LSeriesSummable_mul (hαs s) (hβs s),
    fun s ↦ ?_⟩
  change A s * B s = _
  rw [hA, hB, ArithmeticFunction.LSeries_mul' (hαs s) (hβs s), Nat.cast_mul,
    Complex.natCast_mul_cpow]
  ring

private theorem isSmoothFactor_const {c : ℂ} (hc : c ≠ 0) : IsSmoothFactor Q fun _ ↦ c := by
  refine ⟨1, by simp [Nat.mem_factoredNumbers], single 1 c, single_ne_zero one_ne_zero hc,
    (support_single 1 c).trans (by simp [Nat.mem_factoredNumbers]), LSeriesSummable_single 1 c,
    fun s ↦ ?_⟩
  rw [LSeries_single one_ne_zero, Nat.cast_one, Complex.one_cpow, Complex.one_cpow, one_mul,
    mul_one]

private theorem IsSmoothFactor.prod {T : Finset ℕ} {A : ℕ → ℂ → ℂ}
    (h : ∀ p ∈ T, IsSmoothFactor Q (A p)) : IsSmoothFactor Q fun s ↦ ∏ p ∈ T, A p s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (isSmoothFactor_const one_ne_zero).congr fun _ ↦ by simp
  | insert p T hpT ih =>
    exact ((h p (Finset.mem_insert_self p T)).mul
      (ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq))).congr fun s ↦
      (Finset.prod_insert (f := fun q ↦ A q s) hpT).symm

/-- A power `n ^ (j s + w)` of a `Q`-smooth `n`. -/
private theorem isSmoothFactor_cpow {n : ℕ} (hn : n ∈ Nat.factoredNumbers Q.primeFactors) (j : ℕ)
    (w : ℂ) {e : ℂ → ℂ} (he : ∀ s, e s = j * s + w) :
    IsSmoothFactor Q fun s ↦ (n : ℂ) ^ e s := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers hn)
  refine ⟨n ^ j, pow_mem_factoredNumbers hn j, single 1 ((n : ℂ) ^ w),
    single_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hn0)),
    (support_single 1 _).trans (by simp [Nat.mem_factoredNumbers]), LSeriesSummable_single 1 _,
    fun s ↦ ?_⟩
  change (n : ℂ) ^ e s = _
  rw [he, LSeries_single one_ne_zero, Nat.cast_one, Complex.one_cpow, mul_one,
    Complex.cpow_add _ _ hn0, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]

/-- The value at `X = p^(-s)` of a nonzero polynomial, times a power of `p^s`, for a prime
`p ∣ Q`. -/
private theorem isSmoothFactor_eval {p : ℕ} (hp : p ∈ Q.primeFactors) (j : ℕ) {P : ℂ[X]}
    (hP : P ≠ 0) {A : ℂ → ℂ} (hA : ∀ s, A s = ((p : ℂ) ^ s) ^ j * P.eval ((p : ℂ) ^ (-s))) :
    IsSmoothFactor Q A := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpQ : p ∈ Nat.factoredNumbers Q.primeFactors :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨hp'.ne_zero, by
      rw [hp'.primeFactors]
      exact Finset.singleton_subset_iff.mpr hp⟩
  refine ⟨p ^ j, pow_mem_factoredNumbers hpQ j, polyCoeff p P, polyCoeff_ne_zero hp'.one_lt hP,
    (support_polyCoeff p P).trans ?_, LSeriesSummable_polyCoeff p P, fun s ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact pow_mem_factoredNumbers hpQ i
  rw [hA, LSeries_polyCoeff hp'.ne_zero, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

/-! ### The factors of the nebentypus identity at the primes dividing `Q` -/

/-- The Euler factor `1 - a X + c X²` at `X = p^(-s)`, for a prime `p ∣ Q`. -/
private theorem isSmoothFactor_eulerFactor {p : ℕ} (hp : p ∈ Q.primeFactors) (a c : ℂ) :
    IsSmoothFactor Q fun s ↦ 1 - a * (p : ℂ) ^ (-s) + c * (p : ℂ) ^ (-2 * s) := by
  refine isSmoothFactor_eval hp 0 (P := 1 - C a * X + C c * X ^ 2) (fun h ↦ ?_) fun s ↦ ?_
  · simpa using congr(($h).coeff 0)
  · rw [show -2 * s = 2 * -s by ring, Complex.cpow_ofNat_mul]
    simp

/-- The Euler factor `1 - a X + c X²` at `X = p^(s - w)`, for a prime `p ∣ Q`. -/
private theorem isSmoothFactor_eulerFactor_sub {p : ℕ} (hp : p ∈ Q.primeFactors) (a c w : ℂ) :
    IsSmoothFactor Q fun s ↦ 1 - a * (p : ℂ) ^ (s - w) + c * (p : ℂ) ^ (2 * (s - w)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine isSmoothFactor_eval hp 2
    (P := X ^ 2 - C (a * (p : ℂ) ^ (-w)) * X + C (c * ((p : ℂ) ^ (-w)) ^ 2)) (fun h ↦ ?_)
    fun s ↦ ?_
  · have := congr(($h).coeff 2)
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at this
    norm_num at this
  · have hs : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
    have hw : (p : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    rw [Complex.cpow_ofNat_mul, Complex.cpow_sub _ _ hp0, Complex.cpow_neg, Complex.cpow_neg]
    field_simp

/-- `1 - c p^(j s + w)` for a prime `p ∣ Q` and `j ≠ 0`. -/
private theorem isSmoothFactor_one_sub_cpow {p : ℕ} (hp : p ∈ Q.primeFactors) (c w : ℂ) {j : ℕ}
    (hj : j ≠ 0) {e : ℂ → ℂ} (he : ∀ s, e s = j * s + w) :
    IsSmoothFactor Q fun s ↦ 1 - c * (p : ℂ) ^ e s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine isSmoothFactor_eval hp j (P := X ^ j - C (c * (p : ℂ) ^ w)) (fun h ↦ ?_) fun s ↦ ?_
  · have := congr(($h).coeff j)
    simp only [coeff_sub, coeff_X_pow, coeff_C, hj, ↓reduceIte, coeff_zero] at this
    norm_num at this
  · have hs : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    rw [he, Complex.cpow_add _ _ hp0, Complex.cpow_nat_mul, Complex.cpow_neg, inv_pow, mul_sub,
      mul_inv_cancel₀ (pow_ne_zero _ hs)]
    ring

/-- `1 - c p^(w - j s)` for a prime `p ∣ Q` and `j ≠ 0`. -/
private theorem isSmoothFactor_one_sub_cpow_sub {p : ℕ} (hp : p ∈ Q.primeFactors) (c w : ℂ)
    {j : ℕ} (hj : j ≠ 0) {e : ℂ → ℂ} (he : ∀ s, e s = w - j * s) :
    IsSmoothFactor Q fun s ↦ 1 - c * (p : ℂ) ^ e s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine isSmoothFactor_eval hp 0 (P := 1 - C (c * (p : ℂ) ^ w) * X ^ j) (fun h ↦ ?_) fun s ↦ ?_
  · have := congr(($h).coeff 0)
    simp only [coeff_sub, coeff_one, coeff_C_mul_X_pow, Ne.symm hj, ↓reduceIte, coeff_zero] at this
    norm_num at this
  · simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X, eval_C, pow_zero, one_mul]
    rw [he, show w - j * s = w + j * -s by ring, Complex.cpow_add _ _ hp0, Complex.cpow_nat_mul]
    ring

/-! ### The Dirichlet L-functions as one Dirichlet series -/

/-- The coefficients `ψ(n) n^w` of the Dirichlet series `L(s - w, ψ)`. -/
private noncomputable def twistCoeff (ψ : DirichletCharacter ℂ Q) (w : ℂ) :
    ArithmeticFunction ℂ :=
  toArithmeticFunction fun n ↦ ψ n * (n : ℂ) ^ w

private theorem twistCoeff_apply {ψ : DirichletCharacter ℂ Q} {w : ℂ} {n : ℕ} (hn : n ≠ 0) :
    twistCoeff ψ w n = ψ n * (n : ℂ) ^ w :=
  TauCeti.toArithmeticFunction_apply _ hn

private theorem twistCoeff_apply_one (ψ : DirichletCharacter ℂ Q) (w : ℂ) :
    twistCoeff ψ w 1 = 1 := by
  rw [twistCoeff_apply one_ne_zero, Nat.cast_one, map_one, Nat.cast_one, Complex.one_cpow,
    mul_one]

private theorem coprime_of_twistCoeff_ne_zero {ψ : DirichletCharacter ℂ Q} {w : ℂ} {n : ℕ}
    (h : twistCoeff ψ w n ≠ 0) : n.Coprime Q := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  rw [twistCoeff_apply hn] at h
  by_contra hc
  exact h (by rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n Q).mp hc), zero_mul])

private theorem LSeries_twistCoeff [NeZero Q] (ψ : DirichletCharacter ℂ Q) (w : ℂ) {z : ℂ}
    (hz : 1 < (z - w).re) : LSeries ↗(twistCoeff ψ w) z = LFunction ψ (z - w) := by
  rw [twistCoeff, LSeries_congr (fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn) z,
    TauCeti.LSeries.LSeries_mul_natCast_cpow, LFunction_eq_LSeries ψ hz]

private theorem LSeriesSummable_twistCoeff (ψ : DirichletCharacter ℂ Q) (w : ℂ) {z : ℂ}
    (hz : 1 < (z - w).re) : LSeriesSummable ↗(twistCoeff ψ w) z := by
  rw [twistCoeff, LSeriesSummable_congr z fun hn ↦ TauCeti.toArithmeticFunction_apply _ hn,
    TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_iff]
  exact ψ.LSeriesSummable_of_one_lt_re hz

/-- The coefficients of `L(2s - k, ψ₁) L(4s - 2k - 1, ψ₂) L(2s - k + 1, ψ₃) L(4s - 2k + 2, ψ₄)`. -/
private noncomputable def bCoeff (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    ArithmeticFunction ℂ :=
  (twistCoeff ψ₁ k * (twistCoeff ψ₂ (2 * k + 1)).dilateSq * twistCoeff ψ₃ (k - 1) *
    (twistCoeff ψ₄ (2 * k - 2)).dilateSq).dilateSq

private theorem LSeries_bCoeff [NeZero Q] (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) {s : ℂ}
    (hs : (k : ℝ) / 2 + 1 < s.re) :
    LSeriesSummable ↗(bCoeff k ψ₁ ψ₂ ψ₃ ψ₄) s ∧ LSeries ↗(bCoeff k ψ₁ ψ₂ ψ₃ ψ₄) s =
      LFunction ψ₁ (2 * s - k) * LFunction ψ₂ (4 * s - 2 * k - 1) *
        LFunction ψ₃ (2 * s - k + 1) * LFunction ψ₄ (2 * (2 * s - k + 1)) := by
  have h₁ : 1 < (2 * s - (k : ℂ)).re := by
    norm_num
    linarith
  have h₂ : 1 < (2 * (2 * s) - (2 * (k : ℂ) + 1)).re := by
    norm_num
    linarith
  have h₃ : 1 < (2 * s - ((k : ℂ) - 1)).re := by
    norm_num
    linarith
  have h₄ : 1 < (2 * (2 * s) - (2 * (k : ℂ) - 2)).re := by
    norm_num
    linarith
  have S₁ := LSeriesSummable_twistCoeff ψ₁ _ h₁
  have S₂ := (ArithmeticFunction.LSeriesSummable_dilateSq_iff _ _).mpr
    (LSeriesSummable_twistCoeff ψ₂ _ h₂)
  have S₃ := LSeriesSummable_twistCoeff ψ₃ _ h₃
  have S₄ := (ArithmeticFunction.LSeriesSummable_dilateSq_iff _ _).mpr
    (LSeriesSummable_twistCoeff ψ₄ _ h₄)
  have S₁₂ := ArithmeticFunction.LSeriesSummable_mul S₁ S₂
  have S₁₂₃ := ArithmeticFunction.LSeriesSummable_mul S₁₂ S₃
  refine ⟨(ArithmeticFunction.LSeriesSummable_dilateSq_iff _ _).mpr
    (ArithmeticFunction.LSeriesSummable_mul S₁₂₃ S₄), ?_⟩
  rw [bCoeff, ArithmeticFunction.LSeries_dilateSq, ArithmeticFunction.LSeries_mul' S₁₂₃ S₄,
    ArithmeticFunction.LSeries_mul' S₁₂ S₃, ArithmeticFunction.LSeries_mul' S₁ S₂,
    ArithmeticFunction.LSeries_dilateSq, ArithmeticFunction.LSeries_dilateSq,
    LSeries_twistCoeff _ _ h₁, LSeries_twistCoeff _ _ h₂, LSeries_twistCoeff _ _ h₃,
    LSeries_twistCoeff _ _ h₄, show 2 * (2 * s) - (2 * (k : ℂ) + 1) = 4 * s - 2 * k - 1 by ring,
    show 2 * s - ((k : ℂ) - 1) = 2 * s - k + 1 by ring,
    show 2 * (2 * s) - (2 * (k : ℂ) - 2) = 2 * (2 * s - k + 1) by ring]

/-- A convolution of functions supported on the integers prime to `Q` is supported on them. -/
private theorem coprime_of_mul_ne_zero {F G : ArithmeticFunction ℂ}
    (hF : ∀ n, F n ≠ 0 → n.Coprime Q) (hG : ∀ n, G n ≠ 0 → n.Coprime Q) {n : ℕ}
    (h : (F * G) n ≠ 0) : n.Coprime Q := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨⟨d, e⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← (Nat.mem_divisorsAntidiagonal.mp hde).1]
  exact Nat.coprime_mul_iff_left.mpr
    ⟨hF d (left_ne_zero_of_mul hne), hG e (right_ne_zero_of_mul hne)⟩

private theorem coprime_of_dilateSq_ne_zero {F : ArithmeticFunction ℂ}
    (hF : ∀ n, F n ≠ 0 → n.Coprime Q) {n : ℕ} (h : F.dilateSq n ≠ 0) : n.Coprime Q := by
  obtain ⟨m, rfl⟩ := F.exists_eq_sq_of_dilateSq_apply_ne_zero h
  rw [ArithmeticFunction.dilateSq_apply_sq] at h
  exact (hF m h).pow_left 2

private theorem coprime_of_bCoeff_ne_zero {k : ℤ} {ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q} {n : ℕ}
    (h : bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ n ≠ 0) : n.Coprime Q := by
  have ht {ψ : DirichletCharacter ℂ Q} {w : ℂ} : ∀ n, twistCoeff ψ w n ≠ 0 → n.Coprime Q :=
    fun _ ↦ coprime_of_twistCoeff_ne_zero
  exact coprime_of_dilateSq_ne_zero (fun _ ↦ coprime_of_mul_ne_zero
    (fun _ ↦ coprime_of_mul_ne_zero (fun _ ↦ coprime_of_mul_ne_zero ht
      fun _ ↦ coprime_of_dilateSq_ne_zero ht) ht) fun _ ↦ coprime_of_dilateSq_ne_zero ht) h

private theorem dilateSq_apply_one (F : ArithmeticFunction ℂ) : F.dilateSq 1 = F 1 := by
  simpa using F.dilateSq_apply_sq 1

private theorem bCoeff_apply_one (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ 1 = 1 := by
  simp only [bCoeff, dilateSq_apply_one, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one,
    mul_one]

/-- A convolution at a prime. -/
private theorem mul_apply_prime (F G : ArithmeticFunction ℂ) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (F * G) ℓ = F 1 * G ℓ + F ℓ * G 1 := by
  simpa [Finset.Nat.antidiagonal_succ, add_comm] using
    ArithmeticFunction.mul_apply_prime_pow F G hℓ 1

/-- At the square of a prime `ℓ` only `L(2s - k, ψ₁)` and `L(2s - k + 1, ψ₃)` contribute. -/
private theorem bCoeff_apply_sq (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) {ℓ : ℕ}
    (hℓ : ℓ.Prime) :
    bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ (ℓ ^ 2) = ψ₁ ℓ * (ℓ : ℂ) ^ (k : ℂ) + ψ₃ ℓ * (ℓ : ℂ) ^ ((k : ℂ) - 1) := by
  have hsq (F : ArithmeticFunction ℂ) : F.dilateSq ℓ = 0 :=
    F.dilateSq_apply_of_not_isSquare hℓ.prime.not_isSquare
  rw [bCoeff, ArithmeticFunction.dilateSq_apply_sq, mul_apply_prime _ _ hℓ, mul_apply_prime _ _ hℓ,
    mul_apply_prime _ _ hℓ, hsq, hsq, twistCoeff_apply hℓ.ne_zero, twistCoeff_apply hℓ.ne_zero]
  simp only [dilateSq_apply_one, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one]
  ring

/-! ### Comparing the coefficients of the nebentypus identity -/

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- The factor in front of the Dirichlet L-functions on the left side of the nebentypus identity
`Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_rootNumber_mul_LFunction_eq`. -/
private noncomputable def smoothFactor [NeZero Q] (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) (s : ℂ) : ℂ :=
  f.frickePseudoEigenvalue * (N : ℂ) ^ (s - (k : ℂ) / 2) *
    (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (s - k) +
      f.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (2 * (s - k)))) *
    (∏ p ∈ Q.primeFactors, (1 - (qExpansion 1 g.conj.toCuspForm).coeff p * (p : ℂ) ^ (-s) +
      g.conj.dirichletLift p * (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-2 * s))) *
    ((changeLevel hN f.dirichletLift).primitiveCharacter.rootNumber *
      ((changeLevel hN f.dirichletLift).conductor : ℂ) ^ (2 * s - k - 1 / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift).primitiveCharacter p *
        (p : ℂ) ^ (2 * s - k - 1))) *
      ∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift).primitiveCharacter⁻¹ p *
        (p : ℂ) ^ (k - 2 * s))) *
    ((changeLevel hM g.dirichletLift ^ 2).primitiveCharacter.rootNumber *
      ((changeLevel hM g.dirichletLift ^ 2).conductor : ℂ) ^ (4 * s - 2 * k - 3 / 2) *
      (∏ p ∈ Q.primeFactors, (1 - (changeLevel hM g.dirichletLift ^ 2).primitiveCharacter p *
        (p : ℂ) ^ (4 * s - 2 * k - 2))) *
      ∏ p ∈ Q.primeFactors, (1 - (changeLevel hN f.dirichletLift ^ 2).primitiveCharacter⁻¹ p *
        (p : ℂ) ^ (2 * k - 4 * s + 1)))

/-- The factor in front of the Dirichlet L-functions is `D^s` times a nonzero Dirichlet series
supported on the `Q`-smooth numbers: a product of nonzero constants, powers of divisors of `Q` and
Euler factors at the primes dividing `Q`. -/
private theorem isSmoothFactor_smoothFactor [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) : IsSmoothFactor Q (smoothFactor f g hN hM) := by
  have hdvd {n : ℕ} (hn : n ∣ Q) : n ∈ Nat.factoredNumbers Q.primeFactors :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hn, Nat.primeFactors_mono hn (NeZero.ne Q)⟩
  have hε (ψ : DirichletCharacter ℂ Q) : ψ.primitiveCharacter.rootNumber ≠ 0 :=
    rootNumber_ne_zero ψ.primitiveCharacter_isPrimitive
  unfold smoothFactor
  refine .mul (.mul (.mul (.mul (.mul ?_ ?_) ?_) ?_) (.mul (.mul (.mul ?_ ?_) ?_) ?_))
    (.mul (.mul (.mul ?_ ?_) ?_) ?_)
  · exact isSmoothFactor_const f.frickePseudoEigenvalue_ne_zero
  · exact isSmoothFactor_cpow (hdvd hN) 1 (-((k : ℂ) / 2)) fun s ↦ by push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_eulerFactor_sub hp _ _ _
  · exact .prod fun p hp ↦ isSmoothFactor_eulerFactor hp _ _
  · exact isSmoothFactor_const (hε _)
  · exact isSmoothFactor_cpow (hdvd (conductor_dvd_level _)) 2 (-(k : ℂ) - 1 / 2) fun s ↦ by
      push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow hp _ (-(k : ℂ) - 1) two_ne_zero fun s ↦ by
      push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow_sub hp _ (k : ℂ) two_ne_zero fun s ↦ by
      push_cast; ring
  · exact isSmoothFactor_const (hε _)
  · exact isSmoothFactor_cpow (hdvd (conductor_dvd_level _)) 4 (-2 * (k : ℂ) - 3 / 2) fun s ↦ by
      push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow hp _ (-2 * (k : ℂ) - 2) four_ne_zero
      fun s ↦ by push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow_sub hp _ (2 * (k : ℂ) + 1) four_ne_zero
      fun s ↦ by push_cast; ring

/-- The coefficients of the product of Dirichlet L-functions on the left side of the nebentypus
identity. -/
private noncomputable def lFunctionCoeff (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : ArithmeticFunction ℂ :=
  bCoeff k (changeLevel hN f.dirichletLift)⁻¹ (changeLevel hM g.dirichletLift ^ 2)⁻¹
    (changeLevel hM g.conj.dirichletLift) (changeLevel hN f.conj.dirichletLift ^ 2)

private theorem LSeriesSummable_lFunctionCoeff [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    LSeriesSummable ↗(lFunctionCoeff f g hN hM) s :=
  (LSeries_bCoeff k _ _ _ _ hs).1

/-- The nebentypus identity, with its Dirichlet L-functions as one Dirichlet series. -/
private theorem smoothFactor_mul_LSeries_eq [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    smoothFactor f g hN hM s * LSeries ↗(lFunctionCoeff f g hN hM) s =
      smoothFactor g f hM hN s * LSeries ↗(lFunctionCoeff g f hM hN) s := by
  rw [lFunctionCoeff, lFunctionCoeff, (LSeries_bCoeff k _ _ _ _ hs).2,
    (LSeries_bCoeff k _ _ _ _ hs).2]
  simp only [← mul_assoc]
  exact frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_rootNumber_mul_LFunction_eq f g hN hM
    h hs

/-- The Dirichlet series of `single m 1 * γ * b`, for `m ≠ 0`. -/
private theorem LSeries_single_mul_mul {m : ℕ} (hm : m ≠ 0) {γ b : ArithmeticFunction ℂ} {s : ℂ}
    (hγ : LSeriesSummable ↗γ s) (hb : LSeriesSummable ↗b s) :
    LSeriesSummable ↗(single m 1 * γ * b) s ∧
      LSeries ↗(single m 1 * γ * b) s = (m : ℂ) ^ (-s) * (LSeries ↗γ s * LSeries ↗b s) := by
  have h₁ := ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_single m 1 s) hγ
  refine ⟨ArithmeticFunction.LSeriesSummable_mul h₁ hb, ?_⟩
  rw [ArithmeticFunction.LSeries_mul' h₁ hb,
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_single m 1 s) hγ, LSeries_single hm, one_mul,
    mul_assoc]

/-- Clearing the powers `D ^ s` and comparing coefficients: the coefficients of the Dirichlet
L-functions on the two sides of the nebentypus identity are equal. -/
private theorem lFunctionCoeff_eq [NeZero Q] (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    lFunctionCoeff f g hN hM = lFunctionCoeff g f hM hN := by
  obtain ⟨D, hD, α, hα, hαQ, hαs, hA⟩ := isSmoothFactor_smoothFactor f g hN hM
  obtain ⟨E, hE, β, -, hβQ, hβs, hB⟩ := isSmoothFactor_smoothFactor g f hM hN
  have hD0 := Nat.ne_zero_of_mem_factoredNumbers hD
  have hE0 := Nat.ne_zero_of_mem_factoredNumbers hE
  have hF {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :=
    LSeries_single_mul_mul hE0 (hαs s) (LSeriesSummable_lFunctionCoeff f g hN hM hs)
  have hG {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :=
    LSeries_single_mul_mul hD0 (hβs s) (LSeriesSummable_lFunctionCoeff g f hM hN hs)
  have key {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
      LSeries ↗(single E 1 * α * lFunctionCoeff f g hN hM) s =
        LSeries ↗(single D 1 * β * lFunctionCoeff g f hM hN) s := by
    have H := smoothFactor_mul_LSeries_eq f g hN hM h hs
    rw [hA, hB] at H
    have hDs : (D : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hD0))
    have hEs : (E : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hE0))
    rw [(hF hs).2, (hG hs).2, Complex.cpow_neg, Complex.cpow_neg]
    field_simp
    linear_combination H
  -- the two Dirichlet series agree on a right half-plane, so their coefficients agree
  have hs₀ : (k : ℝ) / 2 + 1 < (((k : ℝ) / 2 + 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hmul : single E 1 * α * lFunctionCoeff f g hN hM =
      single D 1 * β * lFunctionCoeff g f hM hN := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ArithmeticFunction.map_zero]
    refine LSeries.eq_of_LSeries_eventually_eq
      (((hF hs₀).1.abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _))
      (((hG hs₀).1.abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _)) ?_ hn
    filter_upwards [eventually_gt_atTop ((k : ℝ) / 2 + 1)] with x hx
    exact key (by rwa [Complex.ofReal_re])
  exact ArithmeticFunction.eq_of_mul_eq_mul_of_coprime (Q := Q)
    (support_mul_subset ((support_single E 1).trans (Set.singleton_subset_iff.mpr hE)) hαQ)
    (support_mul_subset ((support_single D 1).trans (Set.singleton_subset_iff.mpr hD)) hβQ)
    (fun _ ↦ coprime_of_bCoeff_ne_zero) (fun _ ↦ coprime_of_bCoeff_ne_zero)
    (bCoeff_apply_one _ _ _ _ _) (bCoeff_apply_one _ _ _ _ _)
    (mul_ne_zero (single_ne_zero hE0 one_ne_zero) hα) hmul

/-- At the square of a prime `ℓ`, the coefficients of the nebentypus identity are
`χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` and `χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)`; these agree only if
`χ(ℓ) = χ'(ℓ)`. -/
private theorem changeLevel_dirichletLift_apply_prime_eq [NeZero Q] (f : Newform N k)
    (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p)
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    changeLevel hN f.dirichletLift ℓ = changeLevel hM g.dirichletLift ℓ := by
  have H := congr($(lFunctionCoeff_eq f g hN hM h) (ℓ ^ 2))
  simp only [lFunctionCoeff, bCoeff_apply_sq _ _ _ _ _ hℓ, dirichletLift_conj, map_inv,
    MulChar.inv_apply_eq_inv'] at H
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hX : (ℓ : ℂ) ^ ((k : ℂ) - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hℓ0)
  have hℓ1 : (ℓ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hℓ.ne_one)
  have hk : (ℓ : ℂ) ^ (k : ℂ) = (ℓ : ℂ) ^ ((k : ℂ) - 1) * ℓ := by
    conv_lhs => rw [← sub_add_cancel (k : ℂ) 1, Complex.cpow_add _ _ hℓ0, Complex.cpow_one]
  rw [hk] at H
  have H' : ((changeLevel hN f.dirichletLift ℓ)⁻¹ - (changeLevel hM g.dirichletLift ℓ)⁻¹) *
      ((ℓ : ℂ) ^ ((k : ℂ) - 1) * ((ℓ : ℂ) - 1)) = 0 := by
    linear_combination H
  exact inv_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_right (mul_ne_zero hX hℓ1)))

/-- The nebentypes of newforms whose coefficients agree at every prime `p ∤ Q` induce the same
Dirichlet character modulo `Q`. -/
private theorem changeLevel_dirichletLift_eq [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    changeLevel hN f.dirichletLift = changeLevel hM g.dirichletLift :=
  eq_iff_eventually_apply_prime_eq.mpr
    (.of_forall fun _ hℓ ↦ changeLevel_dirichletLift_apply_prime_eq f g hN hM h hℓ)

/-! ### Strong multiplicity one across levels -/

/-- **The coefficients at the primes determine the nebentypus across levels.** If newforms `f`
and `g` of the same weight and of levels `N` and `M` dividing `Q` have the same Fourier
coefficient `a_p` at every prime `p ∤ Q` outside a finite set, their nebentypes induce the same
character modulo `Q`. (For `Q = 0` no prime is prime to `Q`, and the conclusion holds because
both nebentypes take the value `(-1)^k` at `-1`.)

Unlike `Newform.χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq`, nothing is assumed at
the composite indices. The proof compares the coefficients of the two sides of the nebentypus
identity `Newform.frickePseudoEigenvalue_mul_cpow_mul_prod_mul_prod_mul_rootNumber_mul_LFunction_eq`
at a multiple of `Q` divisible by the exceptional primes. -/
theorem χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq (f : Newform N k)
    (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q) {S : Finset ℕ}
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q → p ∉ S →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    f.χ.comp (ZMod.unitsMap hN) = g.χ.comp (ZMod.unitsMap hM) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · -- the units of `ZMod 0 = ℤ` are `±1`
    rw [← changeLevel_dirichletLift_toUnitHom, ← changeLevel_dirichletLift_toUnitHom]
    refine congrArg MulChar.toUnitHom (MulChar.ext fun u ↦ ?_)
    obtain hu | hu : (u : ZMod 0) = 1 ∨ (u : ZMod 0) = -1 := Int.isUnit_iff.mp u.isUnit
    · rw [hu, MulChar.map_one, MulChar.map_one]
    · rw [hu, changeLevel_apply_neg_one, changeLevel_apply_neg_one, dirichletLift_apply_neg_one,
        dirichletLift_apply_neg_one]
  -- a multiple of `Q` divisible by the primes of `S`
  have hL : Q ∣ Q * ∏ p ∈ S with p.Prime, p := dvd_mul_right _ _
  have : NeZero (Q * ∏ p ∈ S with p.Prime, p) := ⟨mul_ne_zero hQ
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.ne_zero)⟩
  have hχQ := congrArg MulChar.toUnitHom (changeLevel_dirichletLift_eq f g (hN.trans hL)
    (hM.trans hL) fun p hp hpQ ↦ h p hp (hpQ.coprime_dvd_right hL) fun hpS ↦
      hp.ne_one (hpQ.eq_one_of_dvd (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS, hp⟩)) _)))
  rw [changeLevel_dirichletLift_toUnitHom, changeLevel_dirichletLift_toUnitHom] at hχQ
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hL)).mp ?_
  rwa [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.unitsMap_comp, ZMod.unitsMap_comp]

/-- **Strong multiplicity one across levels, from the coefficients at the primes** (Miyake,
Theorem 4.6.19, for newforms). Let `f` and `g` be newforms of the same weight `k` and of levels
`N` and `M`, whose Fourier coefficients `a_p` agree at every prime `p ∤ N M` outside a finite set
`S`. Then `N = M`, the nebentypes of `f` and `g` are equal, and `f` and `g` are the same function
on `ℍ`.

Nothing is assumed about the nebentypes, nor at the composite indices; compare
`Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq`, which assumes that the
nebentypes induce the same character modulo `lcm N M`, and
`Newform.level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq`, which assumes that the
coefficients agree at all indices prime to `N M` outside `S`. -/
theorem exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq
    (f : Newform N k) (g : Newform M k) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → Nat.Coprime p (N * M) →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    ∃ hNM : N = M, (hNM ▸ f.χ) = g.χ ∧ ⇑f.toCuspForm = ⇑g.toCuspForm := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have hχ := χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq f g
    (Nat.dvd_lcm_left N M) (Nat.dvd_lcm_right N M) (S := S) fun p hp hpL hpS ↦ h p hp hpS
      ((hpL.coprime_dvd_right (Nat.dvd_lcm_left N M)).mul_right
        (hpL.coprime_dvd_right (Nat.dvd_lcm_right N M)))
  obtain ⟨rfl, hfg⟩ := level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq f g hχ (S := S)
    fun p hp hpN hpM hpS ↦ by
      rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN,
        ← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpM]
      exact h p hp hpS (hpN.mul_right hpM)
  exact ⟨rfl, (MonoidHom.cancel_right (ZMod.unitsMap_surjective _)).mp hχ, hfg⟩

end HeckeRing.GL2.Newform
