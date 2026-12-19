/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.JacobiSum
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.Prime
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The law of cubic reciprocity

Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ω]`, and write `(α / π)_3` for the cubic residue symbol at the
ideal `π 𝓞 K`. The law of cubic reciprocity states that `(π₂ / π₁)_3 = (π₁ / π₂)_3` for primary
primes `π₁` and `π₂` of `ℤ[ω]` with different norms
(`TauCeti.IsPrimaryEisenstein.cubic_reciprocity`). It covers the three classical cases at once:
two rational primes `q₁ ≠ q₂ ≡ 2 (mod 3)`, a rational prime and a prime of norm `p ≡ 1 (mod 3)`,
and two primes of different norms `p₁, p₂ ≡ 1 (mod 3)`.

For a primary prime `π` of norm `p` and `P = π 𝓞 K`, let `χ = (· / P)_3` and let `ψ` be a primitive
additive character of `𝓞 K ⧸ P`. Since `J(χ, χ) = π`, the cube of the Gauss sum is
`g(χ, ψ) ^ 3 = p π` (`Ideal.gaussSum_powerResidueSymbol_three_pow_three_eq`). Dually, the Gauss
sum power `Φ(P) = g(χ⁻¹, ψ) ^ 3` of Stickelberger's relation is `p` times the conjugate of `π`,
which we record as `π Φ(P) = p ^ 2` (`Ideal.mul_stickelbergerPhi_three_eq_absNorm_sq`). The
residue symbol of `Φ(P)` at a second prime `P'` of norm prime to `3 p` is
`(Φ(P) / P')_3 = (N P' / P)_3`
(`Ideal.powerResidueSymbol_stickelbergerPhi`), so

`(π / P')_3 (N P' / P)_3 = (p / P')_3 ^ 2`.

Applying this to `(P, P') = (π₁ 𝓞 K, π₂ 𝓞 K)` and to `(π₂ 𝓞 K, π₁ 𝓞 K)` and eliminating the
values `(p₁ / π₂)_3` and `(p₂ / π₁)_3`, which are cube roots of unity, gives the reciprocity law.
Primes with different norms have coprime norms, since `K` is quadratic
(`TauCeti.NumberField.coprime_absNorm_of_absNorm_ne`), and a primary element has norm prime to `3`
(`TauCeti.IsPrimaryEisenstein.absNorm_span_singleton_coprime_three`).

The law extends multiplicatively to a rational integer `A` prime to `3`, which may be negative or
composite: `(A / π)_3 = (π / A)_3` for every primary prime `π`, the right side being the symbol at
the ideal `A 𝓞 K` (`TauCeti.IsPrimaryEisenstein.cubic_reciprocity_intCast`). One of `±A` is
primary, and `(-1 / 𝔞)_3 = 1`. A primary divisor of `A` factors as `-(ρ δ)` with `ρ` a primary
prime and `δ` primary, and `ρ` has a norm different from that of `π` unless `π` divides `A`, in
which case both symbols vanish.

In the normalisation `c ≡ 1 (mod 3)` of `TauCeti.IsOneModThree`, which is closed under products,
the law holds for all elements: `(b / a)_3 = (a / b)_3` for every `a, b ≡ 1 (mod 3)`, prime or
not (`TauCeti.IsOneModThree.cubic_reciprocity`). As `-1` is a cube, the case of primes of different
norms is the law above. The new case is a pair of conjugate primes `π`, `τ π` of one split norm,
`τ` being complex conjugation. There `t = π + τ π` is a rational integer prime to `3`, and
`τ π ≡ t (mod π)` and `π ≡ -τ π (mod t)`, so reciprocity against `t` gives
`(τ π / π)_3 = (π / t)_3 = (τ π / t)_3`. The last symbol is the conjugate of `(π / t)_3`, since
`τ t = t`, so this cube root of unity is fixed by `τ`, which squares the cube roots of unity:
it is `1`. Both sides of the law are multiplicative, and every element `≡ 1 (mod 3)` is a product
of primes `≡ 1 (mod 3)` (`TauCeti.IsOneModThree.induction_on_prime`).

## Main results

* `Ideal.gaussSum_powerResidueSymbol_three_pow_three_eq`: `g(χ, ψ) ^ 3 = p π` for the cubic residue
  symbol `χ` at a primary prime `π` of norm `p`.
* `Ideal.mul_stickelbergerPhi_three_eq_absNorm_sq`: `π Φ(π 𝓞 K) = p ^ 2`.
* `TauCeti.IsPrimaryEisenstein.cubic_reciprocity`: the law of cubic reciprocity.
* `TauCeti.IsPrimaryEisenstein.cubic_reciprocity_intCast`: cubic reciprocity between a primary
  prime and a rational integer prime to `3`.
* `TauCeti.IsOneModThree.cubic_reciprocity`: cubic reciprocity between any two elements
  `≡ 1 (mod 3)`.

## References

* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §3, Theorem 3.1 and
  its proof, Proposition 3.3 and (11).
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 9, §3,
  Theorem 1, and Chapter 14, §5.
* S. D. Adhikari, *The early reciprocity laws: from Gauss to Eisenstein*, §3, Williams' proof of
  the supplement to cubic reciprocity, for the extension to rational integers.
* N. Xu, *Reciprocity Laws*, §4, Theorem 4.6.
* A. Dunn and M. Radziwiłł, *Bias in cubic Gauss sums: Patterson's conjecture*, (1.4), for the
  law at composite moduli in the normalisation `c ≡ 1 (mod 3)`.
-/

public section

open NumberField

namespace Ideal

open TauCeti

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {P : Ideal (𝓞 K)} [P.IsMaximal]

/-- **The cube of the cubic Gauss sum.** Let `K = ℚ(ζ₃)` and let `P = π 𝓞 K` be a prime with `π`
primary. For every injective ring homomorphism `f` from `𝓞 K` to a domain `R` and every primitive
additive character `ψ` of `𝓞 K ⧸ P` with values in `R`, the Gauss sum of the cubic residue
symbol `χ = (· / P)_3`, pushed to `R` along `f`, satisfies `g(χ, ψ) ^ 3 = N P · f π`. -/
theorem gaussSum_powerResidueSymbol_three_pow_three_eq [Fintype (𝓞 K ⧸ P)] {π : 𝓞 K}
    (hπ : P = span {π}) (hπ' : IsPrimaryEisenstein π) {R : Type*} [CommRing R] [IsDomain R]
    {f : 𝓞 K →+* R} (hf : Function.Injective f) {ψ : AddChar (𝓞 K ⧸ P) R}
    (hψ : ψ.IsPrimitive) :
    gaussSum ((powerResidueSymbol P 3).ringHomComp f) ψ ^ 3 = absNorm P * f π := by
  let _ := Ideal.Quotient.field P
  have hP : (absNorm P).Coprime 3 := hπ ▸ hπ'.absNorm_span_singleton_coprime_three
  have hχ : orderOf ((powerResidueSymbol P 3).ringHomComp f) = 3 := by
    rw [MulChar.orderOf_ringHomComp hf, orderOf_powerResidueSymbol hP]
  rw [gaussSum_pow_three_eq_card_mul_jacobiSum hχ hψ, jacobiSum_ringHomComp,
    jacobiSum_powerResidueSymbol_three_eq hP hπ hπ', ← Nat.card_eq_fintype_card,
    ← absNorm_eq_natCard]

/-- **The Gauss sum power `Φ(P)` of a primary prime of `ℤ[ω]`.** If `K = ℚ(ζ₃)` and `P = π 𝓞 K`
is a prime with `π` primary, then `π Φ(P) = N P ^ 2`, where `Φ(P) = g(χ⁻¹, ψ) ^ 3` is the cube of
the Gauss sum of the inverse of the cubic residue symbol `χ = (· / P)_3`. Equivalently, `Φ(P)` is
`N P` times the conjugate of `π`. -/
theorem mul_stickelbergerPhi_three_eq_absNorm_sq {π : 𝓞 K} (hπ : P = span {π})
    (hπ' : IsPrimaryEisenstein π) :
    π * stickelbergerPhi P 3 = absNorm P ^ 2 := by
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  have hP : (absNorm P).Coprime 3 := hπ ▸ hπ'.absNorm_span_singleton_coprime_three
  -- `Φ(P) = χ⁻¹(-1) N P J(χ⁻¹, χ⁻¹)`, and `χ⁻¹(-1) = 1` since `χ⁻¹` has odd order.
  have h1 : (powerResidueSymbol P 3)⁻¹ (-1) = 1 := by
    have h3 : powerResidueSymbol P 3 ^ 3 = 1 := by
      simpa only [orderOf_powerResidueSymbol hP] using pow_orderOf_eq_one (powerResidueSymbol P 3)
    exact MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3)
      (by rw [inv_pow, h3, inv_one])
  rw [stickelbergerPhi_eq_mul_prod_jacobiSum P hP, h1, one_mul,
    (by decide : Finset.Ico 1 (3 - 1) = {1}), Finset.prod_singleton, pow_one,
    ← jacobiSum_powerResidueSymbol_three_eq hP hπ hπ', mul_left_comm,
    jacobiSum_powerResidueSymbol_mul_jacobiSum_inv hP le_rfl, sq]

end Ideal

namespace TauCeti

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- The relation `(π₁ / P₂)_3 (N P₂ / π₁)_3 = (N(π₁) / P₂)_3 ^ 2` for a primary prime `π₁` and a
maximal ideal `P₂` whose norm is prime to that of `π₁`, obtained from `π₁ Φ(π₁) = N(π₁) ^ 2` and
the residue symbol of `Φ(π₁)` at `P₂`. -/
private theorem powerResidueSymbol_mul_powerResidueSymbol_absNorm {π₁ : 𝓞 K}
    [(span {π₁}).IsMaximal] (hπ₁ : IsPrimaryEisenstein π₁) (P₂ : Ideal (𝓞 K)) [P₂.IsMaximal]
    (hP₂ : (absNorm P₂).Coprime 3) (h : (absNorm (span {π₁})).Coprime (absNorm P₂)) :
    powerResidueSymbol P₂ 3 (Ideal.Quotient.mk P₂ π₁) *
        powerResidueSymbol (span {π₁}) 3 (Ideal.Quotient.mk _ (absNorm P₂ : 𝓞 K)) =
      powerResidueSymbol P₂ 3 (Ideal.Quotient.mk P₂ (absNorm (span {π₁}) : 𝓞 K)) ^ 2 := by
  rw [← powerResidueSymbolIdeal_of_isMaximal (span {π₁}),
    ← powerResidueSymbol_stickelbergerPhi _ _ hP₂ h (by norm_num), ← map_mul, ← map_mul,
    mul_stickelbergerPhi_three_eq_absNorm_sq rfl hπ₁, map_pow, map_pow]

/-- **The law of cubic reciprocity.** Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ω]`, and let `π₁` and `π₂`
be primary primes of `𝓞 K` with different norms. Then `(π₂ / π₁)_3 = (π₁ / π₂)_3`, the cubic
residue symbols being taken at the ideals `π₁ 𝓞 K` and `π₂ 𝓞 K`. A primary element is prime to
`3`, so neither symbol is taken at the prime above `3`. -/
theorem IsPrimaryEisenstein.cubic_reciprocity {π₁ π₂ : 𝓞 K} (hπ₁ : IsPrimaryEisenstein π₁)
    (hπ₂ : IsPrimaryEisenstein π₂) (hp₁ : Prime π₁) (hp₂ : Prime π₂)
    (hN : Algebra.norm ℤ π₁ ≠ Algebra.norm ℤ π₂) :
    powerResidueSymbolIdeal (span {π₁}) 3 (Ideal.Quotient.mk _ π₂) =
      powerResidueSymbolIdeal (span {π₂}) 3 (Ideal.Quotient.mk _ π₁) := by
  have hmax {π : 𝓞 K} (hp : Prime π) : (span {π}).IsMaximal :=
    ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simpa using hp.ne_zero)
  have := hmax hp₁
  have := hmax hp₂
  -- The norms of `π₁` and `π₂` are nonnegative, so their ideal norms differ and are coprime.
  have h₁₂ : (absNorm (span {π₁})).Coprime (absNorm (span {π₂})) := by
    refine NumberField.coprime_absNorm_of_absNorm_ne (IsCyclotomicExtension.finrank (n := 3) K
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))) fun h ↦ hN ?_
    rw [absNorm_span_singleton, absNorm_span_singleton] at h
    have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
    rw [← Int.natAbs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex π₁),
      ← Int.natAbs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex π₂), h]
  have hc₁ := hπ₁.absNorm_span_singleton_coprime_three
  have hc₂ := hπ₂.absNorm_span_singleton_coprime_three
  -- With `x = (π₂ / π₁)_3`, `y = (π₁ / π₂)_3`, `a = (N(π₁) / π₂)_3` and `b = (N(π₂) / π₁)_3`, the
  -- two relations read `y b = a ^ 2` and `x a = b ^ 2`, while `a ^ 3 = b ^ 3 = 1`.
  have hy := powerResidueSymbol_mul_powerResidueSymbol_absNorm hπ₁ _ hc₂ h₁₂
  have hx := powerResidueSymbol_mul_powerResidueSymbol_absNorm hπ₂ _ hc₁ h₁₂.symm
  have ha := powerResidueSymbol_pow_eq_one (n := 3) (x := Ideal.Quotient.mk (span {π₂})
    (absNorm (span {π₁}) : 𝓞 K)) (by
      rw [Ne, Quotient.eq_zero_iff_mem]
      exact natCast_notMem_of_coprime_absNorm IsPrime.ne_top' h₁₂)
  have hb := powerResidueSymbol_pow_eq_one (n := 3) (x := Ideal.Quotient.mk (span {π₁})
    (absNorm (span {π₂}) : 𝓞 K)) (by
      rw [Ne, Quotient.eq_zero_iff_mem]
      exact natCast_notMem_of_coprime_absNorm IsPrime.ne_top' h₁₂.symm)
  rw [powerResidueSymbolIdeal_of_isMaximal, powerResidueSymbolIdeal_of_isMaximal]
  set x := powerResidueSymbol (span {π₁}) 3 (Ideal.Quotient.mk _ π₂)
  set y := powerResidueSymbol (span {π₂}) 3 (Ideal.Quotient.mk _ π₁)
  set a := powerResidueSymbol (span {π₂}) 3 (Ideal.Quotient.mk _ (absNorm (span {π₁}) : 𝓞 K))
  set b := powerResidueSymbol (span {π₁}) 3 (Ideal.Quotient.mk _ (absNorm (span {π₂}) : 𝓞 K))
  linear_combination y * hb - b ^ 2 * hy - x * ha + a ^ 2 * hx

/-- Cubic reciprocity between a prime `π` and a primary unit `γ` of `𝓞 K`: both symbols are
trivial, since `γ = -1`. -/
private theorem cubic_reciprocity_of_isUnit {π γ : 𝓞 K} (hγ : IsPrimaryEisenstein γ)
    (hu : IsUnit γ) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ γ) =
      powerResidueSymbolIdeal (span {γ}) 3 (Ideal.Quotient.mk _ π) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  -- A primary unit is `-1`, since `1` has a unique primary multiple by a unit.
  have h1 : ¬ hζ.toInteger - 1 ∣ 1 := fun h ↦
    hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one h)
  have hγ' : γ = -1 := by
    have := (hζ.existsUnique_isPrimaryEisenstein_unit_mul h1).unique
      (y₁ := hu.unit) (y₂ := -1) (by simpa using hγ) (by simp)
    simpa using congrArg Units.val this
  -- Both symbols are trivial: `(-1 / π)_3 = 1` and `γ 𝓞 K` is the unit ideal.
  rw [span_singleton_eq_top.mpr hu, powerResidueSymbolIdeal_top, hγ']
  simp [powerResidueSymbolIdeal_neg (show Odd 3 by decide)]

/-- The norm of a divisor `ρ` of a rational integer `A` divides `A ^ 2`. -/
private theorem norm_dvd_sq_of_dvd_intCast {A : ℤ} {ρ : 𝓞 K} (h : ρ ∣ (A : 𝓞 K)) :
    Algebra.norm ℤ ρ ∣ A ^ 2 := by
  have h' := map_dvd (Algebra.norm ℤ) h
  rwa [← eq_intCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
    finrank_ringOfIntegers_three] at h'

/-- Splitting off a prime factor: a primary element `ρ * β * u` of `𝓞 K` dividing a rational
integer `A` prime to `3` and to the primary prime `π`. If cubic reciprocity between `π` and the
primary associates of `β` dividing `A` holds, it holds between `π` and `ρ * β * u`. -/
private theorem cubic_reciprocity_mul_step {π : 𝓞 K} (hπ : IsPrimaryEisenstein π)
    (hp : Prime π) {A : ℤ} (hA : ¬ (3 : ℤ) ∣ A) (hπA : ¬ π ∣ (A : 𝓞 K)) {ρ β : 𝓞 K}
    {u : (𝓞 K)ˣ} (hρ : Prime ρ)
    (ih : ∀ γ : 𝓞 K, Associated β γ → IsPrimaryEisenstein γ → γ ∣ (A : 𝓞 K) →
      powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ γ) =
        powerResidueSymbolIdeal (span {γ}) 3 (Ideal.Quotient.mk _ π))
    (hγ : IsPrimaryEisenstein (ρ * β * u)) (hγA : ρ * β * u ∣ (A : 𝓞 K)) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (ρ * β * u)) =
      powerResidueSymbolIdeal (span {ρ * β * u}) 3 (Ideal.Quotient.mk _ π) := by
  -- Replace `ρ` by its primary associate `ρ'`, and write `γ = -(ρ' δ)` with `δ` primary.
  have hρ3 : Algebra.norm ℤ ρ ≠ 3 := fun h ↦ hA <| Int.prime_three.dvd_of_dvd_pow <|
    h ▸ norm_dvd_sq_of_dvd_intCast ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hγA))
  obtain ⟨ρ', ⟨⟨w, rfl⟩, hρ'⟩, -⟩ := hρ.existsUnique_associated_isPrimaryEisenstein hρ3
  set δ : 𝓞 K := ((-(w⁻¹ * u) : (𝓞 K)ˣ) : 𝓞 K) * β with hδ
  have hγδ : ρ * β * u = -(ρ * w * δ) := by
    simp only [hδ, Units.val_neg, Units.val_mul]
    linear_combination (ρ * β * u) * (Units.mul_inv w).symm
  rw [hγδ] at hγ hγA ⊢
  have hδ' : IsPrimaryEisenstein δ := by
    have h := hρ'.three_dvd_sub_one_of_mul (w := -δ) (by simpa [mul_comm] using hγ)
    rw [isPrimaryEisenstein_iff, show δ - 2 = -(-δ - 1) - 3 by ring]
    exact (dvd_neg.mpr h).sub dvd_rfl
  have hρ'p : Prime (ρ * w) := Associated.prime ⟨w, rfl⟩ hρ
  rw [neg_dvd] at hγA
  have hδA : δ ∣ (A : 𝓞 K) := (dvd_mul_left δ _).trans hγA
  have hρ'A : ρ * w ∣ (A : 𝓞 K) := (dvd_mul_right _ δ).trans hγA
  -- `ρ'` and `π` have different norms, since otherwise `π ∣ N(π) = N(ρ') ∣ A ^ 2`.
  have hN : Algebra.norm ℤ π ≠ Algebra.norm ℤ (ρ * w) := fun h ↦ hπA <|
    hp.dvd_of_dvd_pow (n := 2) <| (NumberField.RingOfIntegers.dvd_natAbs_norm π).trans <| by
      rw [← Int.cast_natCast, ← Int.cast_pow]
      exact Int.cast_dvd_cast _ _ (Int.natAbs_dvd.mpr (h ▸ norm_dvd_sq_of_dvd_intCast hρ'A))
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_dvd_iff, Int.cast_eq_zero] at hγA
    exact hA (hγA ▸ dvd_zero 3)
  -- Reciprocity for the prime `ρ'`, and the induction hypothesis for `δ`.
  have hrec := hπ.cubic_reciprocity hρ' hp hρ'p hN
  have hih := ih δ ⟨-(w⁻¹ * u), by rw [hδ, mul_comm]⟩ hδ' hδA
  -- The symbol at `γ 𝓞 K = ρ' 𝓞 K * δ 𝓞 K` is the product of the symbols at the factors.
  have hmul : powerResidueSymbolIdeal (span {-(ρ * w * δ)}) 3 (Ideal.Quotient.mk _ π) =
      powerResidueSymbolIdeal (span {ρ * w}) 3 (Ideal.Quotient.mk _ π) *
        powerResidueSymbolIdeal (span {δ}) 3 (Ideal.Quotient.mk _ π) := by
    rw [span_singleton_neg, ← span_singleton_mul_span_singleton]
    exact powerResidueSymbolIdeal_mul_right (by simpa using hρ'p.ne_zero) (by simpa using hδ0) _
  rw [hmul, ← hrec, ← hih]
  simp [powerResidueSymbolIdeal_neg (show Odd 3 by decide)]

/-- Cubic reciprocity between a primary prime `π` and a primary divisor `γ` of a rational integer
`A` prime to `3` and to `π`: `(γ / π)_3 = (π / γ)_3`. -/
private theorem cubic_reciprocity_of_dvd_intCast {π : 𝓞 K} (hπ : IsPrimaryEisenstein π)
    (hp : Prime π) {A : ℤ} (hA : ¬ (3 : ℤ) ∣ A) (hπA : ¬ π ∣ (A : 𝓞 K)) {γ : 𝓞 K}
    (hγ : IsPrimaryEisenstein γ) (hγA : γ ∣ (A : 𝓞 K)) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ γ) =
      powerResidueSymbolIdeal (span {γ}) 3 (Ideal.Quotient.mk _ π) := by
  have := IsCyclotomicExtension.Rat.three_pid K
  -- Induct on a factorisation of an associate `β` of `γ` into primes.
  suffices ∀ β γ : 𝓞 K, Associated β γ → IsPrimaryEisenstein γ → γ ∣ (A : 𝓞 K) →
      powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ γ) =
        powerResidueSymbolIdeal (span {γ}) 3 (Ideal.Quotient.mk _ π) from
    this γ γ (Associated.refl γ) hγ hγA
  intro β
  induction β using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro γ hβγ _ hγA
    rw [hβγ.eq_zero_iff.mp rfl, zero_dvd_iff, Int.cast_eq_zero] at hγA
    exact absurd (hγA ▸ dvd_zero 3) hA
  | h₂ β hβ => exact fun γ hβγ hγ _ ↦ cubic_reciprocity_of_isUnit hγ (hβγ.isUnit hβ)
  | h₃ β ρ _ hρ ih =>
    intro γ hβγ hγ hγA
    obtain ⟨u, rfl⟩ := hβγ
    exact cubic_reciprocity_mul_step hπ hp hA hπA hρ ih hγ hγA

/-- **Cubic reciprocity between a primary prime and a rational integer.** Let `K = ℚ(ζ₃)`, so that
`𝓞 K = ℤ[ω]`, let `π` be a primary prime of `𝓞 K` and let `A` be a rational integer prime to `3`.
Then `(A / π)_3 = (π / A)_3`, the cubic residue symbols being taken at the ideals `π 𝓞 K` and
`A 𝓞 K`. The integer `A` may be negative or composite; if it is not prime to `π`, both sides
vanish. -/
theorem IsPrimaryEisenstein.cubic_reciprocity_intCast {π : 𝓞 K} (hπ : IsPrimaryEisenstein π)
    (hp : Prime π) {A : ℤ} (hA : ¬ (3 : ℤ) ∣ A) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (A : 𝓞 K)) =
      powerResidueSymbolIdeal (span {(A : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) := by
  by_cases hπA : π ∣ (A : 𝓞 K)
  · -- Both residue classes are nonunits.
    have h : ¬IsCoprime (span {π}) (span {(A : 𝓞 K)}) := by
      rw [isCoprime_iff_sup_eq, sup_eq_left.mpr (span_singleton_le_span_singleton.mpr hπA)]
      exact ((span_singleton_prime hp.ne_zero).mpr hp).ne_top
    rw [powerResidueSymbolIdeal_mk_eq_zero_iff.mpr (mt IsCoprime.symm h),
      powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h]
  -- One of `A` and `-A` is primary, and both have the same symbols.
  rcases (by unfold Int.ModEq; omega : A ≡ 2 [ZMOD 3] ∨ -A ≡ 2 [ZMOD 3]) with h | h
  · exact cubic_reciprocity_of_dvd_intCast hπ hp hA hπA
      (isPrimaryEisenstein_intCast_iff.mpr h) dvd_rfl
  · have h' := cubic_reciprocity_of_dvd_intCast hπ hp hA hπA (γ := ((-A : ℤ) : 𝓞 K))
      (isPrimaryEisenstein_intCast_iff.mpr h) (by simp)
    rwa [Int.cast_neg, span_singleton_neg, map_neg, powerResidueSymbolIdeal_neg (by decide)] at h'

/-! ### Cubic reciprocity at composite moduli

Let `τ` be complex conjugation, the automorphism of `𝓞 K` with `τ ω = ω ^ 2`. Since a prime of
`ℤ[ω]` divides its norm `π τ π`, two primes `≡ 1 (mod 3)` of the same norm are equal or
conjugate, and in the second case the symbols `(τ π / π)_3` and `(π / τ π)_3` are both `1`. Both
sides of the reciprocity law being multiplicative, it extends from primes to all elements
`≡ 1 (mod 3)`. -/

section Composite

variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {τ : 𝓞 K ≃+* 𝓞 K}

/-- An automorphism `τ` of `𝓞 K` with `τ ω = ω ^ 2` is an involution. -/
private theorem conj_conj (hτ : τ hζ.toInteger = hζ.toInteger ^ 2) (x : 𝓞 K) : τ (τ x) = x := by
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  simp only [map_add, map_mul, map_intCast, map_pow, hτ]
  linear_combination (b : 𝓞 K) * hζ.toInteger * hζ.toInteger_cube_eq_one

/-- For an automorphism `τ` of `𝓞 K` with `τ ω = ω ^ 2`, the norm of `x` is `x τ x`. -/
private theorem absNorm_span_singleton_eq_mul_conj (hτ : τ hζ.toInteger = hζ.toInteger ^ 2)
    (x : 𝓞 K) : (absNorm (span {x}) : 𝓞 K) = x * τ x := by
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) K (by norm_num)
  rw [absNorm_span_singleton, Nat.cast_natAbs,
    abs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex x)]
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  have hω := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  rw [IsUnit.unit_spec] at hω
  rw [hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  simp only [map_add, map_mul, map_intCast, hτ]
  push_cast
  linear_combination (-(a : 𝓞 K) * b) * hω - (b : 𝓞 K) ^ 2 * hζ.toInteger_cube_eq_one

/-- For an automorphism `τ` of `𝓞 K` with `τ ω = ω ^ 2` and `x ≡ 1 (mod 3)`, the trace `x + τ x`
is a rational integer prime to `3`. -/
private theorem exists_intCast_eq_add_conj (hτ : τ hζ.toInteger = hζ.toInteger ^ 2) {x : 𝓞 K}
    (hx : IsOneModThree x) : ∃ t : ℤ, ¬ (3 : ℤ) ∣ t ∧ (t : 𝓞 K) = x + τ x := by
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  obtain ⟨ha, hb⟩ := hζ.isOneModThree_add_mul_iff.mp hx
  refine ⟨2 * a - b, fun h ↦ ?_, ?_⟩
  · simp only [Int.ModEq] at ha hb
    omega
  · have hω := IsCyclotomicExtension.Rat.Three.eta_sq hζ
    rw [IsUnit.unit_spec] at hω
    simp only [map_add, map_mul, map_intCast, hτ]
    push_cast
    linear_combination (-(b : 𝓞 K)) * hω

/-- **Cubic reciprocity between conjugate primes.** Let `τ` be an automorphism of `𝓞 K` with
`τ ω = ω ^ 2` and `π ≡ 1 (mod 3)` a prime not dividing `τ π`. Then `(τ π / π)_3 = 1`. -/
private theorem powerResidueSymbolIdeal_conj_eq_one (hτ : τ hζ.toInteger = hζ.toInteger ^ 2)
    {π : 𝓞 K} (hπ : IsOneModThree π) (hp : Prime π) (hπτ : ¬ π ∣ τ π) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (τ π)) = 1 := by
  have := IsCyclotomicExtension.Rat.three_pid K
  -- The trace `t = π + τ π` is a rational integer prime to `3`.
  obtain ⟨t, ht3, ht⟩ := exists_intCast_eq_add_conj hζ hτ hπ
  -- Since `τ π ≡ t (mod π)`, reciprocity against `t` for the prime `-π` gives
  -- `(τ π / π)_3 = (π / t)_3`.
  have h₁ : powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (τ π)) =
      powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) := by
    have h := (isPrimaryEisenstein_neg_iff.mpr hπ).cubic_reciprocity_intCast hp.neg ht3
    rw [span_singleton_neg, map_neg, powerResidueSymbolIdeal_neg (by decide)] at h
    rw [← h]
    congr 1
    rw [Ideal.Quotient.eq, ht, mem_span_singleton]
    exact ⟨-1, by ring⟩
  -- Since `π ≡ -τ π (mod t)`, `(π / t)_3 = (τ π / t)_3`, the conjugate of `(π / t)_3`.
  have h₂ : powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) =
      powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ (τ π)) := by
    rw [← powerResidueSymbolIdeal_neg (n := 3) (by decide) (Ideal.Quotient.mk _ (τ π)), ← map_neg]
    congr 1
    rw [Ideal.Quotient.eq, ht, mem_span_singleton]
    exact ⟨1, by ring⟩
  have hfix : τ (powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π)) =
      powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) := by
    rw [map_powerResidueSymbolIdeal, map_span, Set.image_singleton, map_intCast, h₂]
  -- A cube root of unity fixed by `τ` is `1`, since `τ` squares the cube roots of unity.
  have hne : powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ (τ π)) ≠ 0 := by
    rw [Ne, powerResidueSymbolIdeal_mk_eq_zero_iff, not_not, isCoprime_span_singleton_iff]
    exact (hp.irreducible.coprime_iff_not_dvd.mpr hπτ).symm
  rcases powerResidueSymbolIdeal_eq_zero_or_pow_eq_one (n := 3) _
    (Ideal.Quotient.mk (span {π}) (τ π)) with h0 | h3
  · exact absurd h0 hne
  rw [h₁] at h3 hne ⊢
  obtain ⟨i, -, hi⟩ := hζ.toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one h3
  have hsq : τ (powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π)) =
      powerResidueSymbolIdeal (span {(t : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) ^ 2 := by
    rw [← hi, map_pow, hτ, ← pow_mul, ← pow_mul, mul_comm]
  rw [hfix, sq] at hsq
  exact (mul_eq_left₀ hne).mp hsq.symm

/-- **Cubic reciprocity for primes `≡ 1 (mod 3)`**, including two primes of the same norm. -/
private theorem cubic_reciprocity_of_prime (hτ : τ hζ.toInteger = hζ.toInteger ^ 2)
    {π₁ π₂ : 𝓞 K} (hπ₁ : IsOneModThree π₁) (hπ₂ : IsOneModThree π₂) (hp₁ : Prime π₁)
    (hp₂ : Prime π₂) :
    powerResidueSymbolIdeal (span {π₁}) 3 (Ideal.Quotient.mk _ π₂) =
      powerResidueSymbolIdeal (span {π₂}) 3 (Ideal.Quotient.mk _ π₁) := by
  have := IsCyclotomicExtension.Rat.three_pid K
  by_cases hdvd : π₂ ∣ π₁
  · -- Both residue classes are nonunits.
    have h : ¬IsCoprime (span {π₂}) (span {π₁}) := by
      rwa [isCoprime_span_singleton_iff, hp₂.irreducible.coprime_iff_not_dvd, not_not]
    rw [powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h,
      powerResidueSymbolIdeal_mk_eq_zero_iff.mpr (mt IsCoprime.symm h)]
  by_cases hN : absNorm (span {π₁}) = absNorm (span {π₂})
  · -- `π₂` divides `N(π₂) = N(π₁) = π₁ τ π₁` but not `π₁`, so `π₂ = τ π₁`.
    have hd : π₂ ∣ π₁ * τ π₁ := by
      rw [← absNorm_span_singleton_eq_mul_conj hζ hτ, hN,
        absNorm_span_singleton_eq_mul_conj hζ hτ]
      exact dvd_mul_right _ _
    have hpτ : Prime (τ π₁) := (MulEquiv.prime_iff τ).mpr hp₁
    obtain ⟨u, hu⟩ := hp₂.associated_of_dvd hpτ ((hp₂.dvd_or_dvd hd).resolve_left hdvd)
    have hu1 : u = 1 := by
      rw [← isOneModThree_unit_iff, ← hπ₂.mul_left_iff, hu]
      exact hπ₁.map (τ : 𝓞 K →+* 𝓞 K)
    rw [hu1, Units.val_one, mul_one] at hu
    subst hu
    have h1 := powerResidueSymbolIdeal_conj_eq_one hζ hτ hπ₁ hp₁
      fun h ↦ hdvd (hp₁.associated_of_dvd hpτ h).symm.dvd
    -- `(π₁ / τ π₁)_3` is the conjugate of `(τ π₁ / π₁)_3`.
    have h2 := map_powerResidueSymbolIdeal (n := 3) (span {π₁}) τ (τ π₁)
    rw [h1, map_one, map_span, Set.image_singleton, RingHom.coe_coe, conj_conj hζ hτ] at h2
    rw [h1, h2]
  · -- Different norms: the law for the primary primes `-π₁` and `-π₂`.
    have hN' : Algebra.norm ℤ (-π₁) ≠ Algebra.norm ℤ (-π₂) := fun h ↦ hN <| by
      rw [← span_singleton_neg π₁, ← span_singleton_neg π₂, absNorm_span_singleton,
        absNorm_span_singleton, h]
    have h := (isPrimaryEisenstein_neg_iff.mpr hπ₁).cubic_reciprocity
      (isPrimaryEisenstein_neg_iff.mpr hπ₂) hp₁.neg hp₂.neg hN'
    rwa [span_singleton_neg, span_singleton_neg, map_neg (Ideal.Quotient.mk _) π₂,
      map_neg (Ideal.Quotient.mk _) π₁, powerResidueSymbolIdeal_neg (n := 3) (by decide),
      powerResidueSymbolIdeal_neg (n := 3) (by decide)] at h

/-- Both sides of the reciprocity law are multiplicative in `b`. -/
private theorem cubic_reciprocity_mul {a b₁ b₂ : 𝓞 K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : powerResidueSymbolIdeal (span {a}) 3 (Ideal.Quotient.mk _ b₁) =
      powerResidueSymbolIdeal (span {b₁}) 3 (Ideal.Quotient.mk _ a))
    (h₂ : powerResidueSymbolIdeal (span {a}) 3 (Ideal.Quotient.mk _ b₂) =
      powerResidueSymbolIdeal (span {b₂}) 3 (Ideal.Quotient.mk _ a)) :
    powerResidueSymbolIdeal (span {a}) 3 (Ideal.Quotient.mk _ (b₁ * b₂)) =
      powerResidueSymbolIdeal (span {b₁ * b₂}) 3 (Ideal.Quotient.mk _ a) := by
  rw [map_mul, map_mul, h₁, h₂, ← span_singleton_mul_span_singleton,
    powerResidueSymbolIdeal_mul_right (span_singleton_eq_bot.not.mpr hb₁)
      (span_singleton_eq_bot.not.mpr hb₂)]

/-- **Cubic reciprocity at composite moduli.** Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ω]`, and let `a`
and `b` be elements of `𝓞 K` congruent to `1` modulo `3`. Then `(b / a)_3 = (a / b)_3`, the cubic
residue symbols being taken at the ideals `a 𝓞 K` and `b 𝓞 K`. Neither element needs to be prime,
and if they are not coprime, both symbols vanish. -/
theorem IsOneModThree.cubic_reciprocity {a b : 𝓞 K} (ha : IsOneModThree a)
    (hb : IsOneModThree b) :
    powerResidueSymbolIdeal (span {a}) 3 (Ideal.Quotient.mk _ b) =
      powerResidueSymbolIdeal (span {b}) 3 (Ideal.Quotient.mk _ a) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  -- Complex conjugation, the automorphism of `𝓞 K` with `τ ω = ω ^ 2`.
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod 3 K).symm (-1)
  let τ := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ
  have hτ : τ hζ.toInteger = hζ.toInteger ^ 2 := by
    have h := IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq 3 K σ
      hζ.toInteger_cube_eq_one
    rw [MulEquiv.apply_symm_apply] at h
    -- `τ x` is `σ • x`, and the representative of `-1` in `ZMod 3` is `2`, both by definition.
    exact h
  -- The law holds when one of the two elements is `1`.
  have hone (c : 𝓞 K) : powerResidueSymbolIdeal (span {c}) 3 (Ideal.Quotient.mk _ 1) =
      powerResidueSymbolIdeal (span {1}) 3 (Ideal.Quotient.mk _ c) := by
    rw [map_one, MulChar.map_one, span_singleton_one, powerResidueSymbolIdeal_top]
  -- First for a prime `a`, by induction on `b`; then for every `a`, by induction on `a`.
  have hprime {π : 𝓞 K} (hπ : IsOneModThree π) (hp : Prime π) :
      powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ b) =
        powerResidueSymbolIdeal (span {b}) 3 (Ideal.Quotient.mk _ π) := by
    induction hb using IsOneModThree.induction_on_prime with
    | one => exact hone π
    | mul ρ y hpρ hρ hy ih =>
      exact cubic_reciprocity_mul hρ.ne_zero hy.ne_zero
        (cubic_reciprocity_of_prime hζ hτ hπ hρ hp hpρ) ih
  induction ha using IsOneModThree.induction_on_prime with
  | one => exact (hone b).symm
  | mul π y hp hπ hy ih => exact (cubic_reciprocity_mul hπ.ne_zero hy.ne_zero
      (hprime hπ hp).symm ih.symm).symm

end Composite

end TauCeti

section Examples

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/- For the primary prime `π = -1 - 3ω` of norm `7`, the cube of the cubic Gauss sum is `7 π`. -/
example {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {P : Ideal (𝓞 K)} [P.IsMaximal] [Fintype (𝓞 K ⧸ P)]
    (hP : P = span {((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger}) {R : Type*} [CommRing R]
    [IsDomain R] {f : 𝓞 K →+* R} (hf : Function.Injective f) {ψ : AddChar (𝓞 K ⧸ P) R}
    (hψ : ψ.IsPrimitive) :
    gaussSum ((powerResidueSymbol P 3).ringHomComp f) ψ ^ 3 =
      7 * f (((-1 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger) := by
  rw [gaussSum_powerResidueSymbol_three_pow_three_eq hP
    (by rw [hζ.isPrimaryEisenstein_add_mul_iff]; decide) hf hψ, hP, absNorm_span_singleton,
    hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
  norm_num

/- Cubic reciprocity against the negative composite integer `-10 = -2 · 5`: the symbol at
`-10 𝓞 K = 10 𝓞 K` is read at the product of the inert primes `2` and `5`. -/
example {π : 𝓞 K} (hπ : TauCeti.IsPrimaryEisenstein π) (hp : Prime π) :
    powerResidueSymbolIdeal (span {π}) 3 (Ideal.Quotient.mk _ ((-10 : ℤ) : 𝓞 K)) =
      powerResidueSymbolIdeal (span {((10 : ℤ) : 𝓞 K)}) 3 (Ideal.Quotient.mk _ π) := by
  rw [hπ.cubic_reciprocity_intCast hp (by decide), Int.cast_neg, span_singleton_neg]

/- Cubic reciprocity between the conjugate primes `-2 + 3ω` and `-5 - 3ω` of norm `19`, both
`≡ 1 (mod 3)`: a pair of primes of the same norm. -/
example {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    powerResidueSymbolIdeal (span {((-2 : ℤ) : 𝓞 K) + (3 : ℤ) * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ (((-5 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger)) =
      powerResidueSymbolIdeal (span {((-5 : ℤ) : 𝓞 K) + (-3 : ℤ) * hζ.toInteger}) 3
        (Ideal.Quotient.mk _ (((-2 : ℤ) : 𝓞 K) + (3 : ℤ) * hζ.toInteger)) :=
  TauCeti.IsOneModThree.cubic_reciprocity (by rw [hζ.isOneModThree_add_mul_iff]; decide)
    (by rw [hζ.isOneModThree_add_mul_iff]; decide)

/- Cubic reciprocity between the composite `7 = (1 + 3ω)(-2 - 3ω)` and the inert prime `-2`. -/
example : powerResidueSymbolIdeal (span {(7 : 𝓞 K)}) 3 (Ideal.Quotient.mk _ (-2)) =
    powerResidueSymbolIdeal (span {(-2 : 𝓞 K)}) 3 (Ideal.Quotient.mk _ 7) :=
  TauCeti.IsOneModThree.cubic_reciprocity (TauCeti.isOneModThree_ofNat_iff.mpr (by decide))
    (TauCeti.isOneModThree_neg_iff.mpr (TauCeti.isPrimaryEisenstein_ofNat_iff.mpr (by decide)))

end Examples
