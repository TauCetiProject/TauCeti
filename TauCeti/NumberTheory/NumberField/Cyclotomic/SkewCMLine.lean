/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.CMField.SkewCMLine
public import TauCeti.NumberTheory.NumberField.CMType.Cyclotomic
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription
import TauCeti.NumberTheory.NumberField.Cyclotomic.Different
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification

/-!
# Skew CM lines of prime-power cyclotomic fields

Let `K` be a cyclotomic field of prime-power level `p ^ (k + 1)` with a primitive root `ζ`. For
any `η` with `η ^ 2 = ζ ^ p ^ k`, the element `δ = (η - η⁻¹) / p ^ (k + 1)` generates the inverse
different (`IsPrimitiveRoot.dual_one_eq_spanSingleton_sub_inv_div`). Since `η` is a root of
unity, complex conjugation inverts it, so `δ` is purely imaginary and `(𝓞 K, δ)` is a skew CM line
(`IsPrimitiveRoot.isSkewCMLine_one`). In `ℚ(i)`, with `ζ = η = i`, this is the line `(ℤ[i], i/2)`.
Such an `η` is `ζ ^ (p ^ k * (p + 1) / 2)` unless `p ^ (k + 1) = 2`, in which case `K = ℚ` is not
CM. So the ring of integers of every CM cyclotomic field of prime-power level carries a skew CM
line (`IsCyclotomicExtension.Rat.exists_isSkewCMLine_one`). These are the initial lines in the
proof of Feng–Galatius–Venkatesh, Proposition 4.7.

For odd `p`, the integer `ζ - ζ⁻¹` is purely imaginary of prime norm
(`IsPrimitiveRoot.exists_coe_eq_sub_inv_and_prime_norm`), so the prime of the maximal real
subfield above `p` ramifies and hermitian lines of every signature exist
(`exists_sign_eq_and_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one`).
Tensoring the lines `(𝓞 K, δ)` and `(L (conj L)⁻¹, δ)` with such a line `(X, t)` and with its
inverse `(X⁻¹, t⁻¹)` gives skew CM lines of any prescribed CM type `Φ` whose ideals multiply to
`L (conj L)⁻¹` (`IsCyclotomicExtension.Rat.exists_isSkewCMLine_pair_mul_eq`). This is
Feng–Galatius–Venkatesh, Proposition 4.7, with the hermitian line of their Lemma 4.8 replaced by
one that need not be prime.

## Main results

* `IsPrimitiveRoot.isSkewCMLine_one`: `(𝓞 K, (η - η⁻¹) / p ^ (k + 1))` is a skew CM line when
  `η ^ 2 = ζ ^ p ^ k`.
* `IsCyclotomicExtension.Rat.exists_isSkewCMLine_one`: `𝓞 K` carries a skew CM line.
* `IsCyclotomicExtension.Rat.exists_isSkewCMLine_pair_mul_eq`: for odd `p`, two skew CM lines of
  any prescribed CM type with ideal product `L (conj L)⁻¹`.
* `IsCyclotomicExtension.Rat.exists_isSkewCMLine_isUnit_cyclotomicPowerSum`: for odd `p`,
  a skew CM line with unit coefficient in the Hodge character formula for a given odd power.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), Proposition 4.7 and §5.1.
-/

public section

open NumberField NumberField.IsCMField TauCeti.NumberField.IsCMField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

namespace IsPrimitiveRoot

variable {p k : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}

/-- In a CM cyclotomic field of prime-power level `p ^ (k + 1)` with primitive root `ζ`, if
`η ^ 2 = ζ ^ p ^ k`, then `(𝓞 K, (η - η⁻¹) / p ^ (k + 1))` is a skew CM line, whose scalar
generates the inverse different and is purely imaginary. -/
theorem isSkewCMLine_one (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {η : K}
    (hη : η ^ 2 = ζ ^ p ^ k) :
    IsSkewCMLine {τ : K →+* ℂ | 0 < (τ ((η - η⁻¹) / p ^ (k + 1))).im} 1
      ((η - η⁻¹) / p ^ (k + 1)) := by
  refine TauCeti.NumberField.IsCMField.isSkewCMLine_one ?_
    (hζ.dual_one_eq_spanSingleton_sub_inv_div hη).symm
  have hconj : complexConj K η = η⁻¹ :=
    complexConj_eq_inv_of_pow_eq_one (n := 2 * p)
      (Nat.mul_ne_zero two_ne_zero (Fact.out : p.Prime).ne_zero)
      (by rw [pow_mul, hη, ← pow_mul, ← pow_succ, hζ.pow_eq_one])
  rw [map_div₀, map_sub, map_inv₀, hconj, inv_inv, map_pow, map_natCast]
  ring

end IsPrimitiveRoot

/-- In a CM cyclotomic field of prime-power level, the ring of integers carries a skew CM line:
the inverse different has a purely imaginary generator. -/
theorem IsCyclotomicExtension.Rat.exists_isSkewCMLine_one (p k : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] :
    ∃ δ : K, IsSkewCMLine {τ : K →+* ℂ | 0 < (τ δ).im} 1 δ := by
  have hζ := zeta_spec (p ^ (k + 1)) ℚ K
  -- `η = ζ ^ (p ^ k * (p + 1) / 2)` satisfies `η ^ 2 = ζ ^ p ^ k` once `2 ∣ p ^ k * (p + 1)`, which
  -- fails only for `p ^ (k + 1) = 2`, where `K` has degree `1` and so is not CM.
  have h2 : 2 ∣ p ^ k * (p + 1) := by
    obtain rfl | hodd := (Fact.out : p.Prime).eq_two_or_odd'
    · obtain _ | k := k
      · have h := IsTotallyComplex.finrank K
        rw [finrank (2 ^ (0 + 1)) K] at h
        norm_num at h
        omega
      · exact (dvd_pow_self 2 k.succ_ne_zero).mul_right _
    · exact hodd.add_one.two_dvd.mul_left _
  refine ⟨_, hζ.isSkewCMLine_one (η := zeta (p ^ (k + 1)) ℚ K ^ (p ^ k * (p + 1) / 2)) ?_⟩
  rw [← pow_mul, Nat.div_mul_cancel h2, mul_add_one, ← pow_succ, pow_add, hζ.pow_eq_one, one_mul]

/-- **Skew CM lines of every type with prescribed ideal-class product.** Let `K` be a cyclotomic
field of odd prime-power level. For every CM type `Φ` of `K` and every nonzero fractional ideal
`L`, there are skew CM lines `(B₁, δ₁)` and `(B₂, δ₂)`, both of type `Φ`, with
`B₁ B₂ = L (conj L)⁻¹`; in particular their ideal classes multiply to `[L] [conj L]⁻¹`.
See Feng–Galatius–Venkatesh, Proposition 4.7. -/
theorem IsCyclotomicExtension.Rat.exists_isSkewCMLine_pair_mul_eq (p k : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] (Φ : TauCeti.CMType K)
    {L : FractionalIdeal (𝓞 K)⁰ K} (hL : L ≠ 0) :
    ∃ (B₁ B₂ : FractionalIdeal (𝓞 K)⁰ K) (δ₁ δ₂ : K),
      IsSkewCMLine (Φ : Set (K →+* ℂ)) B₁ δ₁ ∧ IsSkewCMLine (Φ : Set (K →+* ℂ)) B₂ δ₂ ∧
        B₁ * B₂ = L * (conjugateFractionalIdeal K L)⁻¹ := by
  -- Start from `(𝓞 K, δ)` and `(L (conj L)⁻¹, δ)`, of a common type `Φ₀`, and tensor them with a
  -- hermitian line `(X, t)` changing `Φ₀` into `Φ` and with its inverse `(X⁻¹, t⁻¹)`.
  obtain ⟨δ, h₁⟩ := exists_isSkewCMLine_one (K := K) p k
  have h₂ := h₁.mul_mul_inv_conjugateFractionalIdeal hL
  obtain ⟨x, hx, hxp⟩ := (zeta_spec (p ^ (k + 1)) ℚ K).exists_coe_eq_sub_inv_and_prime_norm hp
  have hxc : complexConj K (x : K) = -x := by
    have hconj := complexConj_eq_inv_of_pow_eq_one (K := K) (NeZero.ne (p ^ (k + 1)))
      (zeta_spec (p ^ (k + 1)) ℚ K).pow_eq_one
    rw [hx, map_sub, map_inv₀, hconj, inv_inv, neg_sub]
  obtain ⟨t, X, ht, hX, hpos⟩ :=
    exists_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one_and_re_pos_iff hxc hxp
      h₁.toCMType Φ
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hX
  have hX0 : X ≠ 0 := by
    rintro rfl
    simp at hX
  have hXinv : FractionalIdeal.spanSingleton (𝓞 K)⁰ t⁻¹ * X⁻¹ *
      conjugateFractionalIdeal K X⁻¹ = 1 := by
    rw [← FractionalIdeal.spanSingleton_inv, map_inv₀, ← mul_inv, ← mul_inv, hX, inv_one]
  have hpos' (τ : K →+* ℂ) : 0 < (τ t⁻¹).re ↔ 0 < (τ t).re := by
    rw [map_inv₀, Complex.inv_re,
      div_pos_iff_of_pos_right (Complex.normSq_pos.2 ((map_ne_zero τ).2 ht0))]
  have hΦ (s : K) (hs : ∀ τ : K →+* ℂ, 0 < (τ s).re ↔ (τ ∈ h₁.toCMType ↔ τ ∈ Φ)) :
      {τ : K →+* ℂ | τ ∈ {τ : K →+* ℂ | 0 < (τ δ).im} ↔ 0 < (τ s).re} = Φ := by
    ext τ
    simp only [Set.mem_ofPred_eq, hs, IsSkewCMLine.mem_toCMType, SetLike.mem_coe]
    tauto
  refine ⟨1 * X, 1 * (L * (conjugateFractionalIdeal K L)⁻¹) * X⁻¹, δ * t, δ * t⁻¹,
    hΦ t hpos ▸ h₁.mul ht hX,
    hΦ t⁻¹ (fun τ ↦ (hpos' τ).trans (hpos τ)) ▸ h₂.mul (by rw [map_inv₀, ht]) hXinv, ?_⟩
  rw [one_mul, one_mul, mul_comm, mul_assoc, inv_mul_cancel₀ hX0, mul_one]

/-- At odd prime-power level some perfect skew CM line has a unit coefficient in each
given odd degree. The type may depend on the degree. -/
theorem IsCyclotomicExtension.Rat.exists_isSkewCMLine_isUnit_cyclotomicPowerSum
    {p k : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] (hp : p ≠ 2)
    {ζ : K} {ξ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hξ : IsPrimitiveRoot ξ (p ^ (k + 1)))
    {i : ℕ} (hi : Odd i) :
    ∃ (Φ : TauCeti.CMType K) (B : FractionalIdeal (𝓞 K)⁰ K) (δ : K),
      IsSkewCMLine (Φ : Set (K →+* ℂ)) B δ ∧ IsUnit (Φ.cyclotomicPowerSum hζ hξ i) := by
  have hspan := TauCeti.CMType.span_range_cyclotomicPowerSum hζ hξ
    ((Fact.out : p.Prime).odd_of_ne_two hp).pow hi
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : TauCeti.CMType K, IsUnit (Φ.cyclotomicPowerSum hζ hξ i) := by
    by_contra! h
    apply (IsLocalRing.maximalIdeal.isMaximal (ZMod (p ^ (k + 1)))).ne_top
    refine top_unique (hspan ▸ Ideal.span_le.mpr ?_)
    rintro _ ⟨Ψ, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h Ψ
  obtain ⟨B, _, δ, _, hB, _⟩ := exists_isSkewCMLine_pair_mul_eq p k hp Φ (L := 1) one_ne_zero
  exact ⟨Φ, B, δ, hB, hΦ⟩
