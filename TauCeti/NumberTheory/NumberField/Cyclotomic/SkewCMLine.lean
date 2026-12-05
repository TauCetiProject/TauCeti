/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.CMField.SkewCMLine
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Different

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

## Main results

* `IsPrimitiveRoot.isSkewCMLine_one`: `(𝓞 K, (η - η⁻¹) / p ^ (k + 1))` is a skew CM line when
  `η ^ 2 = ζ ^ p ^ k`.
* `IsCyclotomicExtension.Rat.exists_isSkewCMLine_one`: `𝓞 K` carries a skew CM line.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), proof of Proposition 4.7.
-/

public section

open NumberField NumberField.IsCMField TauCeti.NumberField.IsCMField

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
