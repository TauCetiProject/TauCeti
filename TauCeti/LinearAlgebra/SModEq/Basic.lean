/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Congruence modulo an ideal acting on the ring

In a commutative ring `A`, adic completeness for an ideal `I` is phrased through congruences
modulo the submodules `I ^ n • ⊤` of `A`. Since `I • ⊤ = I` as a submodule of `A`, such a
congruence is membership of the difference in the ideal.

## Main results

* `SModEq.ideal_smul_top_iff_sub_mem`: `x ≡ y [SMOD I • ⊤] ↔ x - y ∈ I`.
* `SModEq.span_singleton_pow_smul_top_iff_dvd`: `x ≡ y [SMOD (a) ^ n • ⊤] ↔ a ^ n ∣ x - y`.
* `TauCeti.exists_mem_ideal_dvd_mul_pow_add`: if `d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b` and
  `f (b + 1) - c ∈ I` for all `b < v`, then there exists `r ∈ I` with `d ∣ τ * f 0 * (c ^ v + r)`.
* `TauCeti.exists_mul_pow_add_mul_eq_mul`: principal-divisor form of
  `exists_mem_ideal_dvd_mul_pow_add`.

## References

* `TauCeti.exists_mem_ideal_dvd_mul_pow_add` and `TauCeti.exists_mul_pow_add_mul_eq_mul` are
  adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
  (`New.Lift.Chart.exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one`).
-/

public section

namespace SModEq

variable {A : Type*} [CommRing A]

/-- Congruence modulo `I • ⊤` in a commutative ring is congruence modulo the ideal `I`. -/
theorem ideal_smul_top_iff_sub_mem {I : Ideal A} {x y : A} :
    x ≡ y [SMOD I • (⊤ : Submodule A A)] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

/-- Congruence modulo `(a) ^ n • ⊤` in a commutative ring is divisibility of the difference by
`a ^ n`. This is the form in which `a`-adic completeness of `A` is used. -/
theorem span_singleton_pow_smul_top_iff_dvd {a x y : A} {n : ℕ} :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule A A)] ↔ a ^ n ∣ x - y := by
  rw [ideal_smul_top_iff_sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

end SModEq

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- Ideal-congruence divisibility from a factored product: if `d` divides
`τ * ∏ b ∈ Finset.range (v + 1), f b` and `f (b + 1) - c ∈ I` for all `b < v`, then there exists
`r ∈ I` such that `d ∣ τ * f 0 * (c ^ v + r)`. -/
theorem exists_mem_ideal_dvd_mul_pow_add {d τ c : R} {f : ℕ → R} {v : ℕ} {I : Ideal R}
    (hdvd : d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b) (hcong : ∀ b < v, f (b + 1) - c ∈ I) :
    ∃ r ∈ I, d ∣ τ * f 0 * (c ^ v + r) := by
  refine ⟨(∏ b ∈ Finset.range v, f (b + 1)) - c ^ v, ?_, ?_⟩
  · have hprod : (∏ b ∈ Finset.range v, f (b + 1)) ≡ ∏ _b ∈ Finset.range v, c [SMOD I] :=
      SModEq.prod fun b hb ↦ SModEq.sub_mem.mpr (hcong b (Finset.mem_range.mp hb))
    simpa [Finset.prod_const] using SModEq.sub_mem.mp hprod
  · rw [add_sub_cancel, mul_assoc, mul_comm (f 0), ← Finset.prod_range_succ']
    exact hdvd

/-- Principal-divisor form of `exists_mem_ideal_dvd_mul_pow_add`: if `d` divides
`τ * ∏ b ∈ Finset.range (v + 1), f b` and `z ∣ f (b + 1) - c` for all `b < v`, then there exist
`α β : R` such that `τ * f 0 * (c ^ v + β * z) = α * d`. -/
theorem exists_mul_pow_add_mul_eq_mul {d τ c z : R} {f : ℕ → R} {v : ℕ}
    (hdvd : d ∣ τ * ∏ b ∈ Finset.range (v + 1), f b) (hcong : ∀ b < v, z ∣ f (b + 1) - c) :
    ∃ α β : R, τ * f 0 * (c ^ v + β * z) = α * d := by
  obtain ⟨r, hr, hdiv⟩ := exists_mem_ideal_dvd_mul_pow_add (I := Ideal.span {z}) hdvd fun b hb ↦
    Ideal.mem_span_singleton.mpr (hcong b hb)
  obtain ⟨α, hα⟩ := dvd_iff_exists_eq_mul_left.mp hdiv
  obtain ⟨β, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  exact ⟨α, β, hα⟩

end TauCeti
