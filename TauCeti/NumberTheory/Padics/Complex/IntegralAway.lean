/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex

/-!
# Complex numbers integral away from `n`

For a natural number `n`, `TauCeti.integralAway n` is the subring of complex numbers `z` whose
image under *every* ring homomorphism `ι : ℂ → ℂ_[l]` has norm at most `1`, for every prime `l`
coprime to `n`. Equivalently, `z` is `l`-adically integral under all embeddings into the `p`-adic
complex numbers, at every prime `l` away from `n`.

These are the complex numbers that may serve as coefficients of a group-ring element whose only
denominators are supported on the primes dividing `n`: the condition is exactly that clearing a
denominator prime to `n` is unnecessary at every other prime, under any embedding `ℂ → ℂ_[l]`.
This is the coefficient condition used when a value interpolated over `ℂ`, such as a Hecke
`L`-value, is recovered as evaluation on a group-ring element integral away from a fixed modulus.

## Main definitions

* `TauCeti.integralAway`: the subring of complex numbers integral away from `n`.

## Main results

* `TauCeti.mem_integralAway_iff`: the defining membership condition.
* `TauCeti.div_mem_integralAway`: if `c ∣ d * n ^ k` then `d / c` is integral away from `n`; in
  particular any `d / c` with `c` dividing a power of `n` qualifies.
* `TauCeti.integralAway_le_of_dvd`: integrality away from `m` implies integrality away from a
  multiple `n` of `m`.

## Provenance

Adapted from `New.Seesaw.integralAway` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic
PBC).
-/

public section

namespace TauCeti

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_[l]` is
integral (has norm at most `1`), for every prime `l` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1}
  mul_mem' hx hy l _ hl ι := by
    simpa using (mul_le_of_le_one_left (norm_nonneg _) (hx l hl ι)).trans (hy l hl ι)
  one_mem' := by simp
  add_mem' hx hy l _ hl ι := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx l hl ι) (hy l hl ι))
  zero_mem' := by simp
  neg_mem' hx l _ hl ι := by simpa using hx l hl ι

theorem mem_integralAway_iff {n : ℕ} {z : ℂ} :
    z ∈ integralAway n ↔
      ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1 :=
  Iff.rfl

/-- If `c` divides `d * n ^ k`, then the complex number `d / c` is integral away from `n`: the
only prime denominators of `d / c` divide `n`. -/
theorem div_mem_integralAway {c d n k : ℕ} (h : c ∣ d * n ^ k) :
    (d / c : ℂ) ∈ integralAway n := by
  obtain ⟨m, hm⟩ := h
  intro l _ hl ι
  rw [map_div₀, map_natCast, map_natCast]
  rcases eq_or_ne (c : ℂ_[l]) 0 with hc | hc
  · simp [hc]
  · -- `n` is a unit at `l`, so `‖d‖ = ‖c‖ * ‖m‖` and `‖d / c‖ = ‖m‖ ≤ 1`.
    have hn : ‖(n : ℂ_[l])‖ = 1 := by
      rw [show (n : ℂ_[l]) = ((n : ℚ_[l]) : ℂ_[l]) by norm_cast, PadicComplex.norm_extends']
      exact Padic.norm_natCast_eq_one_iff.mpr hl
    have hcast : (d : ℂ_[l]) * (n : ℂ_[l]) ^ k = (c : ℂ_[l]) * (m : ℂ_[l]) := by exact_mod_cast hm
    have key : ‖(d : ℂ_[l])‖ = ‖(c : ℂ_[l])‖ * ‖(m : ℂ_[l])‖ := by
      have := congrArg norm hcast
      rwa [norm_mul, norm_pow, hn, one_pow, mul_one, norm_mul] at this
    rw [norm_div, key, mul_comm, mul_div_assoc, div_self (norm_ne_zero_iff.mpr hc), mul_one]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[l] m

/-- Integrality away from `m` is stronger than integrality away from any multiple of `m`: fewer
denominators are allowed. -/
theorem integralAway_le_of_dvd {m n : ℕ} (h : m ∣ n) : integralAway m ≤ integralAway n :=
  fun _ hz l _ hl ι ↦ hz l (hl.of_dvd_right h) ι

end TauCeti
