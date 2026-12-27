/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Complex numbers integral away from `n`

For a natural number `n`, `TauCeti.integralAway n` is the subring of complex numbers `z` whose
image under *every* ring homomorphism `ι : ℂ → ℂ_[l]` has norm at most `1`, for every prime `l`
coprime to `n`. Equivalently, `z` is `l`-adically integral under all embeddings into the `p`-adic
complex numbers, at every prime `l` away from `n`.

These are the complex numbers that may serve as coefficients of a group-ring element whose only
denominators are supported on the primes dividing `n`: the condition says that `z` has no
denominator at any prime `l` not dividing `n`, under any embedding `ℂ → ℂ_[l]`. This is the
coefficient condition used when a value interpolated over `ℂ`, such as a Hecke `L`-value, is
recovered as evaluation on a group-ring element integral away from a fixed modulus.

## Main definitions

* `TauCeti.integralAway`: the subring of complex numbers integral away from `n`.

## Main results

* `TauCeti.mem_integralAway_iff`: the defining membership condition.
* `TauCeti.mem_integralAway_of_isIntegral_mul_pow`: if `z * n ^ k` is an algebraic integer then `z`
  is integral away from `n`; `TauCeti.mem_integralAway_of_isIntegral` is the case `k = 0`, so every
  algebraic integer is integral away from `n`, and `TauCeti.mem_integralAway_of_isOfFinOrder`
  applies this to roots of unity.
* `TauCeti.integralAway_zero`: `integralAway 0 = ⊤`.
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
noncomputable def integralAway (n : ℕ) : Subring ℂ :=
  ⨅ (l : ℕ) (_ : Fact l.Prime) (_ : l.Coprime n) (ι : ℂ →+* ℂ_[l]), ι.integralScalarSubring

/-- A complex number lies in `integralAway n` iff its image under every ring homomorphism
`ℂ → ℂ_[l]` has norm at most `1`, for every prime `l` coprime to `n`. -/
theorem mem_integralAway_iff {n : ℕ} {z : ℂ} :
    z ∈ integralAway n ↔
      ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1 := by
  simp only [integralAway, Subring.mem_iInf, RingHom.mem_integralScalarSubring]

/-- If `z * n ^ k` is an algebraic integer for some `k`, then `z` is integral away from `n`:
denominators dividing a power of `n` are allowed. -/
theorem mem_integralAway_of_isIntegral_mul_pow {n k : ℕ} {z : ℂ}
    (h : IsIntegral ℤ (z * (n : ℂ) ^ k)) : z ∈ integralAway n := by
  refine mem_integralAway_iff.mpr fun l _ hl ι ↦ ?_
  have hn : ‖(n : ℂ_[l])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd (p := l) ((Fact.out : l.Prime).coprime_iff_not_dvd.mp hl)
  have hnorm : ‖ι (z * (n : ℂ) ^ k)‖ ≤ 1 :=
    IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _) (map_isIntegral_int ι h)
  rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hn, one_pow, mul_one] at hnorm

/-- Every algebraic integer is integral away from `n`. -/
theorem mem_integralAway_of_isIntegral {n : ℕ} {z : ℂ} (hz : IsIntegral ℤ z) :
    z ∈ integralAway n :=
  mem_integralAway_of_isIntegral_mul_pow (n := n) (k := 0) (by simpa using hz)

/-- Every element of finite order (root of unity) is integral away from `n`. -/
theorem mem_integralAway_of_isOfFinOrder {n : ℕ} {z : ℂ} (hz : IsOfFinOrder z) :
    z ∈ integralAway n :=
  mem_integralAway_of_isIntegral hz.isIntegral

/-- Every complex number is integral away from `0`, since no prime is coprime to `0`. -/
@[simp]
theorem integralAway_zero : integralAway 0 = ⊤ := by
  ext z
  simp only [mem_integralAway_iff, Subring.mem_top, iff_true]
  intro l _ hl
  exact absurd (by simpa using hl) (Fact.out : l.Prime).ne_one

/-- If `c` divides `d * n ^ k`, then the complex number `d / c` is integral away from `n`: the
only prime denominators of `d / c` divide `n`. -/
theorem div_mem_integralAway {c d n k : ℕ} (h : c ∣ d * n ^ k) :
    (d / c : ℂ) ∈ integralAway n := by
  obtain ⟨m, hm⟩ := h
  refine mem_integralAway_of_isIntegral_mul_pow (k := k) ?_
  rcases eq_or_ne (c : ℂ) 0 with hc | hc
  · simp only [hc, div_zero, zero_mul]
    exact isIntegral_zero
  · have hcast : (d : ℂ) * (n : ℂ) ^ k = (c : ℂ) * (m : ℂ) := by exact_mod_cast hm
    rw [div_mul_eq_mul_div, hcast, mul_div_cancel_left₀ _ hc]
    exact isIntegral_natCast m

/-- Integrality away from `m` is stronger than integrality away from any multiple of `m`: fewer
denominators are allowed. -/
theorem integralAway_le_of_dvd {m n : ℕ} (h : m ∣ n) : integralAway m ≤ integralAway n :=
  fun _ hz ↦ mem_integralAway_iff.mpr fun l _ hl ι ↦
    mem_integralAway_iff.mp hz l (hl.of_dvd_right h) ι

end TauCeti
