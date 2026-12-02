/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization
import TauCeti.RingTheory.RootsOfUnity.Ultrametric

/-!
# Distance from `1` of powers of prime-power roots of unity

In an ultrametric normed field `K`, a primitive `p ^ (h + 1)`-th root of unity `ζ` (with `p` prime)
satisfies `‖ζ - 1‖ ^ φ(p ^ (h + 1)) = ‖p‖` (`IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`).
For any nonzero `j` with `j.factorization p ≤ h`, the power `ζ ^ j` is a primitive
`p ^ (h - j.factorization p + 1)`-th root of unity, which gives the exact power identity
`‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)` (`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`,
in `TauCeti.RingTheory.RootsOfUnity.Ultrametric`).

Consequently, if `ζ ^ p ^ h = 1` and `‖p‖ < c ≤ ‖ζ - 1‖ ^ m`, then `c ≤ ‖ζ ^ j - 1‖` for all
`1 ≤ j ≤ m` (`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`, in the same module). This file
gives the equivalent additive-valuation formulation for `AddValuation.ofNorm`.

## Main results

* `AddValuation.ofNorm_pow_sub_one_le`:
  `AddValuation.ofNorm b hb (ζ ^ j - 1) ≤ ρ` whenever `1 < b`, `p` is prime, `ζ ^ p ^ h = 1`,
  `1 ≤ j ≤ m`, `ρ < AddValuation.ofNorm b hb (p : K)`, and
  `AddValuation.ofNorm b hb (ζ - 1) ≤ ρ / m`.

## Provenance

Adapted from `New.Selmer.ellVal_pow_sub_one_of_isPrimitiveRoot` and
`New.Selmer.ellVal_pow_sub_one_le` in `grh/src/Lib/General/NumberTheory/GaussValuation.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `intQpBar ℓ` to arbitrary ultrametric
normed fields `K` and formulated both directly in terms of norms and via `AddValuation.ofNorm`.
-/

public section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Additive-valuation form of `TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`: in an
ultrametric normed field, if `1 < b`, `p` is prime, `ζ ^ p ^ h = 1`, `1 ≤ j ≤ m`,
`ρ < AddValuation.ofNorm b hb (p : K)`, and `AddValuation.ofNorm b hb (ζ - 1) ≤ ρ / m`, then
`AddValuation.ofNorm b hb (ζ ^ j - 1) ≤ ρ`. -/
theorem AddValuation.ofNorm_pow_sub_one_le {b : ℝ} (hb : 1 < b) {p h m j : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : ζ ^ p ^ h = 1) (hj : 1 ≤ j) (hjm : j ≤ m) {ρ : ℝ}
    (hρ : (ρ : WithTop ℝ) < AddValuation.ofNorm b hb (p : K))
    (hζρ : AddValuation.ofNorm b hb (ζ - 1) ≤ ((ρ / m : ℝ) : WithTop ℝ)) :
    AddValuation.ofNorm b hb (ζ ^ j - 1) ≤ (ρ : WithTop ℝ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : ‖(p : K)‖ < b ^ (-ρ) := (AddValuation.coe_lt_ofNorm_iff hb).1 hρ
  have hζ_le : b ^ (-(ρ / m)) ≤ ‖ζ - 1‖ := (AddValuation.ofNorm_le_coe_iff hb).1 hζρ
  have hζc : b ^ (-ρ) ≤ ‖ζ - 1‖ ^ m := by
    calc b ^ (-ρ) = (b ^ (-(ρ / m))) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, neg_mul, div_mul_cancel₀ _ hm0]
      _ ≤ ‖ζ - 1‖ ^ m := pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hζ_le m
  exact (AddValuation.ofNorm_le_coe_iff hb).2
    (TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one hp hζ hj hjm hc hζc)
