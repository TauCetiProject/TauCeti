/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.Valuation.NormNormalization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import TauCeti.RingTheory.RootsOfUnity.Ultrametric

/-!
# Distance from `1` of powers of prime-power roots of unity

In an ultrametric normed field `K`, a primitive `p ^ (h + 1)`-th root of unity `ζ` (with `p` prime)
satisfies `‖ζ - 1‖ ^ φ(p ^ (h + 1)) = ‖p‖` (`IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`).
For any nonzero `j` with `j.factorization p ≤ h`, the power `ζ ^ j` is a primitive
`p ^ (h - j.factorization p + 1)`-th root of unity, which gives the exact power identity
`‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)` (`IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`).

Consequently, if `ζ ^ p ^ h = 1` and `‖p‖ < c ≤ ‖ζ - 1‖ ^ m`, then the order of `ζ` is large
enough that `m < φ(orderOf ζ)`, forcing `c ≤ ‖ζ ^ j - 1‖` for all `1 ≤ j ≤ m`
(`TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`), with an equivalent additive-valuation
formulation for `AddValuation.ofNorm` (`AddValuation.ofNorm_pow_sub_one_le`).

## Main results

* `IsPrimitiveRoot.norm'_pow_sub_one_eq_pow`:
  `‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)` for a primitive `p ^ (h + 1)`-th root `ζ`
  (`p` prime), `j ≠ 0`, and `j.factorization p ≤ h`.
* `TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one`:
  `c ≤ ‖ζ ^ j - 1‖` whenever `p` is prime, `ζ ^ p ^ h = 1`, `1 ≤ j ≤ m`, and
  `‖(p : K)‖ < c ≤ ‖ζ - 1‖ ^ m`.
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

/-- In an ultrametric normed field, if `ζ` is a primitive `p ^ (h + 1)`-th root of unity (`p` prime)
and `j ≠ 0` has `j.factorization p ≤ h`, then `‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p)`. -/
theorem IsPrimitiveRoot.norm'_pow_sub_one_eq_pow {p h j : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ (h + 1))) (hj : j ≠ 0) (hjh : j.factorization p ≤ h) :
    ‖ζ ^ j - 1‖ = ‖ζ - 1‖ ^ (p ^ j.factorization p) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := j.factorization p
  set j' := j / p ^ t
  have hj_eq : p ^ t * j' = j := Nat.ordProj_mul_ordCompl_eq_self j p
  have hj' : ¬ p ∣ j' := Nat.not_dvd_ordCompl hp hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  have hord : IsPrimitiveRoot ((ζ ^ p ^ t) ^ j') (p ^ (k + 1)) :=
    (hζ.pow (pow_pos hp.pos _) (by ring)).pow_of_coprime j'
      ((hp.coprime_iff_not_dvd.2 hj').pow_left _).symm
  have hφ : (p ^ (t + k + 1)).totient = p ^ t * (p ^ (k + 1)).totient := by
    simp only [Nat.totient_prime_pow_succ hp, pow_add p t k, mul_assoc]
  have hpow : ‖ζ ^ j - 1‖ ^ (p ^ (t + k + 1)).totient =
      (‖ζ - 1‖ ^ (p ^ t)) ^ (p ^ (t + k + 1)).totient := by
    rw [← hj_eq, pow_mul, hφ, mul_comm (p ^ t), pow_mul, hord.norm'_sub_one_pow_totient_prime_pow]
    rw [← hζ.norm'_sub_one_pow_totient_prime_pow, ← pow_mul, ← pow_mul, hφ]
    congr 1
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.totient_pos.2 (pow_pos hp.pos _)).ne').1 hpow

/-- In an ultrametric normed field, if `ζ ^ p ^ h = 1` (`p` prime) and
`‖(p : K)‖ < c ≤ ‖ζ - 1‖ ^ m`, then `c ≤ ‖ζ ^ j - 1‖` for every `1 ≤ j ≤ m`. -/
theorem TauCeti.le_norm_pow_sub_one_of_pow_prime_pow_eq_one {p h m j : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : ζ ^ p ^ h = 1) (hj : 1 ≤ j) (hjm : j ≤ m) {c : ℝ}
    (hc : ‖(p : K)‖ < c) (hζc : c ≤ ‖ζ - 1‖ ^ m) :
    c ≤ ‖ζ ^ j - 1‖ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = p ^ k :=
    (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hζ)
  rcases k with _ | k
  · have h1 : ζ = 1 := orderOf_eq_one_iff.1 (hk.trans (pow_zero p))
    have hm0 : m ≠ 0 := by omega
    rw [h1, sub_self, norm_zero, zero_pow hm0] at hζc
    exact absurd ((norm_nonneg (p : K)).trans_lt (hc.trans_le hζc)) (lt_irrefl 0)
  have hord : IsPrimitiveRoot ζ (p ^ (k + 1)) := hk ▸ IsPrimitiveRoot.orderOf ζ
  have hle1 : ‖ζ - 1‖ ≤ 1 := by
    have hζ1 : ‖ζ‖ = 1 := (hord.isOfFinOrder (pow_ne_zero _ hp.ne_zero)).norm_eq_one
    simpa only [sub_eq_add_neg, hζ1, norm_neg, norm_one, max_self] using
      IsUltrametricDist.norm_add_le_max ζ (-1)
  have hm_lt : m < (p ^ (k + 1)).totient := by
    by_contra hge
    have hle : ‖ζ - 1‖ ^ m ≤ ‖(p : K)‖ := by
      rw [← hord.norm'_sub_one_pow_totient_prime_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hle1 (Nat.le_of_not_lt hge)
    exact (hc.trans_le (hζc.trans hle)).false
  have hpow_le : p ^ j.factorization p ≤ m :=
    (Nat.le_of_dvd hj (Nat.ordProj_dvd j p)).trans hjm
  have hval_le : j.factorization p ≤ k :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1
      (hpow_le.trans_lt (hm_lt.trans_le (Nat.totient_le _))))
  rw [hord.norm'_pow_sub_one_eq_pow hp (by omega) hval_le]
  exact hζc.trans (pow_le_pow_of_le_one (norm_nonneg _) hle1 hpow_le)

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
