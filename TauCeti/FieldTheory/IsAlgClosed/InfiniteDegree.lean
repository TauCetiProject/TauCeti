/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Norm.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Infinite degree of algebraically closed extensions of discretely valued fields

Let `F` be a field carrying a nontrivial `ℤᵐ⁰`-valued valuation `v` (some `x : F` has `v x ≠ 0`
and `v x ≠ 1`). Any algebraically closed extension `K` of `F` has infinite degree over `F` and over
every finite extension `L` of `F` inside `K`: if `[K : F] = n < ∞` and `v x = WithZero.exp k` with
`k ≠ 0`, taking an `m`-th root `β ∈ K` of `x` (`m = n * |k| + 1`) gives
`v (Algebra.norm F β) ^ m = v x ^ n`, so `m * j = n * k` in `ℤ`, forcing `m ≤ m * |j| = n * |k|`.

## Main results

* `TauCeti.IsAlgClosed.not_finite_of_valuation`,
  `TauCeti.IsAlgClosed.not_finite_of_valuation_of_finite`: an algebraically closed extension of a
  field with a nontrivial `ℤᵐ⁰`-valued valuation is not finite over the base field or over any
  finite extension `L`.
* `TauCeti.IsAlgClosed.aleph0_le_rank_of_valuation`: `ℵ₀ ≤ Module.rank L K` for an algebraically
  closed `K` over a finite extension `L` of a field `F` with a nontrivial `ℤᵐ⁰`-valued valuation.

## Provenance

Adapted and generalized from `natCast_le_rank_of_isAlgClosed` in
`src/Lib/GaloisRep/WeightCongruence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.IsAlgClosed

variable {F L K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]

/-- An algebraically closed extension `K` of a field `F` admitting a nontrivial `ℤᵐ⁰`-valued
valuation is not finite over `F`. -/
theorem not_finite_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : ¬ Module.Finite F K := by
  intro hfin
  set k : ℤ := WithZero.log (v x)
  have hk : WithZero.exp k = v x := WithZero.exp_log hx₀
  have hk_ne : k ≠ 0 := fun h0 ↦ hx₁ (hk.symm.trans (h0 ▸ WithZero.exp_zero))
  set n : ℕ := Module.finrank F K
  set m : ℕ := n * k.natAbs + 1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) (Nat.succ_pos (n * k.natAbs))
  have hval : (v (Algebra.norm F β)) ^ m = (v x) ^ n := by
    have hnorm : (Algebra.norm F β) ^ m = x ^ n := by rw [← map_pow, hβ, Algebra.norm_algebraMap]
    simpa only [map_pow] using congrArg v hnorm
  have hnorm_ne : v (Algebra.norm F β) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hval
    exact pow_ne_zero n hx₀ hval.symm
  set j : ℤ := WithZero.log (v (Algebra.norm F β))
  have hj : WithZero.exp j = v (Algebra.norm F β) := WithZero.exp_log hnorm_ne
  have hexp : WithZero.exp (m • j) = WithZero.exp (n • k) := by
    rw [WithZero.exp_nsmul, WithZero.exp_nsmul, hj, hk, hval]
  have habs : m * j.natAbs = n * k.natAbs := by
    simpa only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (WithZero.exp_injective hexp)
  have hj_pos : 0 < j.natAbs := Nat.pos_of_ne_zero fun hj0 ↦
    (Nat.mul_pos (Module.finrank_pos (R := F) (M := K)) (Int.natAbs_pos.mpr hk_ne)).ne
      (by simpa only [hj0, mul_zero] using habs)
  have hle : m ≤ m * j.natAbs := Nat.le_mul_of_pos_right m hj_pos
  omega

variable [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K] [Module.Finite F L]

/-- An algebraically closed extension `K` of a field `F` with a nontrivial `ℤᵐ⁰`-valued valuation
is not finite over any finite extension `L` of `F`. -/
theorem not_finite_of_valuation_of_finite (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : ¬ Module.Finite L K := fun _ ↦
  not_finite_of_valuation (K := K) v hx₀ hx₁ (Module.Finite.trans L K)

/-- `ℵ₀ ≤ Module.rank L K` for an algebraically closed extension `K` of a finite extension `L` of a
field `F` carrying a nontrivial `ℤᵐ⁰`-valued valuation. -/
theorem aleph0_le_rank_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : Cardinal.aleph0 ≤ Module.rank L K :=
  le_of_not_gt fun hlt ↦
    not_finite_of_valuation_of_finite (L := L) (K := K) v hx₀ hx₁ (Module.rank_lt_aleph0_iff.mp hlt)

end TauCeti.IsAlgClosed
