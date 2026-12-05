/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.LinearAlgebra.Basis.VectorSpace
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

* `IsAlgClosed.not_finite_of_valuation`, `IsAlgClosed.not_finite_of_valuation_of_finite`: an
  algebraically closed extension of a field with a nontrivial `ℤᵐ⁰`-valued valuation is not finite
  over the base field or any finite extension `L`.
* `IsAlgClosed.aleph0_le_rank_of_valuation`, `IsAlgClosed.natCast_le_rank_of_valuation`,
  `IsAlgClosed.exists_linearIndependent_of_valuation`: cardinal rank lower bounds and
  arbitrary-length `L`-linearly independent tuples in `K`.
* `IsAlgClosed.not_finite_of_heightOneSpectrum`, `IsAlgClosed.aleph0_le_rank_of_heightOneSpectrum`:
  specialization to the fraction field of a Dedekind domain with a height-one prime.
* `IsAlgClosed.not_finite_padic`, `IsAlgClosed.aleph0_le_rank_padic`,
  `IsAlgClosed.natCast_le_rank_padic`, `IsAlgClosed.exists_linearIndependent_padic`: specialization
  to `ℚ_[p]`.

## Provenance

Adapted and generalized from `natCast_le_rank_of_isAlgClosed` in
`src/Lib/GaloisRep/WeightCongruence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace IsAlgClosed

section Valuation

variable {F L K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]

/-- An algebraically closed extension `K` of a field `F` admitting a nontrivial `ℤᵐ⁰`-valued
valuation is not finite over `F`. -/
theorem not_finite_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : ¬ Module.Finite F K := by
  intro hfin
  obtain ⟨k', hk'⟩ := WithZero.ne_zero_iff_exists.mp hx₀
  set k : ℤ := Multiplicative.toAdd k'
  have hk : WithZero.exp k = v x := hk'
  have hk_ne : k ≠ 0 := fun h0 ↦ hx₁ (hk.symm.trans (h0 ▸ WithZero.exp_zero))
  set n : ℕ := Module.finrank F K
  set m : ℕ := n * k.natAbs + 1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) (Nat.succ_pos (n * k.natAbs))
  have hval : (v (Algebra.norm F β)) ^ m = (v x) ^ n := by
    have hnorm : (Algebra.norm F β) ^ m = x ^ n := by rw [← map_pow, hβ, Algebra.norm_algebraMap]
    simpa only [map_pow] using congrArg v hnorm
  have hnorm_ne : v (Algebra.norm F β) ≠ 0 := fun h0 ↦
    pow_ne_zero n hx₀ ((zero_pow (Nat.succ_ne_zero _)).symm.trans (h0 ▸ hval)).symm
  obtain ⟨j', hj'⟩ := WithZero.ne_zero_iff_exists.mp hnorm_ne
  set j : ℤ := Multiplicative.toAdd j'
  have hj : WithZero.exp j = v (Algebra.norm F β) := hj'
  have hexp : WithZero.exp (m • j) = WithZero.exp (n • k) := by
    rw [WithZero.exp_nsmul, WithZero.exp_nsmul, hj, hk, hval]
  have habs : m * j.natAbs = n * k.natAbs := by
    simpa [nsmul_eq_mul, Int.natAbs_mul] using congrArg Int.natAbs (WithZero.exp_injective hexp)
  have hj_pos : 0 < j.natAbs := Nat.pos_of_ne_zero fun hj0 ↦
    (Nat.mul_pos (Module.finrank_pos (R := F) (M := K)) (Int.natAbs_pos.mpr hk_ne)).ne
      (by simpa [hj0] using habs)
  have hle : m ≤ m * j.natAbs := Nat.le_mul_of_pos_right m hj_pos
  omega

variable [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K] [Module.Finite F L]

/-- An algebraically closed extension `K` of a field `F` with a nontrivial `ℤᵐ⁰`-valued valuation
is not finite over any finite extension `L` of `F`. -/
theorem not_finite_of_valuation_of_finite (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : ¬ Module.Finite L K := fun _ ↦
  not_finite_of_valuation (K := K) v hx₀ hx₁ (Module.Finite.trans L K)

/-- `ℵ₀ ≤ Module.rank L K` for an algebraically closed `K` over a finite extension `L / F`. -/
theorem aleph0_le_rank_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) : Cardinal.aleph0 ≤ Module.rank L K :=
  le_of_not_gt fun hlt ↦
    not_finite_of_valuation_of_finite (L := L) (K := K) v hx₀ hx₁ (Module.rank_lt_aleph0_iff.mp hlt)

/-- `(N : Cardinal) ≤ Module.rank L K` for an algebraically closed `K` over a finite `L / F`. -/
theorem natCast_le_rank_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ))) {x : F}
    (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) (N : ℕ) : (N : Cardinal) ≤ Module.rank L K :=
  (Cardinal.natCast_lt_aleph0.le).trans (aleph0_le_rank_of_valuation (L := L) v hx₀ hx₁)

/-- Any algebraically closed extension `K` of a field `F` with a nontrivial `ℤᵐ⁰`-valued valuation
contains an `L`-linearly independent `N`-tuple over every finite extension `L` of `F`. -/
theorem exists_linearIndependent_of_valuation (v : Valuation F (WithZero (Multiplicative ℤ)))
    {x : F} (hx₀ : v x ≠ 0) (hx₁ : v x ≠ 1) (N : ℕ) :
    ∃ b : Fin N → K, LinearIndependent L b := by
  let B := Module.Basis.ofVectorSpace L K
  have hle : Cardinal.mk (ULift (Fin N)) ≤ Cardinal.mk (Module.Basis.ofVectorSpaceIndex L K) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
      B.mk_eq_rank'']
    exact natCast_le_rank_of_valuation (L := L) v hx₀ hx₁ N
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨B ∘ e ∘ ULift.up,
    B.linearIndependent.comp (e ∘ ULift.up) (e.injective.comp ULift.up_injective)⟩

end Valuation

section DedekindDomain

variable {R L K : Type*} (F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [Field L] [Field K] [Algebra F L] [Algebra F K] [Algebra L K]
  [IsScalarTower F L K] [Module.Finite F L] [IsAlgClosed K]
include F

/-- An algebraically closed extension `K` of the fraction field `F` of a Dedekind domain `R` with
a height-one prime `p` is not finite over any finite extension `L` of `F`. -/
theorem not_finite_of_heightOneSpectrum (p : IsDedekindDomain.HeightOneSpectrum R) :
    ¬ Module.Finite L K := by
  obtain ⟨r, hr, hr₀⟩ := p.asIdeal.exists_mem_ne_zero_of_ne_bot p.ne_bot
  have hx₀ : p.valuation F (algebraMap R F r) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (IsFractionRing.injective R F)]
    exact hr₀
  exact not_finite_of_valuation_of_finite (L := L) (K := K) (p.valuation F) hx₀
    ((p.valuation_lt_one_iff_mem r).mpr hr).ne

/-- `ℵ₀ ≤ Module.rank L K` for an algebraically closed extension `K` of the fraction field `F` of a
Dedekind domain `R` with a height-one prime `p` and any finite extension `L` of `F`. -/
theorem aleph0_le_rank_of_heightOneSpectrum (p : IsDedekindDomain.HeightOneSpectrum R) :
    Cardinal.aleph0 ≤ Module.rank L K :=
  le_of_not_gt fun hlt ↦
    not_finite_of_heightOneSpectrum F (L := L) (K := K) p (Module.rank_lt_aleph0_iff.mp hlt)

end DedekindDomain

section Padic

variable (p : ℕ) [Fact p.Prime] {L K : Type*} [Field L] [Field K] [Algebra ℚ_[p] L]
  [Algebra ℚ_[p] K] [Algebra L K] [IsScalarTower ℚ_[p] L K] [Module.Finite ℚ_[p] L] [IsAlgClosed K]
include p

/-- An algebraically closed extension `K` of `ℚ_[p]` is not finite over any finite extension `L`
of `ℚ_[p]`. -/
theorem not_finite_padic : ¬ Module.Finite L K := by
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact not_finite_of_valuation_of_finite (L := L) (K := K) Padic.mulValuation (x := (p : ℚ_[p]))
    (by simp [Padic.mulValuation, hp₀]) (by simp [Padic.mulValuation, hp₀, ← WithZero.exp_zero])

/-- `ℵ₀ ≤ Module.rank L K` for an algebraically closed `K` over a finite extension `L / ℚ_[p]`. -/
theorem aleph0_le_rank_padic : Cardinal.aleph0 ≤ Module.rank L K :=
  le_of_not_gt fun hlt ↦ not_finite_padic p (L := L) (K := K) (Module.rank_lt_aleph0_iff.mp hlt)

/-- `(N : Cardinal) ≤ Module.rank L K` for an algebraically closed `K` over a finite `L / ℚ_[p]`. -/
theorem natCast_le_rank_padic (N : ℕ) : (N : Cardinal) ≤ Module.rank L K :=
  (Cardinal.natCast_lt_aleph0.le).trans (aleph0_le_rank_padic p (L := L))

/-- Any algebraically closed extension `K` of `ℚ_[p]` contains an `L`-linearly independent
`N`-tuple over every finite extension `L` of `ℚ_[p]`. -/
theorem exists_linearIndependent_padic (N : ℕ) : ∃ b : Fin N → K, LinearIndependent L b := by
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact exists_linearIndependent_of_valuation (L := L) Padic.mulValuation (x := (p : ℚ_[p]))
    (by simp [Padic.mulValuation, hp₀]) (by simp [Padic.mulValuation, hp₀, ← WithZero.exp_zero]) N

end Padic

end IsAlgClosed
