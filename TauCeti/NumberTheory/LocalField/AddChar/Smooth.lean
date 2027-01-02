/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.FieldTheory.Finite.Card
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Coefficient rings of nontrivial smooth additive characters of a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, a power of the prime `p`.
The values of a smooth additive character `ψ` of `F` have `p`-power order, because `p ^ n * x` tends
to `0`. An element `ζ` of `p`-power order of a commutative ring `A` is `1` modulo every maximal
ideal that contains `p`. So if `ψ x - 1` is a unit in `A` for some `x`, then `p` and `q` are units
in `A`. In particular, over a field of characteristic `p` every smooth additive character of `F` is
trivial.

## Main results

* `TauCeti.IsSmoothCharacter.isUnit_natCard_residueField`: `q` is a unit in `A` if `ψ x - 1` is.
-/

public section

open Filter Topology
open scoped ValuativeRel

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type*} [CommRing A]

/-- Let `ψ` be a smooth additive character of a nonarchimedean local field `F` with values in the
units of a commutative ring `A`. If `ψ x - 1` is a unit in `A` for some `x`, then so is the order of
the residue field of `F`. -/
theorem IsSmoothCharacter.isUnit_natCard_residueField {ψ : AddChar F Aˣ}
    (hψ : IsSmoothCharacter ψ.toMonoidHom) {x : F} (hx : IsUnit ((ψ x : A) - 1)) :
    IsUnit (Nat.card 𝓀[F] : A) := by
  rw [FiniteField.isUnit_natCast_natCard_iff]
  set p := ringChar 𝓀[F]
  have hpp : p.Prime := CharP.char_prime_of_ne_zero 𝓀[F] (CharP.char_ne_zero_of_finite 𝓀[F] p)
  -- Since `p ^ n * x` tends to `0`, the value `ψ x` has order a power of `p`.
  have hv : ValuativeRel.valuation F (p : F) < 1 := by
    have h : (p : 𝒪[F]) ∈ 𝓂[F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one] at h
    simpa using h
  have ht : Tendsto (fun n : ℕ ↦ (p : F) ^ n * x) atTop (𝓝 0) := by
    simpa using (isTopologicallyNilpotent_of_valuation_lt_one hv).mul_const x
  have hker : ∀ᶠ y in 𝓝 (0 : F), ψ y = 1 :=
    (isSmoothCharacter_iff.1 hψ).mem_nhds (one_mem ψ.toMonoidHom.ker)
  obtain ⟨n, hn⟩ := (ht.eventually hker).exists
  have hpow : (ψ x : A) ^ p ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, hn,
      Units.val_one]
  -- So `(ψ x - 1) ^ (p ^ n)` is a multiple of `p`.
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hpp ((ψ x : A) - 1) 1 n
  rw [sub_add_cancel, hpow, one_pow, mul_assoc, mul_assoc] at hr
  refine isUnit_of_dvd_unit ?_ (hx.pow (p ^ n))
  exact ⟨-(((ψ x : A) - 1) * (1 * r)), by linear_combination -hr⟩

end TauCeti
