/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.RamificationInertia.Tower
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.NumberTheory.NumberField.Ideal.Norm

/-!
# Ramification indices and inertia degrees in an extension of number fields

A consequence of the general ramification bounds for the rings of integers of number fields.
`TauCeti.NumberTheory.RamificationInertia.Tower` states it for a finite flat extension of
domains; here it is transported to the fields themselves, so the bound is `[F : K]` rather than
the rank of `𝓞 F` over `𝓞 K`.

For an extension `F / K` of number fields, a prime `P` of `𝓞 F` above an ideal `v` of `𝓞 K` with
full residue degree `[F : K]` already has the absolute norm of `v 𝓞 F`, so `v 𝓞 F = P`: the
ideal `v` stays prime in `F`.

## Main results

* `Ideal.ramificationIdx_le_finrank_of_numberField`: for a prime `𝔔` of `𝓞 F` in an extension
  `F / K` of number fields, `e(𝔔 / 𝓞 K) ≤ [F : K]`.
* `Ideal.ramificationIdx_eq_finrank_iff_tower`: total ramification in a finite tower is
  equivalent to total ramification in both steps.
* `Ideal.finrank_eq_one_of_ramificationIdx_eq_finrank`: in a tower `K ≤ E ≤ B`, a
  prime of `𝓞 B` with `e(𝔔 / 𝓞 E) = [B : K]` — the full tower degree, not merely `[B : E]` —
  forces `[E : K] = 1`.
* `Ideal.map_algebraMap_eq_of_inertiaDeg_eq_finrank`: for an extension `F / K` of number fields,
  an ideal `v` of `𝓞 K` with a prime above it of full residue degree `[F : K]` generates that
  prime.
* `Ideal.inertiaDeg_map_of_isPrime_map`: conversely, if a prime `v` of `𝓞 K` stays prime in `F`,
  then `v 𝓞 F` has residue degree `[F : K]` over `v`.
-/

public section

open scoped NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

-- Source. Both declarations are recovered from the retired PR #5538, at commit
-- 70421db267d9bd6252256f873d27e99e739a931c.

/-- **A relative ramification index is at most the degree of the extension.** For a prime `𝔔` of
`𝓞 F` in an extension `F / K` of number fields, `e(𝔔 / 𝓞 K) ≤ [F : K]`.

It is the number-field form of `TauCeti.RamificationInertia.ramificationIdx_le_finrank`, whose
bound is the rank of `𝓞 F` over `𝓞 K`; the two agree, and this is the one a caller holding a field
extension can use directly. Only the top field needs a number-field hypothesis. -/
theorem _root_.Ideal.ramificationIdx_le_finrank_of_numberField {F : Type*} [Field F]
    [NumberField F] [Algebra K F] (𝔔 : Ideal (𝓞 F)) [𝔔.IsPrime] :
    𝔔.ramificationIdx (𝓞 K) ≤ Module.finrank K F := by
  have : CharZero K := RingHom.charZero (algebraMap K F)
  have : NumberField K := NumberField.of_tower ℚ F K
  -- The fundamental identity `∑ eᵢ fᵢ = [F : K]` bounds each `eᵢ`, and `[𝓞 F : 𝓞 K] = [F : K]`.
  exact (TauCeti.RamificationInertia.ramificationIdx_le_finrank (𝓞 K) 𝔔).trans_eq
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F).symm

/-- Total ramification in a finite tower is equivalent to total ramification in both steps,
at the given prime and its contraction. The intermediate extensions need not be Galois. -/
theorem _root_.Ideal.ramificationIdx_eq_finrank_iff_tower {E B : Type*} [Field E] [Field B]
    [NumberField B] [Algebra K E] [Algebra E B] [Algebra K B] [IsScalarTower K E B]
    (Q : Ideal (𝓞 B)) [Q.IsPrime] :
    Q.ramificationIdx (𝓞 K) = Module.finrank K B ↔
      (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = Module.finrank K E ∧
        Q.ramificationIdx (𝓞 E) = Module.finrank E B := by
  have : CharZero E := (algebraMap E B).charZero
  have : NumberField E := NumberField.of_tower ℚ B E
  have : CharZero K := (algebraMap K B).charZero
  have : NumberField K := NumberField.of_tower ℚ B K
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : Module.Finite E B := Module.Finite.of_restrictScalars_finite ℚ E B
  have : (Q.under (𝓞 E)).IsPrime := ‹Q.IsPrime›.comap _
  have : Q.LiesOver (Q.under (𝓞 E)) := ⟨rfl⟩
  rw [Ideal.ramificationIdx_tower (Q.under (𝓞 E)) Q, ← Module.finrank_mul_finrank K E B]
  exact mul_eq_mul_iff_eq_and_eq_of_pos'
    ((Q.under (𝓞 E)).ramificationIdx_le_finrank_of_numberField (K := K))
    (Q.ramificationIdx_le_finrank_of_numberField (K := E)) Module.finrank_pos
    (Ideal.ramificationIdx_pos _ _)

/-- **A relative ramification index equal to the full tower degree leaves no room for an
intermediate field.** In a tower `K ≤ E ≤ B`, a prime `𝔔` of `𝓞 B` with
`e(𝔔 / 𝓞 E) = [B : K]` forces `[E : K] = 1`.

Only `B` needs a number-field hypothesis; `K` and `E` are arbitrary fields. The action of `K` on
`B` need only be a module structure compatible with the tower.

The hypothesis is stronger than total ramification of `B / E`, which asks only
`e(𝔔 / 𝓞 E) = [B : E]`; here the index must reach the degree of the *whole* tower. That is what a
"no proper intermediate field" argument supplies, and what collapses the bottom step. -/
theorem _root_.Ideal.finrank_eq_one_of_ramificationIdx_eq_finrank {K : Type*} [Field K]
    {E B : Type*} [Field E] [Field B] [NumberField B] [Algebra K E] [Module K B]
    [Algebra E B] [IsScalarTower K E B]
    (𝔔 : Ideal (𝓞 B)) [𝔔.IsPrime]
    (he : 𝔔.ramificationIdx (𝓞 E) = Module.finrank K B) :
    Module.finrank K E = 1 := by
  -- Both lower fields embed into `B`, so they have characteristic zero and finite degree.
  have : CharZero E := RingHom.charZero (algebraMap E B)
  have : NumberField E := NumberField.of_tower ℚ B E
  have : CharZero K := RingHom.charZero (algebraMap K E)
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hb := Ideal.ramificationIdx_le_finrank_of_numberField (K := E) (F := B) 𝔔
  have hle : Module.finrank K E * Module.finrank E B ≤ 1 * Module.finrank E B := by
    rw [one_mul, Module.finrank_mul_finrank K E B, ← he]; exact hb
  exact le_antisymm (Nat.le_of_mul_le_mul_right hle Module.finrank_pos) Module.finrank_pos

end TauCeti.NumberField

namespace Ideal

open Module NumberField

/-- An ideal `v` of `𝓞 K` stays prime in an extension `F` of number fields as soon as some prime
`P` of `𝓞 F` above it has residue degree `[F : K]` over `v`: then `v 𝓞 F = P`. -/
theorem map_algebraMap_eq_of_inertiaDeg_eq_finrank {K F : Type*} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {v : Ideal (𝓞 K)} (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver v] (hP : P.inertiaDeg (𝓞 K) = finrank K F) :
    v.map (algebraMap (𝓞 K) (𝓞 F)) = P := by
  obtain rfl | hv := eq_or_ne v ⊥
  · rw [map_bot, eq_bot_of_liesOver_bot (𝓞 K) P]
  obtain ⟨J, hJ⟩ := dvd_iff_le.mpr (map_le_iff_le_comap.mpr (P.over_def v).le)
  have hN : absNorm (v.map (algebraMap (𝓞 K) (𝓞 F))) = absNorm P := by
    rw [absNorm_algebraMap_ringOfIntegers, ← hP, absNorm_pow_inertiaDeg v P]
  have hP₀ : absNorm P ≠ 0 := by
    rw [← absNorm_pow_inertiaDeg v P]
    exact pow_ne_zero _ (absNorm_eq_zero_iff.not.mpr hv)
  rw [hJ, map_mul, Nat.mul_eq_left hP₀, absNorm_eq_one_iff] at hN
  rw [hJ, hN, mul_top]

/-- **The residue degree above an inert prime.** If a prime `v` of `𝓞 K` stays prime in an
extension `F` of number fields, then `v 𝓞 F` has residue degree `[F : K]` over `v`: its absolute
norm is both `N(v) ^ f` and `N(v) ^ [F : K]`. -/
theorem inertiaDeg_map_of_isPrime_map {K F : Type*} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (v : Ideal (𝓞 K)) [v.IsPrime]
    [(v.map (algebraMap (𝓞 K) (𝓞 F))).IsPrime] :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).inertiaDeg (𝓞 K) = finrank K F := by
  obtain rfl | hv := eq_or_ne v ⊥
  · rw [map_bot, inertiaDeg_bot_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F]
  have := IsPrime.isMaximal ‹_› hv
  have : (v.map (algebraMap (𝓞 K) (𝓞 F))).LiesOver v :=
    ⟨(comap_map_eq_self_of_isMaximal _ IsPrime.ne_top').symm⟩
  have h := absNorm_pow_inertiaDeg v (v.map (algebraMap (𝓞 K) (𝓞 F)))
  rw [absNorm_algebraMap_ringOfIntegers] at h
  exact Nat.pow_right_injective (Nat.one_lt_iff_ne_zero_and_ne_one.2
    ⟨absNorm_eq_zero_iff.not.2 hv, absNorm_eq_one_iff.not.2 IsPrime.ne_top'⟩) h

end Ideal
