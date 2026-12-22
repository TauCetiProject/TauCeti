/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing

import Mathlib.RingTheory.Localization.Integral

/-!
# Specializations that factor through the fraction field

The coefficient ring `R = ℤ[v, v⁻¹, (vⁿ - 1)⁻¹ : n > 0]` of the localized Serre presentation
specializes at every generic parameter `q` of a field `K`
(`TauCeti.SerreCoefficientRing.specialize`): `q` need only be nonzero and not a root of unity. This
file shows that the specialization extends to the fraction field `ℚ(v)` of `R` exactly when `q` is
transcendental over `ℤ`. In particular it never does in positive characteristic, nor at an algebraic
number. So `R → 𝔽_p(t)`, `v ↦ t`, for a prime `p`, and `R → ℚ`, `v ↦ 2`, are specializations of
`R` which do not come from a map of fields `ℚ(v) → K`. These are the last checks of §1.3a of the
roadmap QuantumEnvelopingAlgebras: statements about the Serre presentation at such `q` need the
ring `R` and do not follow from statements over `ℚ(v)` by base change.

## Main results

* `Transcendental.isGenericQuantumParameter`: a transcendental element is a generic parameter.
* `TauCeti.SerreCoefficientRing.exists_comp_algebraMap_eq_specialize_iff`: the specialization at `q`
  extends to the fraction field exactly when `q` is transcendental over `ℤ`.
* `RatFunc.exists_ringHom_apply_X_eq_iff`: the same criterion for maps `ℚ(v) → K` with `v ↦ q`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33 (the parameter `v` transcendental or not a root of unity).
-/

public section

open Polynomial

/-- An element of a field which is transcendental over some commutative ring is a generic quantum
parameter: it is not zero and not a root of unity. -/
theorem Transcendental.isGenericQuantumParameter {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {q : K} (hq : Transcendental k q) : TauCeti.IsGenericQuantumParameter q := by
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  refine TauCeti.isGenericQuantumParameter_iff.mpr
    ⟨fun h => hq (h ▸ isAlgebraic_zero), fun n hn h => hq ⟨X ^ n - C 1, ?_, by simp [h]⟩⟩
  exact X_pow_sub_C_ne_zero hn 1

/-- No element of a ring of positive characteristic is transcendental over `ℤ`. -/
theorem CharP.not_transcendental_int {K : Type*} [Ring K] (p : ℕ) [CharP K p] (hp : p ≠ 0) (q : K) :
    ¬ Transcendental ℤ q :=
  fun h => h ⟨C (p : ℤ), by simpa using hp, by simp⟩

/-- For a field `K` and `q ∈ K`, there is a map of fields `ℚ(v) → K` with `v ↦ q` exactly when `q`
is transcendental over `ℤ`. -/
theorem RatFunc.exists_ringHom_apply_X_eq_iff {K : Type*} [Field K] {q : K} :
    (∃ g : RatFunc ℚ →+* K, g RatFunc.X = q) ↔ Transcendental ℤ q := by
  constructor
  · rintro ⟨g, rfl⟩
    have h : (aeval (R := ℤ) (g RatFunc.X) : ℤ[X] →+* K) =
        (g.comp (algebraMap ℚ[X] (RatFunc ℚ))).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
      Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)
    rw [transcendental_iff_injective]
    have hinj : Function.Injective
        ((g.comp (algebraMap ℚ[X] (RatFunc ℚ))).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) :=
      (g.injective.comp (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).comp
        (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    rw [← h] at hinj
    exact hinj
  · intro hq
    have : CharZero K := by
      refine charZero_of_injective_algebraMap (R := ℤ) fun a b hab => ?_
      exact Polynomial.C_injective (transcendental_iff_injective.1 hq (by simpa using hab))
    have hq' : Transcendental ℚ q := fun h => hq ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 h)
    refine ⟨IsFractionRing.lift (A := ℚ[X]) (g := (aeval q : ℚ[X] →ₐ[ℚ] K).toRingHom)
      (transcendental_iff_injective.1 hq'), ?_⟩
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp

namespace TauCeti.SerreCoefficientRing

/-- **The specialization at `q` extends to the fraction field of the coefficient ring exactly when
`q` is transcendental over `ℤ`.** -/
theorem exists_comp_algebraMap_eq_specialize_iff (F : Type*) [Field F]
    [Algebra SerreCoefficientRing F] [IsFractionRing SerreCoefficientRing F]
    {K : Type*} [Field K] {q : K} (hq : IsGenericQuantumParameter q) :
    (∃ g : F →+* K, g.comp (algebraMap SerreCoefficientRing F) = (specialize hq).toRingHom) ↔
      Transcendental ℤ q := by
  rw [← specialize_injective_iff hq]
  constructor
  · rintro ⟨g, hg⟩
    have h := g.injective.comp (IsFractionRing.injective SerreCoefficientRing F)
    rw [← RingHom.coe_comp, hg] at h
    exact h
  · intro h
    exact ⟨IsFractionRing.lift (A := SerreCoefficientRing) (g := (specialize hq).toRingHom) h,
      RingHom.ext fun x => IsFractionRing.lift_algebraMap (g := (specialize hq).toRingHom) h x⟩

/-- For a prime `p`, the variable of `𝔽_p(t)` is a generic parameter, so that the coefficient ring
specializes there, but no map of fields `ℚ(v) → 𝔽_p(t)` sends `v` to `t`. -/
theorem isGenericQuantumParameter_X_and_not_exists_ringHom (p : ℕ) [Fact p.Prime] :
    IsGenericQuantumParameter (RatFunc.X : RatFunc (ZMod p)) ∧
      ¬ ∃ g : RatFunc ℚ →+* RatFunc (ZMod p), g RatFunc.X = RatFunc.X := by
  refine ⟨(RatFunc.transcendental_X (K := ZMod p)).isGenericQuantumParameter, ?_⟩
  rw [RatFunc.exists_ringHom_apply_X_eq_iff]
  have : CharP (RatFunc (ZMod p)) p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  exact CharP.not_transcendental_int p (Fact.out : p.Prime).ne_zero _

/-- The number `2` is a generic parameter in `ℚ`, so that the coefficient ring specializes there,
but no map of fields `ℚ(v) → ℚ` sends `v` to `2`. -/
theorem isGenericQuantumParameter_two_and_not_exists_ringHom :
    IsGenericQuantumParameter (2 : ℚ) ∧ ¬ ∃ g : RatFunc ℚ →+* ℚ, g RatFunc.X = 2 := by
  refine ⟨isGenericQuantumParameter_iff.mpr ⟨two_ne_zero, fun n hn => ?_⟩, ?_⟩
  · exact (one_lt_pow₀ one_lt_two hn.ne').ne'
  · rw [RatFunc.exists_ringHom_apply_X_eq_iff]
    exact fun h => h (isAlgebraic_algebraMap (R := ℤ) (2 : ℤ))

end TauCeti.SerreCoefficientRing
