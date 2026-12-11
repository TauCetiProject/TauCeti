/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level

/-!
# Trivial reduction under conjugation of finite ideles

Conjugation transports the principal-unit condition from a place to its conjugate.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

/-- The conjugate of an integral finite idele reduces to `1` at `w` exactly when the
original idele reduces to `1` at the conjugate place. -/
theorem integralUnitsReduction_star_eq_one_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (a : integralUnits (𝓞 E) E) :
    w.integralUnitsReduction (star a) = 1 ↔
      w.conjPlace.integralUnitsReduction a = 1 := by
  rw [integralUnitsReduction_eq_one_iff, integralUnitsReduction_eq_one_iff]
  have h := valued_star_apply ((a.val : FiniteAdeleRing (𝓞 E) E) - 1) w
  simp only [star_sub, star_one, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply] at h
  simpa only [coe_unitsProj_apply, coe_star_integralUnits, Units.coe_star] using
    Iff.of_eq (congrArg (· ≤ WithZero.exp (-1)) h)

/-- The conjugate of a local integral unit embedded at `v` reduces to `1` away from
`v.conjPlace`. -/
theorem integralUnitsReduction_star_integralUnitsOfAdicCompletion_of_ne
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) {v : HeightOneSpectrum (𝓞 E)} (h : w ≠ v.conjPlace)
    (u : (v.adicCompletionIntegers E).unitGroup) :
    w.integralUnitsReduction (star (integralUnitsOfAdicCompletion E v u)) = 1 :=
  (w.integralUnitsReduction_star_eq_one_iff _).mpr
    (w.conjPlace.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne
      ((Function.Involutive.eq_iff conjPlace_conjPlace).not.mpr h) u)

end IsDedekindDomain.HeightOneSpectrum
