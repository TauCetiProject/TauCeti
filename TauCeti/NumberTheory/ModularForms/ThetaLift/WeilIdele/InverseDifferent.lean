/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The inverse different of the finite Weil idele

Let `σ` be an automorphism of a number field `E` and let `α` be the finite Weil idele that inverts
`x` at the primes containing `β` (`TauCeti.GlobalNumberFields.finiteWeilIdele`). Suppose that
`δ * x` generates the absolute different `𝔇`, that `x` is associated to `σ x`, that `β` and `σ β`
are coprime, and that every prime containing `x` contains `β` or `σ β`. Then
`(-1/δ) α σ(α) Ô = 𝔇⁻¹ Ô`, that is, the fractional ideal of `-δ⁻¹ α σ(α)` is the trace dual of
`𝓞 E` (`RingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map`). Without the
support hypothesis this fails: for `β = 1` no prime is selected and `α = 1`.

For a CM field and complex conjugation this is the inverse-different identity
`ord_w(j α (conj α)) = -ord_w(𝔇)` with `j = -δ⁻¹` required of the idele in Weil data, the field
`TauCeti.WeilData.spanSingleton_mul_toFractionalIdeal`
(`TauCeti.GlobalNumberFields.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_star`). The
sign does not change the ideal; it is kept so that the statement matches that field.

The normalization is that of `New.Parameters.v_weilData_j_mul_alpha_mul_star` in
`grh/src/New/Derivatives/Field/WeilData.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).

Adapted from Tau Ceti PR #48445 by sqrt-of-2.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {β x δ : 𝓞 E}

/-- If `δ * x` generates the absolute different, `x` is associated to its image under `σ`, `β`
and `σ β` are coprime, and every prime containing `x` contains `β` or `σ β`, then `-δ⁻¹` times
the fractional ideal of the finite Weil idele and its image under `σ` is the inverse different. -/
theorem _root_.RingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map
    (σ : E ≃+* E) (hx : x ≠ 0) (hβ : IsCoprime β (RingOfIntegers.mapRingEquiv σ β))
    (hassoc : Associated x (RingOfIntegers.mapRingEquiv σ x))
    (hsupport : ∀ w : HeightOneSpectrum (𝓞 E), x ∈ w.asIdeal →
      β ∈ w.asIdeal ∨ RingOfIntegers.mapRingEquiv σ β ∈ w.asIdeal)
    (hD : differentIdeal ℤ (𝓞 E) = Ideal.span {δ * x}) :
    FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) *
        (toFractionalIdeal (finiteWeilIdele E β hx *
          Units.map (finiteAdeleEquiv E E σ).toMonoidHom (finiteWeilIdele E β hx)) :
          FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual ℤ ℚ 1 := by
  -- The product with the principal idele of `x` is an integral unit, so has trivial ideal.
  have hI : (toFractionalIdeal (finiteWeilIdele E β hx *
      Units.map (finiteAdeleEquiv E E σ).toMonoidHom (finiteWeilIdele E β hx)) :
        FractionalIdeal (𝓞 E)⁰ E) = (FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E))⁻¹ := by
    have h := σ.finiteWeilIdele_mul_map_mul_mem_integralUnits hx hβ hassoc hsupport
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, toFractionalIdeal_unitEmbedding,
      ← eq_inv_iff_mul_eq_one] at h
    rw [h, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, Units.val_mk0]
  have hD' : FractionalIdeal.spanSingleton (𝓞 E)⁰ ((δ : E) * x) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    have h := coeIdeal_differentIdeal (B := 𝓞 E) ℤ ℚ E
    rwa [hD, FractionalIdeal.coeIdeal_span_singleton, map_mul] at h
  have hsign : FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ ((δ : E)⁻¹) :=
    FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩
  rw [hI, hsign, FractionalIdeal.spanSingleton_inv, ← map_mul,
    ← mul_inv, ← FractionalIdeal.spanSingleton_inv, hD', inv_inv]

/-- If `δ * x` generates the absolute different of a CM field, `x` is associated to its
conjugate, `β` is coprime to its conjugate, and every prime containing `x` contains `β` or its
conjugate, then `-δ⁻¹` times the fractional ideal of the finite Weil idele and its conjugate is
the inverse different. -/
theorem spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_star [IsCMField E]
    (hx : x ≠ 0) (hβ : IsCoprime β (ringOfIntegersComplexConj E β))
    (hassoc : Associated x (ringOfIntegersComplexConj E x))
    (hsupport : ∀ w : HeightOneSpectrum (𝓞 E), x ∈ w.asIdeal →
      β ∈ w.asIdeal ∨ ringOfIntegersComplexConj E β ∈ w.asIdeal)
    (hD : differentIdeal ℤ (𝓞 E) = Ideal.span {δ * x}) :
    FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) *
        (toFractionalIdeal (finiteWeilIdele E β hx * star (finiteWeilIdele E β hx)) :
          FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual ℤ ℚ 1 := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact (complexConj E).toRingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map
    hx hβ hassoc hsupport hD

end TauCeti.GlobalNumberFields
