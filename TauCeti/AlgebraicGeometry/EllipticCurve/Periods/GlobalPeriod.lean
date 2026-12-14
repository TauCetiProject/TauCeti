/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Periods.LocalPeriod
-- Proof-only: the norm of an algebraic integer over `ℤ` and over `ℚ`.
import Mathlib.NumberTheory.NumberField.Norm

/-!
# The global period of an elliptic curve over a number field

Let `W` be an elliptic curve over a number field `K`. The local periods `Ω_v(W)` at the infinite
places `v` of `K` (`WeierstrassCurve.localPeriod`) depend on the equation: a change of variables
`C = (u, r, s, t)` multiplies their product by `|N_{K/ℚ}(u)|`
(`WeierstrassCurve.prod_localPeriod_variableChange`). The discriminant changes by
`Δ(C • W) = u⁻¹² Δ(W)`, so the correction factor `|N_{K/ℚ}(Δ)|^{1/12}` changes by `|N_{K/ℚ}(u)|⁻¹`,
while the minimal discriminant ideal `𝔇_{E/K}` (`WeierstrassCurve.minimalDiscriminantIdeal`) does
not change at all. The **global period**

  `Ω(E/K) = |N_{K/ℚ}(Δ_W) / N(𝔇_{E/K})|^{1/12} · ∏_v Ω_v(W)`,

the product over all infinite places of `K` (each complex place once), is therefore an invariant of
the curve and not of the equation (`WeierstrassCurve.globalPeriod_variableChange`). It is the period
that enters the Birch–Swinnerton-Dyer formula over `K`. When `W` is globally minimal, its
discriminant generates `𝔇_{E/K}`, the correction factor is `1`, and the global period is the
product of the local periods of `W` (`WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`).
Over a number field with nontrivial class group a global minimal equation need not exist, and the
correction factor is what makes the definition work for every equation.

## Main definitions

* `WeierstrassCurve.globalPeriod W`: the global period of an elliptic curve over a number field.

## Main results

* `WeierstrassCurve.globalPeriod_pos`: the global period is positive.
* `WeierstrassCurve.abs_norm_Δ_variableChange_rpow`: a change of variables `C = (u, r, s, t)`
  multiplies `|N_{K/ℚ}(Δ)|^{1/12}` by `|N_{K/ℚ}(u)|⁻¹`.
* `WeierstrassCurve.globalPeriod_variableChange`: the global period is invariant under a change of
  variables.
* `WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`: for a globally minimal equation, the
  global period is the product of the local periods.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VIII.8 and Appendix C, §16.
-/

public section

open NumberField

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The **global period** of an elliptic curve `W` over a number field `K`,

  `Ω(E/K) = |N_{K/ℚ}(Δ_W) / N(𝔇_{E/K})|^{1/12} · ∏_v Ω_v(W)`,

where `𝔇_{E/K}` is the minimal discriminant ideal and the product runs over all infinite places
`v` of `K`. It is invariant under a change of variables
(`WeierstrassCurve.globalPeriod_variableChange`), and for a globally minimal equation it is the
product of the local periods (`WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`). -/
noncomputable def globalPeriod : ℝ :=
  (|(Algebra.norm ℚ W.Δ : ℝ)| / Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W)) ^ (1 / 12 : ℝ) *
    ∏ v, W.localPeriod v

/-- The defining formula of the global period. -/
theorem globalPeriod_def :
    W.globalPeriod =
      (|(Algebra.norm ℚ W.Δ : ℝ)| / Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W)) ^
        (1 / 12 : ℝ) * ∏ v, W.localPeriod v := by
  rw [globalPeriod]

/-- **The global period is positive.** -/
theorem globalPeriod_pos : 0 < W.globalPeriod := by
  have hΔ : (Algebra.norm ℚ W.Δ : ℝ) ≠ 0 := by
    exact_mod_cast Algebra.norm_ne_zero_iff.mpr W.isUnit_Δ.ne_zero
  rw [globalPeriod_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hΔ)
    (Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W))) _)
    (Finset.prod_pos fun v _ ↦ localPeriod_pos)

omit [W.IsElliptic] in
/-- **The twelfth root of the norm of the discriminant under a change of variables**: since
`Δ(C • W) = u⁻¹² Δ(W)`, a change of variables `C = (u, r, s, t)` multiplies `|N_{K/ℚ}(Δ)|^{1/12}`
by `|N_{K/ℚ}(u)|⁻¹`. -/
theorem abs_norm_Δ_variableChange_rpow (C : VariableChange K) :
    |(Algebra.norm ℚ (C • W).Δ : ℝ)| ^ (1 / 12 : ℝ) =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ * |(Algebra.norm ℚ W.Δ : ℝ)| ^ (1 / 12 : ℝ) := by
  have hΔ : |(Algebra.norm ℚ (C • W).Δ : ℝ)| =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ ^ 12 * |(Algebra.norm ℚ W.Δ : ℝ)| := by
    simp [variableChange_Δ, Algebra.norm_inv, abs_mul, abs_pow, abs_inv]
  rw [hΔ, Real.mul_rpow (by positivity) (abs_nonneg _), one_div,
    ← Nat.cast_ofNat (R := ℝ) (n := 12), Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

/-- **The global period is an invariant of the curve**: it is unchanged by a change of variables
`C = (u, r, s, t)`. The factor `|N_{K/ℚ}(u)|` by which the product of the local periods changes is
cancelled by the change `|N_{K/ℚ}(u)|⁻¹` of `|N_{K/ℚ}(Δ)|^{1/12}`. -/
@[simp]
theorem globalPeriod_variableChange (C : VariableChange K) :
    (C • W).globalPeriod = W.globalPeriod := by
  simp only [globalPeriod_def, prod_localPeriod_variableChange, minimalDiscriminantIdeal_smul,
    Real.div_rpow (abs_nonneg _) (Nat.cast_nonneg _), abs_norm_Δ_variableChange_rpow]
  field_simp

/-- **The global period of a globally minimal equation is the product of its local periods**: the
discriminant of a globally minimal equation generates the minimal discriminant ideal, so the
correction factor `|N_{K/ℚ}(Δ) / N(𝔇_{E/K})|^{1/12}` is `1`. -/
theorem globalPeriod_eq_prod_of_isGlobalMinimal (h : IsGlobalMinimal (𝓞 K) W) :
    W.globalPeriod = ∏ v, W.localPeriod v := by
  have := h.isIntegral
  obtain ⟨d, hd⟩ := Δ_integral_of_isIntegral (𝓞 K) W
  -- `|N_{K/ℚ}(Δ)| = |N_{𝓞 K/ℤ}(d)|`, which is the norm of the ideal `(d) = 𝔇_{E/K}`.
  have hnorm : |(Algebra.norm ℚ W.Δ : ℝ)| = Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) := by
    rw [minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal h hd, Ideal.absNorm_span_singleton,
      ← hd, ← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  rw [globalPeriod_def, hnorm,
    div_self (Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)).ne',
    Real.one_rpow, one_mul]

end WeierstrassCurve
