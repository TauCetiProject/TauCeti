/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Periods.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Norm

/-!
# The global period of an elliptic curve over a number field

Let `W` be an elliptic Weierstrass equation over a number field `K`, with minimal discriminant
ideal `𝔇_{E/K}` (`WeierstrassCurve.minimalDiscriminantIdeal`). The **global period** is

`Ω(E/K) = |N_{K/ℚ}(Δ_W) / N(𝔇_{E/K})| ^ (1/12) · ∏_v Ω_v(W)`,

the product over all infinite places `v` of `K` (each complex place once) of the local periods
`WeierstrassCurve.localPeriod`, corrected by the twelfth root of the norm of the discriminant of
the equation over that of the minimal discriminant ideal. It is the period entering the
Birch–Swinnerton-Dyer formula over `K`.

The individual local periods depend on the equation, and so does their product: a change of
variables with scaling factor `u` multiplies it by `|N_{K/ℚ} u|`
(`WeierstrassCurve.prod_localPeriod_smul`). It multiplies `Δ_W` by `u⁻¹²`, so the norm of `Δ_W`
by `N_{K/ℚ}(u)⁻¹²`, and leaves `𝔇_{E/K}` alone (`WeierstrassCurve.minimalDiscriminantIdeal_smul`);
the correction factor thus changes by `|N_{K/ℚ} u|⁻¹`, and the global period is an invariant of the
curve (`WeierstrassCurve.globalPeriod_smul`). For a globally minimal equation `𝔇_{E/K} = (Δ_W)`
(`WeierstrassCurve.minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal`), whose ideal norm is
`|N_{K/ℚ}(Δ_W)|` (`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`), so
there the correction is `1` and the global period is the product of the local periods
(`WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`).

## Main definitions

* `WeierstrassCurve.globalPeriod`: the global period `Ω(E/K)`.

## Main results

* `WeierstrassCurve.globalPeriod_pos`: the global period is positive.
* `WeierstrassCurve.globalPeriod_smul`: it is invariant under a change of variables.
* `WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`: for a globally minimal
  equation the minimal discriminant ideal has absolute norm `|N_{K/ℚ}(Δ_W)|`.
* `WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`: for a globally minimal equation it
  is the product of the local periods.

## References

* The LMFDB Collaboration, *The L-functions and modular forms database*, https://www.lmfdb.org:
  the global period of an elliptic curve over a number field and its correction by the minimal
  discriminant.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VIII.8: the minimal discriminant ideal.
-/

public section

open NumberField

namespace WeierstrassCurve

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The **global period** `Ω(E/K)` of an elliptic equation `W` over a number field `K`: the
product of the local periods at all infinite places, multiplied by the twelfth root of
`|N_{K/ℚ}(Δ_W)| / N(𝔇_{E/K})`, where `𝔇_{E/K}` is the minimal discriminant ideal. It does not
depend on the equation (`WeierstrassCurve.globalPeriod_smul`). -/
noncomputable def globalPeriod : ℝ :=
  (|(Algebra.norm ℚ W.Δ : ℝ)| / (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ)) ^
      (1 / 12 : ℝ) *
    ∏ v : InfinitePlace K, W.localPeriod v

/-- The defining formula of the global period. -/
theorem globalPeriod_def :
    W.globalPeriod =
      (|(Algebra.norm ℚ W.Δ : ℝ)| / (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ)) ^
          (1 / 12 : ℝ) *
        ∏ v : InfinitePlace K, W.localPeriod v :=
  (rfl)

/-- **The global period is positive.** -/
theorem globalPeriod_pos : 0 < W.globalPeriod := by
  have hΔ : (Algebra.norm ℚ W.Δ : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr W.isUnit_Δ.ne_zero)
  have hN : (0 : ℝ) < Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) :=
    Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  rw [globalPeriod_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hΔ) hN) _)
    (Finset.prod_pos fun v _ ↦ W.localPeriod_pos v)

/-- **The global period is invariant under a change of variables**, so it is an invariant of the
curve and not of the equation presenting it. -/
@[simp]
theorem globalPeriod_smul (C : VariableChange K) : (C • W).globalPeriod = W.globalPeriod := by
  set n : ℝ := |(Algebra.norm ℚ (C.u : K) : ℝ)| with hn
  have hn0 : 0 < n :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr C.u.ne_zero))
  -- The norm of the discriminant changes by `N(u)⁻¹²`, so its twelfth root by `|N(u)|⁻¹`.
  have hΔ : |(Algebra.norm ℚ (C • W).Δ : ℝ)| = n⁻¹ ^ 12 * |(Algebra.norm ℚ W.Δ : ℝ)| := by
    simp [variableChange_Δ, Algebra.norm_inv, abs_mul, hn]
  have h12 : (n⁻¹ ^ 12) ^ (1 / 12 : ℝ) = n⁻¹ := by
    rw [one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast (n := 12) (inv_nonneg.mpr hn0.le) (by norm_num)
  rw [globalPeriod_def, globalPeriod_def, prod_localPeriod_smul, minimalDiscriminantIdeal_smul,
    hΔ, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), h12, ← hn]
  field_simp

/-- **For a globally minimal equation the minimal discriminant ideal has absolute norm
`|N_{K/ℚ}(Δ_W)|`**: the ideal is then generated by the discriminant
(`WeierstrassCurve.minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal`). -/
theorem absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal (h : IsGlobalMinimal (𝓞 K) W) :
    (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℚ) = |Algebra.norm ℚ W.Δ| := by
  have := h.isIntegral
  obtain ⟨d, hd⟩ := Δ_integral_of_isIntegral (𝓞 K) W
  rw [minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal h hd, Ideal.absNorm_span_singleton, ← hd,
    ← RingOfIntegers.coe_eq_algebraMap, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs]

/-- **For a globally minimal equation the global period is the product of the local periods**:
the minimal discriminant ideal then has ideal norm `|N_{K/ℚ}(Δ_W)|`
(`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`), so the correction factor
is `1`. -/
theorem globalPeriod_eq_prod_of_isGlobalMinimal (h : IsGlobalMinimal (𝓞 K) W) :
    W.globalPeriod = ∏ v : InfinitePlace K, W.localPeriod v := by
  have hnorm : (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ) =
      |(Algebra.norm ℚ W.Δ : ℝ)| := by
    exact_mod_cast congrArg ((↑) : ℚ → ℝ) (absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal W h)
  have hpos : 0 < |(Algebra.norm ℚ W.Δ : ℝ)| := by
    rw [← hnorm]
    exact Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  rw [globalPeriod_def, hnorm, div_self hpos.ne', Real.one_rpow, one_mul]

end WeierstrassCurve
