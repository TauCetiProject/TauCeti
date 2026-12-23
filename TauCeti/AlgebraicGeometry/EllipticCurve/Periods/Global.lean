/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.DiscriminantIdeal
public import TauCeti.AlgebraicGeometry.EllipticCurve.Periods.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
* `WeierstrassCurve.abs_norm_Δ_smul_rpow`: a change of variables with scaling factor `u`
  multiplies `|N_{K/ℚ}(Δ_W)| ^ (1/12)` by `|N_{K/ℚ} u|⁻¹`.
* `WeierstrassCurve.globalPeriod_smul`: it is invariant under a change of variables.
* `WeierstrassCurve.globalPeriod_eq_prod_of_isGlobalMinimal`: for a globally minimal equation it
  is the product of the local periods.
* `WeierstrassCurve.prod_localPeriod_le_globalPeriod` and
  `WeierstrassCurve.globalPeriod_eq_prod_iff`: for an integral equation it is at least the product
  of the local periods, with equality exactly when the equation is globally minimal.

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

omit [W.IsElliptic] in
/-- **The twelfth root of the norm of the discriminant under a change of variables**: since
`Δ(C • W) = u⁻¹² Δ(W)`, a change of variables with scaling factor `u` multiplies
`|N_{K/ℚ}(Δ_W)| ^ (1/12)` by `|N_{K/ℚ} u|⁻¹`. -/
theorem abs_norm_Δ_smul_rpow (C : VariableChange K) :
    |(Algebra.norm ℚ (C • W).Δ : ℝ)| ^ (1 / 12 : ℝ) =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ * |(Algebra.norm ℚ W.Δ : ℝ)| ^ (1 / 12 : ℝ) := by
  have hΔ : |(Algebra.norm ℚ (C • W).Δ : ℝ)| =
      |(Algebra.norm ℚ (C.u : K) : ℝ)|⁻¹ ^ 12 * |(Algebra.norm ℚ W.Δ : ℝ)| := by
    simp [variableChange_Δ, Algebra.norm_inv, abs_mul, abs_pow, abs_inv]
  rw [hΔ, Real.mul_rpow (by positivity) (abs_nonneg _), one_div,
    ← Nat.cast_ofNat (R := ℝ) (n := 12), Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

/-- **The global period is invariant under a change of variables**, so it is an invariant of the
curve and not of the equation presenting it. -/
@[simp]
theorem globalPeriod_smul (C : VariableChange K) : (C • W).globalPeriod = W.globalPeriod := by
  simp only [globalPeriod_def, prod_localPeriod_smul, minimalDiscriminantIdeal_smul,
    Real.div_rpow (abs_nonneg _) (Nat.cast_nonneg _), abs_norm_Δ_smul_rpow]
  field_simp

/-- **For a globally minimal equation the global period is the product of the local periods**:
the minimal discriminant ideal then has ideal norm `|N_{K/ℚ}(Δ_W)|`
(`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal`), so the correction factor
is `1`. -/
theorem globalPeriod_eq_prod_of_isGlobalMinimal (h : IsGlobalMinimal (𝓞 K) W) :
    W.globalPeriod = ∏ v : InfinitePlace K, W.localPeriod v := by
  have hnorm : (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ) =
      |(Algebra.norm ℚ W.Δ : ℝ)| := by
    exact_mod_cast congrArg ((↑) : ℚ → ℝ) (absNorm_minimalDiscriminantIdeal_of_isGlobalMinimal h)
  have hpos : 0 < |(Algebra.norm ℚ W.Δ : ℝ)| := by
    rw [← hnorm]
    exact Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  rw [globalPeriod_def, hnorm, div_self hpos.ne', Real.one_rpow, one_mul]

/-- The correction factor `|N_{K/ℚ}(Δ_W)| / N(𝔇_{E/K})` of an integral equation is at least `1`. -/
private theorem one_le_abs_norm_Δ_div_absNorm [IsIntegral (𝓞 K) W] :
    1 ≤ |(Algebra.norm ℚ W.Δ : ℝ)| / (Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) : ℝ) := by
  rw [one_le_div (Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W))]
  exact_mod_cast absNorm_minimalDiscriminantIdeal_le

/-- **For an integral equation the global period is at least the product of the local periods**:
the minimal discriminant ideal divides the ideal generated by the discriminant, so the correction
factor is at least `1`. -/
theorem prod_localPeriod_le_globalPeriod [IsIntegral (𝓞 K) W] :
    ∏ v : InfinitePlace K, W.localPeriod v ≤ W.globalPeriod := by
  rw [globalPeriod_def]
  exact le_mul_of_one_le_left (Finset.prod_pos fun v _ ↦ W.localPeriod_pos v).le
    (Real.one_le_rpow W.one_le_abs_norm_Δ_div_absNorm (by norm_num))

/-- **Among integral equations, the global period is the product of the local periods exactly for
the globally minimal ones**: equality says that the correction factor is `1`, that is, that the
minimal discriminant ideal has absolute norm `|N_{K/ℚ}(Δ_W)|`
(`WeierstrassCurve.absNorm_minimalDiscriminantIdeal_eq_iff_isGlobalMinimal`). -/
theorem globalPeriod_eq_prod_iff [IsIntegral (𝓞 K) W] :
    W.globalPeriod = ∏ v : InfinitePlace K, W.localPeriod v ↔ IsGlobalMinimal (𝓞 K) W := by
  have hN : (0 : ℝ) < Ideal.absNorm (minimalDiscriminantIdeal (𝓞 K) W) :=
    Nat.cast_pos.mpr (absNorm_minimalDiscriminantIdeal_pos (𝓞 K) W)
  have hx := zero_le_one.trans W.one_le_abs_norm_Δ_div_absNorm
  -- The correction factor is `x ^ (1/12)` with `x ≥ 0`, which is `1` exactly when `x = 1`.
  rw [← absNorm_minimalDiscriminantIdeal_eq_iff_isGlobalMinimal, globalPeriod_def,
    mul_eq_right₀ (Finset.prod_pos fun v _ ↦ W.localPeriod_pos v).ne',
    one_div, Real.rpow_inv_eq hx zero_le_one (by norm_num), Real.one_rpow,
    div_eq_one_iff_eq hN.ne', eq_comm]
  exact_mod_cast Iff.rfl

end WeierstrassCurve
