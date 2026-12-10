/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.LubinTateEquation.Scaling
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Lubin–Tate parameter scaling over `ℂ_p`

Over the completed algebraic closure of `ℚ_p`, a Lubin–Tate equation with initial nonlinear
term of degree `q = p^f` and no further terms below degree `2q - 1` admits an integral
normalized rescaling. Its reduction modulo `π` is the series with terms exactly in degrees
`q^j`. This identifies the scale and the first nonzero degrees of the reduced parameter, as
needed when estimating Taylor coefficients in a formal parameter.
-/

public section

namespace PowerSeries

/-- Suppose `T(π X) = F(T)` with `T = X + ⋯` and `F = π X + b X^q + O(X^(2q-1))`, where
`q = p^f`, `f ≠ 0`, and `b` is a unit. If `π` has norm less than one and divides `p`,
there is a scale `c` with `‖c‖^(q-1) = ‖π‖`. The normalized series `T(c X)/c` is integral and
is congruent to `∑ⱼ X^(q^j)` modulo `π`. -/
theorem exists_rescale_eq_and_C_dvd_sub_sumXPowPow {p : ℕ} [Fact p.Prime] {f : ℕ}
    (hf : f ≠ 0) {π : 𝓞_ℂ_[p]} (hπ : ‖(π : ℂ_[p])‖ < 1)
    (hπp : π ∣ (p : 𝓞_ℂ_[p])) (b : 𝓞_ℂ_[p]ˣ) {T : ℂ_[p]⟦X⟧}
    (hT₀ : constantCoeff T = 0) (hT₁ : coeff 1 T = 1) (H : 𝓞_ℂ_[p]⟦X⟧)
    (hT : rescale (π : ℂ_[p]) T =
      (C π * X + C (b : 𝓞_ℂ_[p]) * X ^ (p ^ f) + X ^ (2 * (p ^ f - 1) + 1) * H).subst T) :
    ∃ (c : 𝓞_ℂ_[p]) (Y : 𝓞_ℂ_[p]⟦X⟧),
      ‖(c : ℂ_[p])‖ ^ (p ^ f - 1) = ‖(π : ℂ_[p])‖ ∧
      rescale (c : ℂ_[p]) T = C (c : ℂ_[p]) * Y.map (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ∧
      C π ∣ Y - sumXPowPow 𝓞_ℂ_[p] (p ^ f) := by
  let φ : 𝓞_ℂ_[p] →+* ℂ_[p] := algebraMap 𝓞_ℂ_[p] ℂ_[p]
  have hq : 1 < p ^ f := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  have hk : p ^ f - 1 ≠ 0 := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(φ ↑b⁻¹) * φ π)
    (n := p ^ f - 1) (by omega)
  have hb : ‖φ ↑b⁻¹‖ = 1 :=
    TauCeti.norm_map_eq_one_of_isUnit (φ := φ)
      (fun x ↦ by
        rw [ValuationSubring.algebraMap_apply]
        exact PadicComplexInt.mem_iff_norm_le_one.mp x.property) b⁻¹.isUnit
  have hnorm : ‖z‖ ^ (p ^ f - 1) = ‖(π : ℂ_[p])‖ := by
    rw [← ValuationSubring.algebraMap_apply, ← norm_pow, hz, norm_mul, norm_neg, hb, one_mul]
  have hzint : z ∈ 𝓞_ℂ_[p] := PadicComplexInt.mem_iff_norm_le_one.mpr <|
    ((pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one hk).mp (by rwa [hnorm, one_pow])).le
  let c : 𝓞_ℂ_[p] := ⟨z, hzint⟩
  have hc : (b : 𝓞_ℂ_[p]) * c ^ (p ^ f - 1) = -π := by
    have hcφ : φ c = z := ValuationSubring.algebraMap_apply _ c
    have hbπ : (b : 𝓞_ℂ_[p]) * (-↑b⁻¹ * π) = -π := by simp [← mul_assoc]
    have he : φ ((b : 𝓞_ℂ_[p]) * c ^ (p ^ f - 1)) = φ (-π) := by
      simpa only [map_mul, map_pow, map_neg, hcφ, hz] using congrArg φ hbπ
    exact FaithfulSMul.algebraMap_injective 𝓞_ℂ_[p] ℂ_[p] he
  have hπm : π ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
    apply (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).mpr
    rw [← NNReal.coe_lt_coe, PadicComplex.valuation_coe]
    exact hπ
  have hπ₀ : π ≠ 0 := by
    rintro rfl
    simp [zero_dvd_iff, (Fact.out : p.Prime).ne_zero] at hπp
  have hπreg : IsLeftRegular (φ π) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      ((map_ne_zero_iff φ (FaithfulSMul.algebraMap_injective _ _)).mpr hπ₀)
  have hkp : p ^ f - 1 + 1 = p ^ f := by omega
  obtain ⟨Y, hY, hY₀, _, hYπ⟩ := exists_map_eq_and_C_dvd_sub_pow_sub_X_of_rescale_eq
    hπm hπreg hc hT₀ hT₁ H (by simpa only [hkp, ValuationSubring.algebraMap_apply] using hT)
  rw [hkp] at hYπ
  refine ⟨c, Y, hnorm, ?_, C_dvd_sub_sumXPowPow_of_C_dvd_sub_pow_sub_X hπp hf hY₀ hYπ⟩
  simpa only [ValuationSubring.algebraMap_apply] using hY

end PowerSeries
