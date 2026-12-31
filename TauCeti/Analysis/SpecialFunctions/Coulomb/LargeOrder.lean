/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.PowerSeries
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Coulomb.Ladder
import TauCeti.Analysis.SpecialFunctions.Coulomb.Origin
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.ParameterRatio
import TauCeti.Analysis.SpecificLimits.AffineRecursion

/-!
# The Coulomb waves for large order

For fixed coupling `η` and radius `ρ`, as the order `ℓ → ∞` (DLMF §33.5(iv)),

`F_ℓ(η, ρ) ∼ C_ℓ(η) ρ^{ℓ+1}`,   `G_ℓ(η, ρ) ∼ ρ^{-ℓ}/((2ℓ + 1) C_ℓ(η))` for `ρ > 0`,

and the normalising constant satisfies `C_ℓ(η) ∼ e^{-πη/2}/(2ℓ + 1)!!`. Consequently
`F_{ℓ+1}/F_ℓ ∼ ρ/(2ℓ)` and `G_{ℓ+1}/G_ℓ ∼ 2ℓ/ρ`: for `ρ ≠ 0` the regular waves decay and the
irregular waves grow factorially with the order.

The regular wave is `C_ℓ(η) ρ^{ℓ+1}` times an entire function `φ_ℓ(η, ρ)`, which tends to `1`: it is
an exponential times a Kummer function with the parameters `ℓ + 1 + iη` and `2ℓ + 2`. The
irregular wave follows from the constant value of `F_ℓ G_{ℓ+1} - F_{ℓ+1} G_ℓ` in `ρ > 0`: it gives a
first-order recursion in `ℓ` for `(2ℓ + 1) C_ℓ(η) ρ^ℓ G_ℓ(η, ρ)` with a multiplier that tends
to `0`.

## Main results

* `TauCeti.isEquivalent_coulombFComplex_atTop`, `TauCeti.isEquivalent_coulombF_atTop`:
  `F_ℓ(η, z) ∼ C_ℓ(η) z^{ℓ+1}` for every complex, respectively real, radius (DLMF 33.5.8).
* `TauCeti.isEquivalent_coulombG_atTop`: `G_ℓ(η, ρ) ∼ ρ^{-ℓ}/((2ℓ + 1) C_ℓ(η))` for `ρ > 0`
  (DLMF 33.5.8), with an equality of junk values at `ρ = 0`.
* `TauCeti.isEquivalent_coulombC_atTop`: `C_ℓ(η) ∼ e^{-πη/2}/(2ℓ + 1)!!` (DLMF 33.5.9).
* `TauCeti.isEquivalent_coulombC_succ_div_atTop`, `TauCeti.isEquivalent_coulombF_succ_div_atTop`,
  `TauCeti.isEquivalent_coulombG_succ_div_atTop`: the ratios of consecutive orders,
  `C_{ℓ+1}/C_ℓ ∼ 1/(2ℓ)`, `F_{ℓ+1}/F_ℓ ∼ ρ/(2ℓ)` and `G_{ℓ+1}/G_ℓ ∼ 2ℓ/ρ` for every real `ρ`.

## References

* *NIST Digital Library of Mathematical Functions*, [§33.5(iv)](https://dlmf.nist.gov/33.5.iv).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3, Example 4, pp. 339–340.

The asymptotic forms are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Coulomb/RhoEtaLimits/SmallParameterAndLargeOrder.lean` (`coulomb_isEquivalent_large_ell`,
`coulombC_isEquivalent_large_ell`) and `DLMF/Coulomb/OrderMinimality.lean`. The recursion for the
irregular wave is the one used there; the constant value of `F_ℓ G_{ℓ+1} - F_{ℓ+1} G_ℓ` is proved
here from the ladder relations and the behaviour at the origin.
-/

public section

noncomputable section

open Asymptotics Complex Filter Set Topology
open scoped Nat Real

namespace TauCeti

/-! ### The regular wave -/

/-- The normalized regular wave `φ_ℓ(η, z) = F_ℓ(η, z)/(C_ℓ(η) z^{ℓ+1})` tends to `1` as
`ℓ → ∞`, for every real `η` and complex `z`. -/
private theorem tendsto_coulombFReduced_nhds_one (η : ℝ) (z : ℂ) :
    Tendsto (fun ℓ : ℕ ↦ coulombFReduced ℓ η z) atTop (𝓝 1) := by
  -- The Kummer limit along the even indices `n = 2ℓ`.
  have h := ((tendsto_Gamma_mul_regularizedHGFun_singleton_exp_div_two (1 + η * I) 2
    (-2 * z * I)).comp (tendsto_id.const_mul_atTop' two_pos)).const_mul (cexp (z * I))
  rw [← exp_add, show z * I + -2 * z * I / 2 = 0 by ring, exp_zero] at h
  refine h.congr fun ℓ ↦ ?_
  rw [coulombFReduced_def, ← Gamma_nat_eq_factorial]
  simp only [Function.comp_apply, id_eq, show (2 * ℓ + 1) / 2 = ℓ by omega]
  push_cast
  ring_nf

/-- **The regular wave for large order** (DLMF 33.5.8) at complex radius: for all real `η` and
complex `z`, `F_ℓ(η, z) ∼ C_ℓ(η) z^{ℓ+1}` as `ℓ → ∞`. (At `z = 0` both sides vanish.) -/
theorem isEquivalent_coulombFComplex_atTop (η : ℝ) (z : ℂ) :
    (fun ℓ : ℕ ↦ coulombFComplex ℓ η z) ~[atTop] fun ℓ ↦ (coulombC ℓ η : ℂ) * z ^ (ℓ + 1) := by
  have h := (IsEquivalent.refl (u := fun ℓ : ℕ ↦ (coulombC ℓ η : ℂ) * z ^ (ℓ + 1))
    (l := atTop)).mul ((isEquivalent_const_iff_tendsto one_ne_zero).2
      (tendsto_coulombFReduced_nhds_one η z))
  refine (h.congr_left (.of_forall fun ℓ ↦ ?_)).congr_right (.of_forall fun ℓ ↦ ?_)
  · exact (coulombFComplex_eq_mul_coulombFReduced ℓ η z).symm
  · simp

/-- **The regular wave for large order** (DLMF 33.5.8): for all real `η` and `ρ`,
`F_ℓ(η, ρ) ∼ C_ℓ(η) ρ^{ℓ+1}` as `ℓ → ∞`. (At `ρ = 0` both sides vanish.) -/
theorem isEquivalent_coulombF_atTop (η ρ : ℝ) :
    (fun ℓ : ℕ ↦ coulombF ℓ η ρ) ~[atTop] fun ℓ ↦ ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
  simpa using isEquivalent_coulombFComplex_atTop η ρ

/-! ### The normalising constant -/

/-- **The normalising constant for large order** (DLMF 33.5.9): for every real `η`,
`C_ℓ(η) ∼ e^{-πη/2}/(2ℓ + 1)!!` as `ℓ → ∞`. -/
theorem isEquivalent_coulombC_atTop (η : ℝ) :
    (fun ℓ : ℕ ↦ coulombC ℓ η) ~[atTop] fun ℓ ↦ Real.exp (-(π * η) / 2) / ((2 * ℓ + 1)‼ : ℝ) := by
  -- `|Γ(ℓ + 1 + iη)|/ℓ! → 1` by Euler's limit formula.
  have hΓ : Tendsto (fun ℓ : ℕ ↦ ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ / ℓ !) atTop (𝓝 1) := by
    have h := (tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow (1 + η * I)).norm.inv₀
      (by simp)
    rw [norm_one, inv_one] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ ↦ ?_)
    rw [norm_mul, norm_mul, norm_inv, norm_natCast, norm_natCast_cpow_of_pos hℓ,
      show (1 : ℂ) + η * I + ℓ = ℓ + 1 + η * I by ring]
    simp [div_eq_inv_mul]
  refine isEquivalent_of_tendsto_one (hΓ.congr fun ℓ ↦ ?_)
  -- Compare with the value at `η = 0`.
  have h0 := coulombC_def ℓ 0
  rw [coulombC_zero_right] at h0
  simp only [ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    Gamma_nat_eq_factorial, Complex.norm_natCast] at h0
  have hf : (ℓ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ℓ.factorial_ne_zero
  rw [Pi.div_apply, div_eq_mul_inv (Real.exp _), h0, coulombC_def]
  field_simp

/-- The ratio of consecutive normalising constants for large order: for every real `η`,
`C_{ℓ+1}(η)/C_ℓ(η) ∼ 1/(2ℓ)` as `ℓ → ∞`. -/
theorem isEquivalent_coulombC_succ_div_atTop (η : ℝ) :
    (fun ℓ : ℕ ↦ coulombC (ℓ + 1) η / coulombC ℓ η) ~[atTop] fun ℓ ↦ 1 / (2 * (ℓ : ℝ)) := by
  have h := isEquivalent_coulombC_atTop η
  have h3 : (fun ℓ : ℕ ↦ 2 * (ℓ : ℝ) + 3) ~[atTop] fun ℓ ↦ 2 * (ℓ : ℝ) :=
    IsEquivalent.refl.add_isLittleO (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))))
  refine (((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).congr_right
    (.of_forall fun ℓ ↦ ?_)).trans (IsEquivalent.refl.div h3)
  have hd : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 2 by ring, Nat.doubleFactorial_add_two]
  push_cast
  field_simp
  ring

/-! ### The irregular wave -/

/-- The cross product of the two Coulomb waves of consecutive orders does not depend on `ρ > 0`.
Its value is written with the normalising constants, as it comes out at the origin. -/
private theorem coulombF_mul_coulombG_succ_sub_eq_div (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombF ℓ η ρ * coulombG (ℓ + 1) η ρ - coulombF (ℓ + 1) η ρ * coulombG ℓ η ρ =
      ((coulombC ℓ η / ((2 * ℓ + 3) * coulombC (ℓ + 1) η) : ℝ) : ℂ) := by
  set D : ℝ → ℂ := fun x ↦
    coulombF ℓ η x * coulombG (ℓ + 1) η x - coulombF (ℓ + 1) η x * coulombG ℓ η x with hD
  -- By the ladder relations the derivative vanishes.
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt D 0 x := fun x hx ↦ by
    have hF := hasDerivAt_coulomb_ladder (X := coulombF) (by simp) ℓ η (ne_of_gt hx)
    have hG := hasDerivAt_coulomb_ladder (X := coulombG) (by simp) ℓ η (ne_of_gt hx)
    exact ((hF.2.mul hG.1).sub (hF.1.mul hG.2)).congr_deriv (by ring)
  have hconst : ∀ x ∈ Ioi (0 : ℝ), D x = D ρ := fun x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ (hder y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hder y hy).deriv) hx hρ
  -- The value is the limit at the origin, where `F_{ℓ+1} G_ℓ` vanishes to second order.
  have hφ (n : ℕ) : Tendsto (fun x : ℝ ↦ (coulombC n η : ℂ) * coulombFReduced n η x) (𝓝[>] 0)
      (𝓝 (coulombC n η)) := by
    have hc : Continuous fun x : ℝ ↦ (coulombC n η : ℂ) * coulombFReduced n η x :=
      continuous_const.mul ((differentiable_coulombFReduced n η).continuous.comp continuous_ofReal)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hφ ℓ).mul (tendsto_pow_mul_coulombG (ℓ + 1) η)).sub
    (((hφ (ℓ + 1)).mul hsq).mul (tendsto_pow_mul_coulombG ℓ η))
  have hD' : Tendsto D (𝓝[>] 0) (𝓝 (D ρ)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hconst x hx).symm)
  have heq := tendsto_nhds_unique hD' (hlim.congr fun x ↦ ?_)
  · refine heq.trans ?_
    push_cast
    ring
  · simp only [hD, coulombF_eq_mul_coulombFReduced]
    ring

/-- **The irregular wave for large order** (DLMF 33.5.8): for every real `η` and `ρ > 0`,
`G_ℓ(η, ρ) ∼ ρ^{-ℓ}/((2ℓ + 1) C_ℓ(η))` as `ℓ → ∞`. At `ρ = 0` the statement compares junk values:
both sides are `0` for `ℓ ≥ 1`. -/
theorem isEquivalent_coulombG_atTop (η : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (fun ℓ : ℕ ↦ coulombG ℓ η ρ) ~[atTop]
      fun ℓ ↦ (((ρ ^ ℓ)⁻¹ / ((2 * ℓ + 1) * coulombC ℓ η) : ℝ) : ℂ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · refine IsEquivalent.refl.congr_left ?_
    filter_upwards [eventually_ne_atTop 0] with ℓ hℓ
    simp [hℓ]
  -- The normalized wave `v` satisfies `v_{ℓ+1} = 1/φ_ℓ + δ_ℓ v_ℓ` with `δ_ℓ → 0`.
  set v : ℕ → ℂ := fun ℓ ↦ (2 * ℓ + 1) * coulombC ℓ η * ρ ^ ℓ * coulombG ℓ η ρ with hv
  set δ : ℕ → ℂ := fun ℓ ↦ coulombFReduced (ℓ + 1) η ρ * ρ ^ 2 *
    ((3 + 2 * ℓ) / (1 + 2 * ℓ)) * ((coulombC (ℓ + 1) η / coulombC ℓ η : ℝ) : ℂ) ^ 2 /
      coulombFReduced ℓ η ρ with hδ
  have hφ := tendsto_coulombFReduced_nhds_one η ρ
  have hr : Tendsto (fun ℓ : ℕ ↦ ((coulombC (ℓ + 1) η / coulombC ℓ η : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (isEquivalent_coulombC_succ_div_atTop η).symm.tendsto_nhds (c := 0)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    exact ofReal_zero ▸ (continuous_ofReal.tendsto 0).comp h
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := ((((hφ.comp (tendsto_add_atTop_nat 1)).mul_const ((ρ : ℂ) ^ 2)).mul
      (tendsto_add_mul_div_add_mul_atTop_nhds (3 : ℂ) 1 2 two_ne_zero)).mul (hr.pow 2)).div hφ
        one_ne_zero
    simp only [Function.comp_def, zero_pow two_ne_zero, mul_zero, zero_div] at h
    exact h
  have hv1 : Tendsto v atTop (𝓝 1) := by
    refine tendsto_of_eventually_norm_sub_le_mul_norm (a := fun ℓ ↦ (coulombFReduced ℓ η ρ)⁻¹)
      (c := fun ℓ ↦ ‖δ ℓ‖) ?_ (by simpa using hδ0.norm) (by simpa using hφ.inv₀ one_ne_zero)
    filter_upwards [hφ.eventually_ne one_ne_zero] with ℓ hℓ
    rw [← norm_mul]
    refine (congrArg norm ?_).le
    have hcross := coulombF_mul_coulombG_succ_sub_eq_div ℓ η hρ
    rw [coulombF_eq_mul_coulombFReduced, coulombF_eq_mul_coulombFReduced] at hcross
    have hC : (coulombC ℓ η : ℂ) ≠ 0 := ofReal_ne_zero.2 (coulombC_ne_zero ℓ η)
    have hC' : (coulombC (ℓ + 1) η : ℂ) ≠ 0 := ofReal_ne_zero.2 (coulombC_ne_zero (ℓ + 1) η)
    have h1 : (1 + 2 * ℓ : ℂ) ≠ 0 := by norm_cast; omega
    have h3 : (2 * ℓ + 3 : ℂ) ≠ 0 := by norm_cast
    simp only [hv, hδ]
    push_cast at hcross ⊢
    linear_combination (norm := (field_simp; ring))
      ((2 * ℓ + 3) * coulombC (ℓ + 1) η / (coulombC ℓ η * coulombFReduced ℓ η ρ) : ℂ) * hcross
  refine isEquivalent_of_tendsto_one (hv1.congr fun ℓ ↦ ?_)
  rw [Pi.div_apply, hv]
  push_cast
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  ring

/-! ### Ratios of consecutive orders -/

/-- **Consecutive regular waves for large order**: for all real `η` and `ρ`,
`F_{ℓ+1}(η, ρ)/F_ℓ(η, ρ) ∼ ρ/(2ℓ)` as `ℓ → ∞`. (At `ρ = 0` both sides are `0`.) -/
theorem isEquivalent_coulombF_succ_div_atTop (η ρ : ℝ) :
    (fun ℓ : ℕ ↦ coulombF (ℓ + 1) η ρ / coulombF ℓ η ρ) ~[atTop]
      fun ℓ ↦ ((ρ / (2 * ℓ) : ℝ) : ℂ) := by
  have h := isEquivalent_coulombF_atTop η ρ
  have hC := isEquivalent_ofReal.2 ((isEquivalent_coulombC_succ_div_atTop η).mul
    (IsEquivalent.refl (u := fun _ : ℕ ↦ ρ)))
  refine (((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).congr_right
    (.of_forall fun ℓ ↦ ?_)).trans (hC.congr_right (.of_forall fun ℓ ↦ ?_))
  · rcases eq_or_ne ρ 0 with rfl | hρ
    · simp
    · have := coulombC_ne_zero ℓ η
      simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, ← ofReal_div]
      congr 1
      field_simp
      ring
  · simp only [Pi.mul_apply, one_div_mul_eq_div]

/-- **Consecutive irregular waves for large order**: for all real `η` and `ρ`,
`G_{ℓ+1}(η, ρ)/G_ℓ(η, ρ) ∼ 2ℓ/ρ` as `ℓ → ∞`. (At `ρ = 0` both sides are `0` by the conventions for
`G_ℓ(η, 0)` and for division by zero.) -/
theorem isEquivalent_coulombG_succ_div_atTop (η ρ : ℝ) :
    (fun ℓ : ℕ ↦ coulombG (ℓ + 1) η ρ / coulombG ℓ η ρ) ~[atTop]
      fun ℓ ↦ ((2 * ℓ / ρ : ℝ) : ℂ) := by
  -- The reflection `G_ℓ(-η, -ρ) = (-1)^ℓ G_ℓ(η, ρ)` reduces to `ρ ≥ 0`.
  wlog hρ : 0 ≤ ρ generalizing η ρ
  · refine ((this (-η) (-ρ) (by linarith)).neg.congr_left (.of_forall fun ℓ ↦ ?_)).congr_right
      (.of_forall fun ℓ ↦ ?_)
    · beta_reduce
      rw [coulombG_neg_neg, coulombG_neg_neg, pow_succ', mul_assoc, mul_div_assoc,
        mul_div_mul_left _ _ (pow_ne_zero ℓ (neg_ne_zero.2 one_ne_zero)), neg_one_mul, neg_neg]
    · beta_reduce
      rw [div_neg, ofReal_neg, neg_neg]
  have h := isEquivalent_coulombG_atTop η hρ
  have h1 : (fun ℓ : ℕ ↦ (1 + 2 * (ℓ : ℝ)) / (3 + 2 * ℓ)) ~[atTop] fun _ ↦ (1 : ℝ) := by
    refine (isEquivalent_const_iff_tendsto one_ne_zero).2 ?_
    simpa using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 3 2 two_ne_zero
  have hC := isEquivalent_ofReal.2 ((h1.mul (isEquivalent_coulombC_succ_div_atTop η).inv).mul
    (IsEquivalent.refl (u := fun _ : ℕ ↦ ρ⁻¹)))
  refine (((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).congr_right
    (.of_forall fun ℓ ↦ ?_)).trans (hC.congr_right (.of_forall fun ℓ ↦ ?_))
  · simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.inv_apply, ← ofReal_div]
    congr 1
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · simp
    · have := coulombC_ne_zero ℓ η
      have := coulombC_ne_zero (ℓ + 1) η
      push_cast
      field_simp
      ring
  · simp only [Pi.mul_apply, Pi.inv_apply, one_mul, inv_inv, div_eq_mul_inv]

end TauCeti
