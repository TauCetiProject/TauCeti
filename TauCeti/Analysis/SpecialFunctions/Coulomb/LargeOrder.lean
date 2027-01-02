/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.PowerSeries
import TauCeti.Analysis.Complex.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Coulomb.CrossProduct
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.ParameterRatio
import TauCeti.Analysis.SpecificLimits.VanishingMultiplier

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
* `TauCeti.isEquivalent_coulombFComplex_succ_div_atTop`: the regular-wave ratio is asymptotic
  to `z/(2ℓ)` at every complex radius.
* `TauCeti.isEquivalent_coulombF_succ_div_atTop`,
  `TauCeti.isEquivalent_coulombG_succ_div_atTop`: the ratios of consecutive orders,
  `F_{ℓ+1}/F_ℓ ∼ ρ/(2ℓ)` and `G_{ℓ+1}/G_ℓ ∼ 2ℓ/ρ` for every real `ρ`.

## References

* *NIST Digital Library of Mathematical Functions*, [§33.5(iv)](https://dlmf.nist.gov/33.5.iv).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §13.3, Example 4, pp. 339–340.

The asymptotic forms are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Coulomb/RhoEtaLimits/SmallParameterAndLargeOrder.lean` (`coulomb_isEquivalent_large_ell`,
`coulombC_isEquivalent_large_ell`) and `DLMF/Coulomb/OrderMinimality.lean`. The recursion for the
irregular wave is the one used there; the constant value of `F_ℓ G_{ℓ+1} - F_{ℓ+1} G_ℓ` is proved
in `Coulomb.CrossProduct` from the ladder relations and the behaviour at the origin.
-/

public section

noncomputable section

open Asymptotics Complex Filter Set Topology
open scoped Nat Real

namespace TauCeti

/-! ### The regular wave -/

/-- The reduced wave tends to `1` as `ℓ → ∞` at every complex radius. It is the entire extension
of `F_ℓ(η, z)/(C_ℓ(η) z^{ℓ+1})` from `z ≠ 0`, with value `1` at zero. -/
theorem tendsto_coulombFReduced_atTop (η : ℝ) (z : ℂ) :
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
      (tendsto_coulombFReduced_atTop η z))
  refine (h.congr_left (.of_forall fun ℓ ↦ ?_)).congr_right (.of_forall fun ℓ ↦ ?_)
  · exact (coulombFComplex_eq_mul_coulombFReduced ℓ η z).symm
  · simp

/-- **The regular wave for large order** (DLMF 33.5.8): for all real `η` and `ρ`,
`F_ℓ(η, ρ) ∼ C_ℓ(η) ρ^{ℓ+1}` as `ℓ → ∞`. (At `ρ = 0` both sides vanish.) -/
theorem isEquivalent_coulombF_atTop (η ρ : ℝ) :
    (fun ℓ : ℕ ↦ coulombF ℓ η ρ) ~[atTop] fun ℓ ↦ ((coulombC ℓ η * ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
  simpa using isEquivalent_coulombFComplex_atTop η ρ

/-! ### The irregular wave -/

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
  have hφ := tendsto_coulombFReduced_atTop η ρ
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
    have hr : Tendsto (fun ℓ ↦ -δ ℓ) atTop (𝓝 0) := by simpa using hδ0.neg
    have hi := hφ.inv₀ one_ne_zero
    rw [inv_one] at hi
    refine hr.tendsto_of_tendsto_add_smul (x := v) (hi.congr' ?_)
    filter_upwards [hφ.eventually_ne one_ne_zero] with ℓ hℓ
    symm
    rw [smul_eq_mul]
    have hcross := coulombF_mul_coulombG_sub ℓ η hρ
    rw [← coulombC_div_mul_succ, coulombF_eq_mul_coulombFReduced,
      coulombF_eq_mul_coulombFReduced] at hcross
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

/-- At every complex radius `z`, the ratio of consecutive regular waves is asymptotic to
`z/(2ℓ)` as `ℓ → ∞`. Both sides vanish at zero. -/
theorem isEquivalent_coulombFComplex_succ_div_atTop (η : ℝ) (z : ℂ) :
    (fun ℓ : ℕ ↦ coulombFComplex (ℓ + 1) η z / coulombFComplex ℓ η z) ~[atTop]
      fun ℓ ↦ z / (2 * ℓ) := by
  have h := isEquivalent_coulombFComplex_atTop η z
  have hC := (isEquivalent_ofReal.2 (isEquivalent_coulombC_succ_div_atTop η)).mul
    (IsEquivalent.refl (u := fun _ : ℕ ↦ z))
  refine (((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).congr_right
    (.of_forall fun ℓ ↦ ?_)).trans (hC.congr_right (.of_forall fun ℓ ↦ ?_))
  · simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, ofReal_div]
    rw [mul_div_mul_comm, pow_succ z (ℓ + 1)]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
  · simp only [Pi.mul_apply, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, ofReal_natCast,
      one_div_mul_eq_div]

/-- **Consecutive regular waves for large order**: for all real `η` and `ρ`,
`F_{ℓ+1}(η, ρ)/F_ℓ(η, ρ) ∼ ρ/(2ℓ)` as `ℓ → ∞`. (At `ρ = 0` both sides are `0`.) -/
theorem isEquivalent_coulombF_succ_div_atTop (η ρ : ℝ) :
    (fun ℓ : ℕ ↦ coulombF (ℓ + 1) η ρ / coulombF ℓ η ρ) ~[atTop]
      fun ℓ ↦ ((ρ / (2 * ℓ) : ℝ) : ℂ) := by
  simpa using isEquivalent_coulombFComplex_succ_div_atTop η ρ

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
