/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Coulomb.Ladder
import TauCeti.Analysis.SpecialFunctions.Coulomb.Origin
import TauCeti.Analysis.SpecialFunctions.Coulomb.PowerSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Whittaker.Connection
import TauCeti.Basic.Complex.Basic

/-!
# Wronskians and the cross-product of the Coulomb waves

For `ρ > 0` the regular wave `F_ℓ(η, ρ)` and the irregular waves `G_ℓ`, `H⁺_ℓ`, `H⁻_ℓ` satisfy

* the cross-product relation of consecutive orders (DLMF 33.2.13)
  `F_ℓ X_{ℓ+1} − F_{ℓ+1} X_ℓ = (ℓ + 1)/((ℓ + 1)² + η²)^{1/2}` for `X = G, H⁺, H⁻`;
* `X_ℓ F′_ℓ − X′_ℓ F_ℓ = 1` for `X = G, H⁺, H⁻` (DLMF 33.2.12);
* `H^±_ℓ = G_ℓ ± iF_ℓ` (DLMF 33.2.11).

The outgoing wave has no zero other than the junk value at `ρ = 0`, and the imaginary part of its
logarithmic derivative is `|H⁺_ℓ|^{−2}`. With `u = F′_ℓ/F_ℓ` and `p + iq = H⁺_ℓ′/H⁺_ℓ` this gives
Barnett's formulas (DLMF 33.8.4 and 33.8.5) for `ρ > 0` and `F_ℓ(η, ρ) ≠ 0`,

`F_ℓ = ±(q/((u − p)² + q²))^{1/2}`, `G_ℓ = (u − p)F_ℓ/q`, `G′_ℓ = (up − p² − q²)F_ℓ/q`,

which recover the waves and their derivatives from the two logarithmic derivatives.

## Main results

* `TauCeti.coulombF_mul_sub_coulombF_mul`, `TauCeti.coulombF_mul_coulombG_sub`: the cross-product
  of consecutive orders, for `G`, `H⁺`, `H⁻` and for `G`.
* `TauCeti.wronskian_coulombF`: the Wronskians of `G`, `H⁺`, `H⁻` with `F`.
* `TauCeti.coulombHPlus_eq_coulombG_add`, `TauCeti.coulombHMinus_eq_coulombG_sub`:
  `H^± = G ± iF`.
* `TauCeti.wronskian_coulombHMinus_coulombHPlus`: the Wronskian of `H⁻` and `H⁺` is `2i`.
* `TauCeti.coulombHPlus_eq_zero_iff`, `TauCeti.coulombHMinus_eq_zero_iff`: the zeros of `H^±`.
* `TauCeti.im_logDeriv_coulombHPlus`: `Im (H⁺′/H⁺) = |H⁺|^{−2}`.
* `TauCeti.coulombF_eq_sqrt_or_eq_neg_sqrt`, `TauCeti.coulombG_eq_div_mul_coulombF`,
  `TauCeti.deriv_coulombG_eq_div_mul_coulombF`: Barnett's formulas.

The algebra of Barnett's formulas follows `coulomb_barnett` in
`DLMF/Coulomb/RhoEtaRepresentations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>). The connection formula is used as in
`coulombF_eq_sub_div` in `DLMF/Coulomb/Irregular.lean` there.

## References

* NIST Digital Library of Mathematical Functions, [§33.2(iii)–(iv)](https://dlmf.nist.gov/33.2)
  and [§33.8](https://dlmf.nist.gov/33.8), equations 33.2.11–33.2.13, 33.8.4 and 33.8.5.
* N. M. Temme, *Special Functions*, Wiley, 1996, §7.3.2.
-/

public section

noncomputable section

open Asymptotics Complex Filter Set
open scoped ComplexConjugate Nat Real Topology

namespace TauCeti

/-! ### The cross-product of consecutive orders -/

/-- As `ρ → 0⁺`, `F_ℓ(η, ρ)/ρ^{ℓ+1} → C_ℓ(η)`. -/
private theorem tendsto_coulombF_div_pow (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => coulombF ℓ η ρ / (ρ : ℂ) ^ (ℓ + 1)) (𝓝[>] 0) (𝓝 (coulombC ℓ η)) := by
  have hC : (coulombC ℓ η : ℂ) ≠ 0 := ofReal_ne_zero.2 (coulombC_ne_zero ℓ η)
  have h := (((isEquivalent_coulombF_nhds_zero ℓ η).mono nhdsWithin_le_nhds).div
    (IsEquivalent.refl (l := 𝓝[>] (0 : ℝ)) (u := fun ρ : ℝ => (ρ : ℂ) ^ (ℓ + 1))))
  refine (isEquivalent_const_iff_tendsto hC).1 (h.congr_right ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hρ)
  simp [hρ']

/-- The three irregular waves have the same leading term at the origin. -/
private theorem tendsto_pow_mul_of_mem {X : ℕ → ℝ → ℝ → ℂ}
    (hX : X ∈ ({coulombG, coulombHPlus, coulombHMinus} : Set (ℕ → ℝ → ℝ → ℂ))) (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ ℓ * X ℓ η ρ) (𝓝[>] 0)
      (𝓝 ((((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  rcases hX with rfl | rfl | rfl
  · exact tendsto_pow_mul_coulombG ℓ η
  · exact tendsto_pow_mul_coulombHPlus ℓ η
  · exact tendsto_pow_mul_coulombHMinus ℓ η

/-- The value of the cross-product at the origin, `C_ℓ/((2ℓ + 3) C_{ℓ+1})`. -/
private theorem coulombC_mul_inv_coulombC_succ (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) * coulombC (ℓ + 1) η)⁻¹ =
      ((ℓ : ℝ) + 1) / √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) := by
  have hC := coulombC_ne_zero ℓ η
  have hs : √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) ≠ 0 := by positivity
  rw [coulombC_succ]
  push_cast
  field_simp
  ring

/-- **The cross-product of consecutive orders** (DLMF 33.2.13 at `ℓ + 1`) for each of the irregular
waves `X = G, H⁺, H⁻`: for `ρ > 0`,
`F_ℓ X_{ℓ+1} − F_{ℓ+1} X_ℓ = (ℓ + 1)/((ℓ + 1)² + η²)^{1/2}`. -/
theorem coulombF_mul_sub_coulombF_mul {X : ℕ → ℝ → ℝ → ℂ}
    (hX : X ∈ ({coulombG, coulombHPlus, coulombHMinus} : Set (ℕ → ℝ → ℝ → ℂ)))
    (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombF ℓ η ρ * X (ℓ + 1) η ρ - coulombF (ℓ + 1) η ρ * X ℓ η ρ =
      (((ℓ : ℝ) + 1) / √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) : ℝ) := by
  -- By the ladder relations the cross-product is constant on `(0, ∞)`.
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt
      (fun x => coulombF ℓ η x * X (ℓ + 1) η x - coulombF (ℓ + 1) η x * X ℓ η x) 0 x := by
    obtain ⟨hF₁, hF₀⟩ := hasDerivAt_coulomb_ladder (X := coulombF) (by simp) ℓ η (ne_of_gt hx)
    obtain ⟨hX₁, hX₀⟩ := hasDerivAt_coulomb_ladder (mem_insert_of_mem _ hX) ℓ η (ne_of_gt hx)
    exact ((hF₀.fun_mul hX₁).fun_sub (hF₁.fun_mul hX₀)).congr_deriv (by ring)
  have hconst {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hx (mem_Ioi.2 hρ)
  -- Its limit at the origin comes from the leading terms of the waves.
  have hlim : Tendsto (fun x : ℝ => coulombF ℓ η x * X (ℓ + 1) η x -
      coulombF (ℓ + 1) η x * X ℓ η x) (𝓝[>] 0)
      (𝓝 (((ℓ : ℝ) + 1) / √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) : ℝ)) := by
    have h₁ := (tendsto_coulombF_div_pow ℓ η).mul (tendsto_pow_mul_of_mem hX (ℓ + 1) η)
    have h₂ := (tendsto_coulombF_div_pow (ℓ + 1) η).mul (tendsto_pow_mul_of_mem hX ℓ η)
    have h₀ : Tendsto (fun x : ℝ => (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => (x : ℂ) ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := h₁.sub (h₀.mul h₂)
    rw [zero_mul, sub_zero, ← ofReal_mul, coulombC_mul_inv_coulombC_succ] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
    field_simp
    ring
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [self_mem_nhdsWithin] with x hx using (hconst hx).symm

/-- **The cross-product of `F` and `G`** (DLMF 33.2.13 at `ℓ + 1`): for `ρ > 0`,
`F_ℓ G_{ℓ+1} − F_{ℓ+1} G_ℓ = (ℓ + 1)/((ℓ + 1)² + η²)^{1/2}`. -/
theorem coulombF_mul_coulombG_sub (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombF ℓ η ρ * coulombG (ℓ + 1) η ρ - coulombF (ℓ + 1) η ρ * coulombG ℓ η ρ =
      (((ℓ : ℝ) + 1) / Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) : ℝ) :=
  coulombF_mul_sub_coulombF_mul (by simp) ℓ η hρ

/-! ### The Wronskians with the regular wave -/

/-- **The Wronskians with the regular wave** (DLMF 33.2.12): for each of the irregular waves
`X = G, H⁺, H⁻` and `ρ > 0`, `X_ℓ F′_ℓ − X′_ℓ F_ℓ = 1`. -/
theorem wronskian_coulombF {X : ℕ → ℝ → ℝ → ℂ}
    (hX : X ∈ ({coulombG, coulombHPlus, coulombHMinus} : Set (ℕ → ℝ → ℝ → ℂ)))
    (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    X ℓ η ρ * deriv (coulombF ℓ η) ρ - deriv (X ℓ η) ρ * coulombF ℓ η ρ = 1 := by
  have h := coulombF_mul_sub_coulombF_mul hX ℓ η hρ
  have hR : √(1 + η ^ 2 / ((ℓ : ℝ) + 1) ^ 2) *
      (((ℓ : ℝ) + 1) / √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2)) = 1 := by
    have hl : (0 : ℝ) < ℓ + 1 := by positivity
    have hs : √(((ℓ : ℝ) + 1) ^ 2 + η ^ 2) ≠ 0 := by positivity
    have hsq := Real.sqrt_sq_add_eq_mul_sqrt hl.ne' (η ^ 2)
    rw [abs_of_pos hl] at hsq
    rw [mul_div_assoc', mul_comm, ← hsq, div_self hs]
  have hR' := congrArg ((↑) : ℝ → ℂ) hR
  rw [ofReal_mul, ← h, ofReal_one] at hR'
  rw [(hasDerivAt_coulomb_ladder (X := coulombF) (by simp) ℓ η hρ.ne').2.deriv,
    (hasDerivAt_coulomb_ladder (mem_insert_of_mem _ hX) ℓ η hρ.ne').2.deriv]
  linear_combination hR'

/-! ### The outgoing and incoming waves through `F` and `G` -/

/-- The regular wave through the regularized Whittaker function `𝐌_{iη,ℓ+½}(2iρ)`. -/
private theorem coulombF_eq_regularizedWhittakerM (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ = 2⁻¹ * (cexp ((π * η / 2 : ℝ) : ℂ))⁻¹ * ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ *
      (-I) ^ (ℓ + 1) * regularizedWhittakerM (η * I) ((ℓ : ℂ) + 1 / 2) (2 * ρ * I) := by
  have hb : 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 := by ring
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [coulombF_eq_whittakerM, whittakerM_eq_Gamma_mul_regularizedWhittakerM, hb,
    Gamma_two_mul_natCast_add_two, zpow_neg, ← Int.natCast_add_one, zpow_natCast, coulombC_def,
    neg_div, Real.exp_neg, ← ofReal_exp]
  push_cast
  field_simp
  ring

/-- `H⁺_ℓ − H⁻_ℓ = 2iF_ℓ` for `ρ > 0`. -/
private theorem coulombHPlus_sub_coulombHMinus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHPlus ℓ η ρ - coulombHMinus ℓ η ρ = 2 * I * coulombF ℓ η ρ := by
  have hz : 2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
  have hz' : -2 * (ρ : ℂ) * I ≠ 0 := by simp [hρ.ne']
  have hμ : (1 / 2 : ℂ) + (ℓ + 1 / 2) = ℓ + 1 := by ring
  have hlog : log (2 * (ρ : ℂ) * I) - π * I = log (-2 * ρ * I) := by
    rw [← log_neg_eq_log_sub_pi_mul_I_iff.2 (.inl (by simpa using hρ)), neg_mul, neg_mul]
  have he : cexp (((ℓ : ℂ) + 1 - η * I) * π * I) =
      (-1) ^ (ℓ + 1) * cexp ((π * η / 2 : ℝ) : ℂ) ^ 2 := by
    rw [← exp_pi_mul_I, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination -((η : ℂ) * π) * I_sq
  have he' : cexp (-((η : ℂ) * I * π * I)) = cexp ((π * η / 2 : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    linear_combination -((η : ℂ) * π) * I_sq
  -- the connection formula DLMF 13.14.32 at `z = 2iρ`, where `e^{-πi} z = -2iρ`
  have hM := (regularizedWhittakerM_eq_whittakerW_add (η * I) ((ℓ : ℂ) + 1 / 2) hz).2
  rw [hlog, whittakerWLog_log _ _ hz', hμ, he, he',
    Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I,
    Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I, Complex.exp_neg] at hM
  have hN : (‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 <|
    norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η))
  rw [coulombF_eq_regularizedWhittakerM, hM, coulombHPlus_eq_whittakerW ℓ η hρ,
    coulombHMinus_eq_whittakerW ℓ η hρ, Complex.exp_add, Complex.exp_sub]
  have hE := exp_ne_zero ((π * η / 2 : ℝ) : ℂ)
  have hS := exp_ne_zero ((coulombPhase ℓ η : ℂ) * I)
  have hI : I ^ ℓ = (-I) ^ ℓ * (-1) ^ ℓ := by rw [← mul_pow, neg_mul_neg, mul_one]
  rw [hI]
  simp only [pow_succ]
  generalize cexp ((π * η / 2 : ℝ) : ℂ) = E at hE ⊢
  generalize cexp ((coulombPhase ℓ η : ℂ) * I) = S at hS ⊢
  generalize (‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ : ℂ) = N at hN ⊢
  generalize whittakerW (-(η * I)) (ℓ + 1 / 2) (-2 * ρ * I) = V
  generalize whittakerW (η * I) (ℓ + 1 / 2) (2 * ρ * I) = W
  field_simp
  linear_combination (S ^ 2 * V - (-1) ^ ℓ * W) * I_sq

/-- **The outgoing wave through `F` and `G`** (DLMF 33.2.11, upper sign): `H⁺_ℓ = G_ℓ + iF_ℓ` for
`ρ > 0`. At `ρ = 0` the three functions take the value `0`. -/
theorem coulombHPlus_eq_coulombG_add (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coulombHPlus ℓ η ρ = coulombG ℓ η ρ + I * coulombF ℓ η ρ := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp
  · linear_combination coulombHPlus_sub_coulombHMinus ℓ η hρ / 2 - coulombG_def ℓ η ρ

/-- **The incoming wave through `F` and `G`** (DLMF 33.2.11, lower sign): `H⁻_ℓ = G_ℓ − iF_ℓ` for
`ρ > 0`. At `ρ = 0` the three functions take the value `0`. -/
theorem coulombHMinus_eq_coulombG_sub (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coulombHMinus ℓ η ρ = coulombG ℓ η ρ - I * coulombF ℓ η ρ := by
  linear_combination -2 * coulombG_def ℓ η ρ - coulombHPlus_eq_coulombG_add ℓ η hρ

/-- `H⁺_ℓ′ − H⁻_ℓ′ = 2iF′_ℓ` for `ρ > 0`. -/
private theorem deriv_coulombHPlus_sub_deriv_coulombHMinus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (coulombHPlus ℓ η) ρ - deriv (coulombHMinus ℓ η) ρ =
      2 * I * deriv (coulombF ℓ η) ρ := by
  have h : (fun x => coulombHPlus ℓ η x - coulombHMinus ℓ η x) =ᶠ[𝓝 ρ]
      fun x => 2 * I * coulombF ℓ η x := by
    filter_upwards [lt_mem_nhds hρ] with x hx using coulombHPlus_sub_coulombHMinus ℓ η hx
  rw [← deriv_fun_sub (hasDerivAt_coulombHPlus ℓ η hρ).differentiableAt
    (hasDerivAt_coulombHMinus ℓ η hρ).differentiableAt, h.deriv_eq, deriv_const_mul_field]

/-- The Wronskian of the incoming and outgoing waves is `2i` at every radius `ρ ≠ 0`:
`H⁻_ℓ H⁺_ℓ′ − H⁻_ℓ′ H⁺_ℓ = 2i`. -/
theorem wronskian_coulombHMinus_coulombHPlus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    coulombHMinus ℓ η ρ * deriv (coulombHPlus ℓ η) ρ -
      deriv (coulombHMinus ℓ η) ρ * coulombHPlus ℓ η ρ = 2 * I := by
  have hpos (η : ℝ) {x : ℝ} (hx : 0 < x) : coulombHMinus ℓ η x * deriv (coulombHPlus ℓ η) x -
      deriv (coulombHMinus ℓ η) x * coulombHPlus ℓ η x = 2 * I := by
    linear_combination 2 * I * wronskian_coulombF (X := coulombHMinus) (by simp) ℓ η hx +
      coulombHMinus ℓ η x * deriv_coulombHPlus_sub_deriv_coulombHMinus ℓ η hx -
      deriv (coulombHMinus ℓ η) x * coulombHPlus_sub_coulombHMinus ℓ η hx
  rcases hρ.lt_or_gt with hρ | hρ
  · -- the reflection `(η, ρ) ↦ (-η, -ρ)` interchanges `H⁺` and `H⁻` up to the sign `(-1)^ℓ`
    have hP : coulombHPlus ℓ η = fun x => (-1) ^ ℓ * coulombHMinus ℓ (-η) (-x) := by
      funext x
      rw [← coulombHPlus_neg_neg, neg_neg, neg_neg]
    have hM : coulombHMinus ℓ η = fun x => (-1) ^ ℓ * coulombHPlus ℓ (-η) (-x) := by
      funext x
      rw [← coulombHMinus_neg_neg, neg_neg, neg_neg]
    have hs : ((-1 : ℂ) ^ ℓ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    simp only [hP, hM, deriv_const_mul_field, deriv_comp_neg]
    linear_combination ((-1 : ℂ) ^ ℓ) ^ 2 * hpos (-η) (neg_pos.2 hρ) + 2 * I * hs
  · exact hpos η hρ

/-- The outgoing wave vanishes only at `ρ = 0`, where its value `0` is a convention. -/
@[simp]
theorem coulombHPlus_eq_zero_iff {ℓ : ℕ} {η ρ : ℝ} : coulombHPlus ℓ η ρ = 0 ↔ ρ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, coulombHPlus_zero]⟩
  by_contra hρ
  have hW := wronskian_coulombHMinus_coulombHPlus ℓ η hρ
  rw [← conj_coulombHPlus, h] at hW
  simp at hW

/-- The incoming wave vanishes only at `ρ = 0`, where its value `0` is a convention. -/
@[simp]
theorem coulombHMinus_eq_zero_iff {ℓ : ℕ} {η ρ : ℝ} : coulombHMinus ℓ η ρ = 0 ↔ ρ = 0 := by
  rw [← conj_coulombHPlus, map_eq_zero, coulombHPlus_eq_zero_iff]

/-! ### Barnett's formulas -/

/-- The logarithmic derivative of the regular wave is real. -/
@[simp]
theorem conj_logDeriv_coulombF (ℓ : ℕ) (η ρ : ℝ) :
    conj (logDeriv (coulombF ℓ η) ρ) = logDeriv (coulombF ℓ η) ρ := by
  simp only [logDeriv_apply, map_div₀, conj_coulombF, ← star_def, ← deriv.star]
  simp only [star_def, conj_coulombF]

/-- The logarithmic derivatives of the outgoing and incoming waves are conjugate. -/
@[simp]
theorem conj_logDeriv_coulombHPlus (ℓ : ℕ) (η ρ : ℝ) :
    conj (logDeriv (coulombHPlus ℓ η) ρ) = logDeriv (coulombHMinus ℓ η) ρ := by
  simp only [logDeriv_apply, map_div₀, conj_coulombHPlus, ← star_def, ← deriv.star]
  simp only [star_def, conj_coulombHPlus]

/-- The imaginary part of the logarithmic derivative of the outgoing wave is `|H⁺_ℓ|^{−2}`; it is
positive for `ρ ≠ 0`, and at `ρ = 0` both sides are `0` by convention. -/
theorem im_logDeriv_coulombHPlus (ℓ : ℕ) (η ρ : ℝ) :
    (logDeriv (coulombHPlus ℓ η) ρ).im = (‖coulombHPlus ℓ η ρ‖ ^ 2)⁻¹ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [logDeriv_apply]
  have hP : coulombHPlus ℓ η ρ ≠ 0 := coulombHPlus_eq_zero_iff.not.2 hρ
  have hM : coulombHMinus ℓ η ρ ≠ 0 := coulombHMinus_eq_zero_iff.not.2 hρ
  have hW := wronskian_coulombHMinus_coulombHPlus ℓ η hρ
  have hL := Complex.sub_conj (logDeriv (coulombHPlus ℓ η) ρ)
  have hn := Complex.mul_conj' (coulombHPlus ℓ η ρ)
  rw [conj_coulombHPlus] at hn
  rw [conj_logDeriv_coulombHPlus, logDeriv_apply, logDeriv_apply, div_sub_div _ _ hP hM,
    div_eq_iff (mul_ne_zero hP hM), hn] at hL
  have h : (‖coulombHPlus ℓ η ρ‖ ^ 2 * (logDeriv (coulombHPlus ℓ η) ρ).im : ℝ) = 1 := by
    apply ofReal_injective
    refine mul_left_cancel₀ (by simp : (2 * I : ℂ) ≠ 0) ?_
    rw [logDeriv_apply]
    push_cast at hL ⊢
    linear_combination hW - hL
  exact eq_inv_of_mul_eq_one_right h

/-- The derivatives of `F` and `G` through `p + iq = H⁺_ℓ′/H⁺_ℓ`. -/
private theorem deriv_coulombF_and_deriv_coulombG {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 < ρ) {p q : ℝ}
    (hpq : logDeriv (coulombHPlus ℓ η) ρ = p + q * I) :
    deriv (coulombF ℓ η) ρ = p * coulombF ℓ η ρ + q * coulombG ℓ η ρ ∧
      deriv (coulombG ℓ η) ρ = p * coulombG ℓ η ρ - q * coulombF ℓ η ρ := by
  have hM : logDeriv (coulombHMinus ℓ η) ρ = p - q * I := by
    rw [← conj_logDeriv_coulombHPlus, hpq]
    simp [sub_eq_add_neg]
  rw [logDeriv_apply, div_eq_iff (coulombHPlus_eq_zero_iff.not.2 hρ.ne')] at hpq
  rw [logDeriv_apply, div_eq_iff (coulombHMinus_eq_zero_iff.not.2 hρ.ne')] at hM
  have hF := coulombHPlus_sub_coulombHMinus ℓ η hρ
  have hF' := deriv_coulombHPlus_sub_deriv_coulombHMinus ℓ η hρ
  have hG := coulombG_def ℓ η ρ
  have hG' := (hasDerivAt_coulombG ℓ η hρ).deriv
  constructor
  · refine mul_left_cancel₀ (by simp : (2 * I : ℂ) ≠ 0) ?_
    linear_combination -hF' + hpq - hM + p * hF - 2 * I * q * hG
  · linear_combination hG' + (hpq + hM) / 2 - p * hG + I * q / 2 * hF + q * coulombF ℓ η ρ * I_sq

/-- A radius `ρ ≥ 0` with `F_ℓ(η, ρ) ≠ 0` is positive. -/
private theorem pos_of_coulombF_ne_zero {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : coulombF ℓ η ρ ≠ 0) : 0 < ρ :=
  hρ.lt_of_ne' fun h => hF (by rw [h, coulombF_zero])

/-- Barnett's formula for `G` before division by `q`, with `q ≠ 0`. -/
private theorem mul_coulombG_eq {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 < ρ) (hF : coulombF ℓ η ρ ≠ 0)
    {u p q : ℝ} (hu : logDeriv (coulombF ℓ η) ρ = u)
    (hpq : logDeriv (coulombHPlus ℓ η) ρ = p + q * I) :
    (q : ℂ) ≠ 0 ∧ (q : ℂ) * coulombG ℓ η ρ = (u - p) * coulombF ℓ η ρ := by
  obtain ⟨hF', hG'⟩ := deriv_coulombF_and_deriv_coulombG hρ hpq
  have hW := wronskian_coulombF (X := coulombG) (by simp) ℓ η hρ
  rw [logDeriv_apply, div_eq_iff hF, hF'] at hu
  refine ⟨fun hq => ?_, by linear_combination hu⟩
  rw [hF', hG', hq] at hW
  exact zero_ne_one (by linear_combination hW)

/-- **Barnett's formula for `F`** (DLMF 33.8.4): for `ρ ≥ 0` and `F_ℓ(η, ρ) ≠ 0`, with
`u = F′_ℓ/F_ℓ` and `p + iq = H⁺_ℓ′/H⁺_ℓ`, `F_ℓ = ±(q/((u − p)² + q²))^{1/2}`. -/
theorem coulombF_eq_sqrt_or_eq_neg_sqrt {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 ≤ ρ) (hF : coulombF ℓ η ρ ≠ 0)
    {u p q : ℝ} (hu : logDeriv (coulombF ℓ η) ρ = u)
    (hpq : logDeriv (coulombHPlus ℓ η) ρ = p + q * I) :
    coulombF ℓ η ρ = (√(q / ((u - p) ^ 2 + q ^ 2)) : ℝ) ∨
      coulombF ℓ η ρ = (-√(q / ((u - p) ^ 2 + q ^ 2)) : ℝ) := by
  replace hρ := pos_of_coulombF_ne_zero hρ hF
  obtain ⟨hF', hG'⟩ := deriv_coulombF_and_deriv_coulombG hρ hpq
  obtain ⟨hq, hG⟩ := mul_coulombG_eq hρ hF hu hpq
  have hW := wronskian_coulombF (X := coulombG) (by simp) ℓ η hρ
  rw [hF', hG'] at hW
  have hr : ((coulombF ℓ η ρ).re : ℂ) = coulombF ℓ η ρ := conj_eq_iff_re.1 (conj_coulombF ℓ η ρ)
  have hq' : q ≠ 0 := ofReal_ne_zero.1 hq
  have hsq : (coulombF ℓ η ρ).re ^ 2 = q / ((u - p) ^ 2 + q ^ 2) := by
    rw [eq_div_iff (by positivity)]
    apply ofReal_injective
    push_cast
    rw [hr]
    linear_combination q * hW - (q * coulombG ℓ η ρ + (u - p) * coulombF ℓ η ρ) * hG
  rw [← hr, ofReal_inj, ofReal_inj, ← hsq]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (Real.sq_sqrt (sq_nonneg _)).symm

/-- **Barnett's formula for `G`** (DLMF 33.8.5): for `ρ ≥ 0` and `F_ℓ(η, ρ) ≠ 0`, with
`u = F′_ℓ/F_ℓ` and `p + iq = H⁺_ℓ′/H⁺_ℓ`, `G_ℓ = (u − p)F_ℓ/q`. -/
theorem coulombG_eq_div_mul_coulombF {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 ≤ ρ) (hF : coulombF ℓ η ρ ≠ 0)
    {u p q : ℝ} (hu : logDeriv (coulombF ℓ η) ρ = u)
    (hpq : logDeriv (coulombHPlus ℓ η) ρ = p + q * I) :
    coulombG ℓ η ρ = ((u - p) / q : ℝ) * coulombF ℓ η ρ := by
  replace hρ := pos_of_coulombF_ne_zero hρ hF
  obtain ⟨hq, hG⟩ := mul_coulombG_eq hρ hF hu hpq
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hq, ← hG, mul_comm]

/-- **Barnett's formula for `G′`** (DLMF 33.8.5): for `ρ ≥ 0` and `F_ℓ(η, ρ) ≠ 0`, with
`u = F′_ℓ/F_ℓ` and `p + iq = H⁺_ℓ′/H⁺_ℓ`, `G′_ℓ = (up − p² − q²)F_ℓ/q`. -/
theorem deriv_coulombG_eq_div_mul_coulombF {ℓ : ℕ} {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : coulombF ℓ η ρ ≠ 0) {u p q : ℝ} (hu : logDeriv (coulombF ℓ η) ρ = u)
    (hpq : logDeriv (coulombHPlus ℓ η) ρ = p + q * I) :
    deriv (coulombG ℓ η) ρ = ((u * p - p ^ 2 - q ^ 2) / q : ℝ) * coulombF ℓ η ρ := by
  replace hρ := pos_of_coulombF_ne_zero hρ hF
  obtain ⟨hq, hG⟩ := mul_coulombG_eq hρ hF hu hpq
  rw [(deriv_coulombF_and_deriv_coulombG hρ hpq).2]
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hq]
  linear_combination p * hG

end TauCeti
