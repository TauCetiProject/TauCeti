/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-!
# Even powers of `η(τ / m)` are weak forms

For `12 ∣ k N`, the function `τ ↦ η(τ / m) ^ (2 k)` is holomorphic on the upper half-plane and
invariant under the weight-`k` slash action of `Γ(m N)`
(`TauCeti.ModularForm.eta_div_zpow_two_mul_slash_of_mem_Gamma`). This file adds its behaviour at
the cusps: it is a weak form of weight `k` on `Γ(m N)`. The exponent may be negative.

At the cusps, `η(τ / m)²` is a constant multiple of the translate by `S` of the eta quotient
`η(m τ)²`, whose translates are all bounded at `i∞`.

## Main results

* `TauCeti.ModularForm.isWeakForm_eta_div_zpow_two_mul`: `τ ↦ η(τ / m) ^ (2 k)` is a weak form of
  weight `k` on `Γ(m N)` when `12 ∣ k N`.
-/

public section

open Complex UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped ModularForm MatrixGroups Manifold

namespace TauCeti.ModularForm

/-- `τ / m` lies in the upper half-plane. -/
private theorem im_div_natCast_pos (m : ℕ) [NeZero m] (τ : ℍ) : 0 < ((τ : ℂ) / m).im := by
  rw [div_natCast_im]
  exact div_pos τ.im_pos (by exact_mod_cast NeZero.pos m)

/-- `η(m τ)²` as an eta quotient of level `m`. -/
private theorem etaQuotient_single_two (m : ℕ) [NeZero m] (τ : ℂ) :
    etaQuotient m (Pi.single m 2) τ = η (m * τ) ^ 2 := by
  rw [etaQuotient_apply, Finset.prod_eq_single_of_mem m (Nat.mem_divisors_self m (NeZero.ne m))
    fun δ _ hδ ↦ by rw [Pi.single_eq_of_ne hδ, zpow_zero], Pi.single_eq_same, zpow_ofNat]

/-- The translate of `η(m τ)²` by `S` is `-i / m` times `η(τ / m)²`. -/
private theorem etaQuotient_single_two_slash_S (m : ℕ) [NeZero m] :
    (fun τ : ℍ ↦ etaQuotient m (Pi.single m 2) τ) ∣[(1 : ℤ)] S =
      (-I / m : ℂ) • fun τ : ℍ ↦ η (τ / m) ^ 2 := by
  have hm : (m : ℂ) ≠ 0 := NeZero.ne _
  ext τ
  have harg : (m : ℂ) * ((S • τ : ℍ) : ℂ) = -1 / (τ / m) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    field_simp [τ.ne_zero]
  rw [ModularForm.SL_slash_apply, etaQuotient_single_two, harg,
    eta_neg_one_div_sq (im_div_natCast_pos m τ), ModularGroup.denom_S,
    Pi.smul_apply, smul_eq_mul, zpow_neg_one]
  field_simp [τ.ne_zero]

/-- `η(τ / m)²` is a weak form of weight `1` on `Γ(12 m)`. -/
private theorem isWeakForm_eta_div_sq (m : ℕ) [NeZero m] :
    IsWeakForm (Gamma (m * 12)) 1 fun τ : ℍ ↦ η (τ / m) ^ 2 := by
  have hc : (-I / m : ℂ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr I_ne_zero) (NeZero.ne _)
  have hf : (fun τ : ℍ ↦ η (τ / m) ^ 2) = (-I / m : ℂ)⁻¹ •
      ((fun τ : ℍ ↦ etaQuotient m (Pi.single m 2) τ) ∣[(1 : ℤ)] S) := by
    rw [etaQuotient_single_two_slash_S, inv_smul_smul₀ hc]
  have hsum : ∑ δ ∈ m.divisors, (Pi.single m 2 : ℕ → ℤ) δ = 2 * 1 := by
    rw [Finset.sum_pi_single', ite_eq_left (Nat.mem_divisors_self m (NeZero.ne m)), mul_one]
  refine ⟨?_, fun γ hγ ↦ ?_, fun g ↦ ⟨0, ?_⟩⟩
  · rw [hf, ModularForm.SL_slash]
    exact ((mdifferentiable_etaQuotient m _).slash 1 _).const_smul _
  · simpa using eta_div_zpow_two_mul_slash_of_mem_Gamma (m := m) (N := 12) (k := 1) (by simp) hγ
  · have hbdd := (isBoundedAtImInfty_etaQuotient_slash_iff m _ hsum (S * g)).mpr <| by
      rw [etaQuotientOrder_def]
      refine Finset.sum_nonneg fun δ _ ↦ ?_
      have : (0 : ℕ → ℤ) δ ≤ (Pi.single m 2 : ℕ → ℤ) δ := Pi.single_nonneg.mpr zero_le_two δ
      rw [Pi.zero_apply] at this
      positivity
    rw [hf, ModularForm.SL_smul_slash, ← SlashAction.slash_mul]
    exact (hbdd.const_smul_left _).congr_right fun τ ↦ by simp

/-- **`η(τ / m) ^ (2 k)` is a weak form of weight `k` on `Γ(m N)`** when `12 ∣ k N`, for every
integer `k`. For example `η(τ / 2)²` has weight `1` on `Γ(24)`. -/
theorem isWeakForm_eta_div_zpow_two_mul {m N : ℕ} {k : ℤ} (hkN : 12 ∣ k * N) :
    IsWeakForm (Gamma (m * N)) k fun τ : ℍ ↦ η (τ / m) ^ (2 * k) := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- `τ / 0 = 0` and `η 0 = 0`, so the function is constant.
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using isWeakForm_const 1
    · have h₀ : η 0 = 0 := by
        rw [_root_.ModularForm.eta, tprod_of_exists_eq_zero
          ⟨0, by simp [_root_.ModularForm.eta_q_eq_cexp]⟩, mul_zero]
      convert isWeakForm_zero using 1
      funext τ
      simp [h₀, hk]
  have : NeZero m := ⟨hm⟩
  have h := (isWeakForm_eta_div_sq m).zpow (fun τ ↦ pow_ne_zero 2 <|
    _root_.ModularForm.eta_ne_zero (im_div_natCast_pos m τ)) k
  rw [mul_one] at h
  refine IsWeakForm.of_slash_eq (Γ' := Gamma (m * 12)) ?_
    fun γ hγ ↦ eta_div_zpow_two_mul_slash_of_mem_Gamma hkN hγ
  convert h using 2 with τ
  rw [Pi.pow_apply, zpow_mul, zpow_ofNat]

end TauCeti.ModularForm
