/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# A real power against `exp (-b / t)` as `t → 0⁺`

For `b > 0` the factor `exp (-b / t)` beats every real power of `t` as `t → 0⁺`:
`t ^ s * exp (-b / t) → 0`. This is the image under `t ↦ t⁻¹` of Mathlib's
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`, `x ^ s * exp (-b x) → 0` as `x → ∞`. It is how
the off-diagonal decay `exp (-d² / (4t))` of the heat kernel absorbs its normalizing factor
`(4πt)^(-1/2)` at small times.

The decay is uniform away from the origin: if `ψ` is bounded and vanishes on `(-∞, ρ)` with `ρ > 0`,
then `exp (-t / b) • ψ t` is `o(b ^ k)` as `b → 0⁺` for every `k`, uniformly in `t`. If `ψ` is
smooth with support in `[ρ, δ]`, the same holds for every derivative in `t`.

## Main results

* `TauCeti.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero`: `t ^ s * exp (-b / t) → 0` as `t → 0⁺`,
  for any real `s` and `b > 0`.
* `TauCeti.tendsto_mul_rpow_mul_exp_neg_div_nhdsGT_zero`: `(a t) ^ s * exp (-b / t) → 0` as
  `t → 0⁺`, for any real `s`, `a ≥ 0` and `b > 0`; with `a = 4π` and `s = -1/2` this is the heat
  kernel's normalizing factor `(4πt)^(-1/2)`.
* `TauCeti.eventually_norm_exp_neg_div_smul_le`: `‖exp (-t / b) • ψ t‖ ≤ ε * b ^ k` for all `t`,
  for small `b > 0`, when `ψ` is bounded and vanishes on `(-∞, ρ)`.
* `TauCeti.eventually_norm_iteratedDeriv_exp_neg_div_smul_le`: the same bound for the `m`-th
  derivative of `t ↦ exp (-t / b) • ψ t`, when `ψ` is `C^m` with support in `[ρ, δ]`.
-/

public section

open Filter Topology Real Set

namespace TauCeti

/-- The function `t ^ s * exp (-b / t)` tends to `0` as `t → 0⁺`, for any real `s` and `b > 0`. -/
theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ s * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) b hb).comp
    tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply]
  rw [inv_rpow ht.le, ← rpow_neg ht.le, neg_neg, div_eq_mul_inv]

/-- The function `(a t) ^ s * exp (-b / t)` tends to `0` as `t → 0⁺`, for any real `s`, `a ≥ 0`
and `b > 0`. -/
theorem tendsto_mul_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) : Tendsto (fun t : ℝ ↦ (a * t) ^ s * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero s hb).const_mul (a ^ s)
  rw [mul_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only
  rw [mul_rpow ha ht.le, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded function vanishing on `(-∞, ρ)` with `ρ > 0`, multiplied by `exp (-t / b)`, is
`o(b ^ k)` as `b → 0⁺`, uniformly in `t`. -/
theorem eventually_norm_exp_neg_div_smul_le {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) {ψ : ℝ → E} {M : ℝ}
    (hM : ∀ t, ‖ψ t‖ ≤ M) (hψ0 : ∀ t < ρ, ψ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖exp (-t / b) • ψ t‖ ≤ ε * b ^ k := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM' : 0 < M + 1 := by positivity
  filter_upwards [(tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-(k : ℝ)) hρ).eventually_lt_const
    (div_pos hε hM'), self_mem_nhdsWithin] with b hb (hb0 : 0 < b) t
  rw [rpow_neg hb0.le, rpow_natCast, inv_mul_lt_iff₀ (pow_pos hb0 k)] at hb
  obtain ht | ht := lt_or_ge t ρ
  · rw [hψ0 t ht, smul_zero, norm_zero]
    positivity
  have h1 : exp (-t / b) ≤ exp (-ρ / b) := by gcongr
  rw [norm_smul, norm_of_nonneg (exp_nonneg _)]
  calc exp (-t / b) * ‖ψ t‖ ≤ b ^ k * (ε / (M + 1)) * (M + 1) :=
        mul_le_mul (h1.trans hb.le) ((hM t).trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = ε * b ^ k := by field_simp

/-- A `C^m` function supported in `[ρ, δ]` with `ρ > 0`, multiplied by `exp (-t / b)`, has `m`-th
derivative `o(b ^ k)` as `b → 0⁺`, uniformly in `t`. -/
theorem eventually_norm_iteratedDeriv_exp_neg_div_smul_le {ρ δ : ℝ} (hρ : 0 < ρ) {m : ℕ} (k : ℕ)
    {ψ : ℝ → E} (hψ : ContDiff ℝ m ψ) (hψ0 : ∀ t ∉ Icc ρ δ, ψ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t, ‖iteratedDeriv m (fun t ↦ exp (-t / b) • ψ t) t‖ ≤ ε * b ^ k := by
  induction m generalizing ψ k ε with
  | zero =>
    obtain ⟨M, hM⟩ :=
      hψ.continuous.bounded_above_of_compact_support (.intro isCompact_Icc hψ0)
    simpa only [iteratedDeriv_zero] using
      eventually_norm_exp_neg_div_smul_le hρ k hM (fun t ht ↦ hψ0 t fun h ↦ ht.not_ge h.1) hε
  | succ m ih =>
    have hψm : ContDiff ℝ m ψ := hψ.of_le (by exact_mod_cast m.le_succ)
    have hψ' : ContDiff ℝ m (deriv ψ) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hψ
      exact hψ.2.2
    have hψ'0 : ∀ t ∉ Icc ρ δ, deriv ψ t = 0 := fun t ht ↦
      deriv_of_notMem_tsupport fun h ↦ ht <| closure_minimal
        (Function.support_subset_iff'.2 hψ0) isClosed_Icc h
    filter_upwards [ih k hψ' hψ'0 (half_pos hε), ih (k + 1) hψm hψ0 (half_pos hε),
      self_mem_nhdsWithin] with b h1 h2 (hb : 0 < b) t
    have hexp : ContDiff ℝ m fun t : ℝ ↦ exp (-t / b) := contDiff_exp.comp (by fun_prop)
    have hder : deriv (fun t ↦ exp (-t / b) • ψ t) =
        (fun t ↦ exp (-t / b) • deriv ψ t) - b⁻¹ • fun t ↦ exp (-t / b) • ψ t := by
      funext s
      refine (((hasDerivAt_exp_neg_div b s).smul
        (hψ.differentiable (by simp) s).hasDerivAt).congr_deriv ?_).deriv
      simp only [Pi.sub_apply, Pi.smul_apply, smul_smul, neg_smul, sub_eq_add_neg,
        div_eq_inv_mul, mul_neg]
    have hc1 : ContDiffAt ℝ m (fun t ↦ exp (-t / b) • deriv ψ t) t := (hexp.smul hψ').contDiffAt
    have hc2 : ContDiffAt ℝ m (b⁻¹ • fun t ↦ exp (-t / b) • ψ t) t :=
      (hexp.smul hψm).contDiffAt.const_smul b⁻¹
    rw [iteratedDeriv_succ', hder, iteratedDeriv_sub hc1 hc2, iteratedDeriv_const_smul_field]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_of_nonneg (inv_nonneg.2 hb.le)]
    calc _ ≤ ε / 2 * b ^ k + b⁻¹ * (ε / 2 * b ^ (k + 1)) :=
          add_le_add (h1 t) (mul_le_mul_of_nonneg_left (h2 t) (inv_nonneg.2 hb.le))
      _ = ε * b ^ k := by field_simp; ring

end TauCeti
