/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Order.Field

/-!
# Power-growth exponents

Given a family of counts `N : α → ℝ≥0∞` along a filter `l` and a scale family `r : α → ℝ≥0`
tending to `0⁺`, the upper and lower power-growth exponents are the infima of the exponents
`d : ℝ≥0` such that `N a ≤ (r a)⁻¹ ^ d` eventually, respectively frequently, along `l`.

Because any finite constant factor `C` is absorbed by raising the exponent `d` slightly
(`ENNReal.eventually_mul_inv_rpow_le`), these exponents are unchanged by finite multiplicative
factors, by rescaling the argument `ε ↦ a * ε` for any `a > 0`, and—for antitone `N`—by
restricting `ε` to a geometric sequence `c * ρ ^ k` with `c > 0` and `0 < ρ < 1`.

## Main results

* `Filter.Tendsto.iInf_eventually_le_inv_rpow_le_of_le_mul` and
  `Filter.Tendsto.iInf_frequently_le_inv_rpow_le_of_le_mul`: an eventual bound `N a ≤ C * M a`
  with finite `C` preserves the inequality between upper and lower power-growth exponents.
* `TauCeti.iInf_eventually_le_inv_rpow_comp_const_mul` and
  `TauCeti.iInf_frequently_le_inv_rpow_comp_const_mul`: rescaling the argument by `a > 0` does
  not change either exponent.
* `TauCeti.tendsto_mul_pow_nhdsGT_zero`: a geometric sequence `c * ρ ^ k` with `0 < c` and
  `0 < ρ < 1` tends to `0⁺`.
* `Antitone.iInf_eventually_le_inv_rpow_eq_geometric` and
  `Antitone.iInf_frequently_le_inv_rpow_eq_geometric`: for an antitone `N : ℝ≥0 → ℝ≥0∞`, both
  exponents can be computed along any geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-- An eventual bound `N a ≤ C * M a` with finite `C`, along scales `r a → 0⁺`, bounds the upper
power-growth exponent of `N` by that of `M`. -/
theorem Filter.Tendsto.iInf_eventually_le_inv_rpow_le_of_le_mul {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [h, hd₀, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)]
    with a ha hMa hpow
  exact ha.trans ((mul_le_mul_right hMa C).trans hpow)

/-- An eventual bound `N a ≤ C * M a` with finite `C`, along scales `r a → 0⁺`, bounds the lower
power-growth exponent of `N` by that of `M`. -/
theorem Filter.Tendsto.iInf_frequently_le_inv_rpow_le_of_le_mul {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  refine hd₀.mp ?_
  filter_upwards [h, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)]
    with a ha hpow hMa
  exact ha.trans ((mul_le_mul_right hMa C).trans hpow)

namespace TauCeti

private theorem coe_mul_inv_rpow (a ε d : ℝ≥0) :
    ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) = (a : ℝ≥0∞)⁻¹ ^ (d : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  rw [ENNReal.coe_mul, ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg]

private theorem inv_rpow_ne_top {a : ℝ≥0} (ha : 0 < a) (d : ℝ≥0) :
    (a : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne'))

private theorem iInf_eventually_le_inv_rpow_comp_const_mul_le (M : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0}
    (ha : 0 < a) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [(tendsto_const_mul_nhdsGT_zero ha).eventually hd₀,
    ENNReal.eventually_mul_inv_rpow_le (inv_rpow_ne_top ha d₀) hlt] with ε hε hpow
  exact hε.trans ((coe_mul_inv_rpow a ε d₀).le.trans hpow)

/-- Rescaling the scale parameter by a positive constant `a` does not change the upper
power-growth exponent as `ε → 0⁺`. -/
theorem iInf_eventually_le_inv_rpow_comp_const_mul (M : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm (iInf_eventually_le_inv_rpow_comp_const_mul_le M ha) ?_
  simpa [mul_inv_cancel_left₀ ha.ne'] using
    iInf_eventually_le_inv_rpow_comp_const_mul_le (fun ε => M (a * ε)) (inv_pos.2 ha)

private theorem iInf_frequently_le_inv_rpow_comp_const_mul_le (M : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0}
    (ha : 0 < a) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
    refine (tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).frequently
      (p := fun ε : ℝ≥0 => M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ)) ?_
    simpa only [mul_inv_cancel_left₀ ha.ne'] using hd₀
  refine hfreq.mp ?_
  filter_upwards [ENNReal.eventually_mul_inv_rpow_le (inv_rpow_ne_top ha d₀) hlt] with ε hpow hε
  exact hε.trans ((coe_mul_inv_rpow a ε d₀).le.trans hpow)

/-- Rescaling the scale parameter by a positive constant `a` does not change the lower
power-growth exponent as `ε → 0⁺`. -/
theorem iInf_frequently_le_inv_rpow_comp_const_mul (M : ℝ≥0 → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm (iInf_frequently_le_inv_rpow_comp_const_mul_le M ha) ?_
  simpa [mul_inv_cancel_left₀ ha.ne'] using
    iInf_frequently_le_inv_rpow_comp_const_mul_le (fun ε => M (a * ε)) (inv_pos.2 ha)

/-- A geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1` in `ℝ≥0` tends to `0⁺`. -/
theorem tendsto_mul_pow_nhdsGT_zero {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun k : ℕ => c * ρ ^ k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul c,
      Eventually.of_forall fun k => mul_pos hc (pow_pos hρ₀ k)⟩

end TauCeti

/-- For an antitone function `N : ℝ≥0 → ℝ≥0∞`, the upper power-growth exponent as `ε → 0⁺` can be
computed along any geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Antitone.iInf_eventually_le_inv_rpow_eq_geometric {N : ℝ≥0 → ℝ≥0∞} (hN : Antitone N)
    {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        N (c * ρ ^ k) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hlim := TauCeti.tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁
  refine le_antisymm ?_ (le_iInf₂ fun d hd => iInf₂_le d (hlim.eventually hd))
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 hd₀
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ K)),
    ENNReal.eventually_mul_inv_rpow_le (TauCeti.inv_rpow_ne_top hρ₀ d₀) hlt] with ε ⟨hε₀, hε⟩ hpow
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hε₀ hc)
    ((div_lt_iff₀' hc).2 (hε.trans_le (mul_le_mul_right (pow_le_one₀ hρ₀.le hρ₁.le) c))).le hρ₀ hρ₁
  rw [lt_div_iff₀' hc] at hk₁
  rw [div_le_iff₀' hc] at hk₂
  have hKk : K ≤ k + 1 := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ hρ₀ hρ₁).1 (lt_of_mul_lt_mul_left (hk₁.trans hε) hc.le)
    omega
  have hinv : ((c * ρ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (ρ : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul]
    refine ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 ?_)
    rw [pow_succ, ← mul_assoc, mul_comm ρ]
    exact mul_le_mul_left hk₂ ρ
  calc N ε ≤ N (c * ρ ^ (k + 1)) := hN hk₁.le
    _ ≤ ((c * ρ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hK _ hKk
    _ ≤ ((ρ : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞)⁻¹) ^ (d₀ : ℝ) := ENNReal.rpow_le_rpow hinv d₀.coe_nonneg
    _ = (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
      ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hpow

/-- For an antitone function `N : ℝ≥0 → ℝ≥0∞`, the lower power-growth exponent as `ε → 0⁺` can be
computed along any geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Antitone.iInf_frequently_le_inv_rpow_eq_geometric {N : ℝ≥0 → ℝ≥0∞} (hN : Antitone N)
    {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        N (c * ρ ^ k) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hlim := TauCeti.tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁
  refine le_antisymm (le_iInf₂ fun d hd => iInf₂_le d (hlim.frequently hd)) ?_
  refine le_iInf₂ fun d₀ hd₀ => ENNReal.le_of_forall_nnreal_gt fun d hd => iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hlim.eventually (ENNReal.eventually_mul_inv_rpow_le (TauCeti.inv_rpow_ne_top hρ₀ d₀) hlt))
  refine frequently_atTop.2 fun K => ?_
  set K' := max K K₀
  obtain ⟨ε, hεd, hε₀, hε⟩ :=
    (hd₀.and_eventually (Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ K')))).exists
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hε₀ hc)
    ((div_lt_iff₀' hc).2 (hε.trans_le (mul_le_mul_right (pow_le_one₀ hρ₀.le hρ₁.le) c))).le hρ₀ hρ₁
  rw [lt_div_iff₀' hc] at hk₁
  rw [div_le_iff₀' hc] at hk₂
  have hK'k : K' ≤ k := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ hρ₀ hρ₁).1 (lt_of_mul_lt_mul_left (hk₁.trans hε) hc.le)
    omega
  refine ⟨k, (le_max_left K K₀).trans hK'k, ?_⟩
  have hstep : ((c * ρ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) =
      (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
    rw [show c * ρ ^ (k + 1) = ρ * (c * ρ ^ k) by ring, TauCeti.coe_mul_inv_rpow]
  calc N (c * ρ ^ k) ≤ N ε := hN hk₂
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hεd
    _ ≤ ((c * ρ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 hk₁.le)) d₀.coe_nonneg
    _ = (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hstep
    _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hK₀ k ((le_max_right K K₀).trans hK'k)
