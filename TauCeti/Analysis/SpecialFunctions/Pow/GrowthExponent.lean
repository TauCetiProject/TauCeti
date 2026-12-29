/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Order.Field

/-!
# Comparisons of power-growth exponents

This file compares exponent infima of the form
`⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a)⁻¹ ^ d), d` and their `∃ᶠ` counterparts when two
`ℝ≥0∞`-valued counting functions `N` and `M` differ by a finite multiplicative constant, possibly
after rescaling the scale variable `ε ↦ a * ε` by a positive constant `a`.

## Main results

* `Filter.Tendsto.iInf_eventually_le_inv_rpow_le_of_le_const_mul` and
  `Filter.Tendsto.iInf_frequently_le_inv_rpow_le_of_le_const_mul`: comparison under an eventual
  bound `N a ≤ C * M a` along any family of scales `r a → 0⁺`.
* `TauCeti.iInf_eventually_le_inv_rpow_le_of_le_mul` and
  `TauCeti.iInf_frequently_le_inv_rpow_le_of_le_mul`: comparison under an eventual rescaled bound
  `N ε ≤ C * M (a * ε)` as `ε → 0⁺`.
* `TauCeti.iInf_eventually_le_inv_rpow_eq_of_le_mul_le` and
  `TauCeti.iInf_frequently_le_inv_rpow_eq_of_le_of_mul_le`: equality under eventual bounds
  `N ε ≤ M ε` and `M (a * ε) ≤ N ε` as `ε → 0⁺`.
* `Antitone.iInf_eventually_le_inv_rpow_eq_geometric` and
  `Antitone.iInf_frequently_le_inv_rpow_eq_geometric`: for antitone `N : ℝ≥0 → ℝ≥0∞`, restricting
  scales to a geometric sequence `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`) preserves both exponent
  infima.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- Along any family of scales tending to `0⁺`, a constant-factor bound `N a ≤ C * M a` with
finite `C` compares the upper exponent infima. -/
theorem _root_.Filter.Tendsto.iInf_eventually_le_inv_rpow_le_of_le_const_mul {α : Type*}
    {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₁ hd₁ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [h, hd₁, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)] with
    a ha hMa hε
  exact ha.trans ((by gcongr : C * M a ≤ C * (r a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hε)

/-- Along any family of scales tending to `0⁺`, a constant-factor bound `N a ≤ C * M a` with
finite `C` compares the lower exponent infima. -/
theorem _root_.Filter.Tendsto.iInf_frequently_le_inv_rpow_le_of_le_const_mul {α : Type*}
    {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₁ hd₁ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d (hd₁.mp ?_)
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [h, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)] with a ha hε hMa
  exact ha.trans ((by gcongr : C * M a ≤ C * (r a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hε)

/-- A multiplicative bound `N ε ≤ C * M (a * ε)` for small `ε > 0`, with finite `C` and `a > 0`,
compares the upper exponent infima. -/
theorem iInf_eventually_le_inv_rpow_le_of_le_mul {N M : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {a : ℝ≥0} (ha : 0 < a) (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ C * M (a * ε)) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₁ hd₁ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  filter_upwards [h, (tendsto_const_mul_nhdsGT_zero ha).eventually hd₁,
    ENNReal.eventually_mul_mul_inv_rpow_le hC ha hlt] with ε hε hMε hpow
  exact hε.trans ((by gcongr : C * M (a * ε) ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hpow)

/-- A multiplicative bound `N ε ≤ C * M (a * ε)` for small `ε > 0`, with finite `C` and `a > 0`,
compares the lower exponent infima. -/
theorem iInf_frequently_le_inv_rpow_le_of_le_mul {N M : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {a : ℝ≥0} (ha : 0 < a) (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ C * M (a * ε)) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_iInf₂ fun d₁ hd₁ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) :=
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).frequently
      (p := fun ε : ℝ≥0 ↦ M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ))
      (by simpa [mul_inv_cancel_left₀ ha.ne'] using hd₁)
  refine iInf₂_le d (hfreq.mp ?_)
  filter_upwards [h, ENNReal.eventually_mul_mul_inv_rpow_le hC ha hlt] with ε hε hpow hMε
  exact hε.trans ((by gcongr : C * M (a * ε) ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hpow)

/-- If `N ε ≤ M ε` and `M (a * ε) ≤ N ε` for small `ε > 0`, with `a > 0`, then `N` and `M`
have the same upper exponent infimum. -/
theorem iInf_eventually_le_inv_rpow_eq_of_le_of_mul_le {N M : ℝ≥0 → ℝ≥0∞} {a : ℝ≥0}
    (ha : 0 < a) (h₁ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ M ε)
    (h₂ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ N ε) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (tendsto_id.iInf_eventually_le_inv_rpow_le_of_le_const_mul (C := 1) ENNReal.one_ne_top
      (h₁.mono fun _ h ↦ by simpa using h))
    (iInf_eventually_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (inv_pos.2 ha)
      (((tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).eventually h₂).mono fun ε h ↦ by
        simpa [mul_inv_cancel_left₀ ha.ne'] using h))

/-- If `N ε ≤ M ε` and `M (a * ε) ≤ N ε` for small `ε > 0`, with `a > 0`, then `N` and `M`
have the same lower exponent infimum. -/
theorem iInf_frequently_le_inv_rpow_eq_of_le_of_mul_le {N M : ℝ≥0 → ℝ≥0∞} {a : ℝ≥0}
    (ha : 0 < a) (h₁ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ M ε)
    (h₂ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ N ε) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (tendsto_id.iInf_frequently_le_inv_rpow_le_of_le_const_mul (C := 1) ENNReal.one_ne_top
      (h₁.mono fun _ h ↦ by simpa using h))
    (iInf_frequently_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (inv_pos.2 ha)
      (((tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).eventually h₂).mono fun ε h ↦ by
        simpa [mul_inv_cancel_left₀ ha.ne'] using h))

/-- For an antitone function `N : ℝ≥0 → ℝ≥0∞`, restricting scales to a geometric sequence
`c * ρ ^ k` (`0 < c`, `0 < ρ < 1`) preserves the upper exponent infimum. -/
theorem _root_.Antitone.iInf_eventually_le_inv_rpow_eq_geometric {N : ℝ≥0 → ℝ≥0∞}
    (hN : Antitone N) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        N (c * ρ ^ k) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  refine le_antisymm ?_ (le_iInf₂ fun d hd ↦ iInf₂_le d (hlim.eventually hd))
  refine le_iInf₂ fun d₀ hd₀ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hd₀
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ M)),
    ENNReal.eventually_mul_mul_inv_rpow_le ENNReal.one_ne_top hρ₀ hlt] with ε ⟨hε₀, hε⟩ hpow
  obtain ⟨k, hMk, hk₁, hk₂⟩ := exists_ge_mul_pow_succ_lt_and_le hρ₁ hε₀ hε.le
  calc N ε ≤ N (c * ρ ^ (k + 1)) := hN hk₁.le
    _ ≤ ((c * ρ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hM _ (Nat.le_succ_of_le hMk)
    _ ≤ ((ρ * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
        ENNReal.rpow_le_rpow
          (ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 (by
            rw [pow_succ', mul_left_comm]
            gcongr)))
          d₀.coe_nonneg
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by simpa only [one_mul] using hpow

/-- For an antitone function `N : ℝ≥0 → ℝ≥0∞`, restricting scales to a geometric sequence
`c * ρ ^ k` (`0 < c`, `0 < ρ < 1`) preserves the lower exponent infimum. -/
theorem _root_.Antitone.iInf_frequently_le_inv_rpow_eq_geometric {N : ℝ≥0 → ℝ≥0∞}
    (hN : Antitone N) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        N (c * ρ ^ k) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  refine le_antisymm (le_iInf₂ fun d hd ↦ iInf₂_le d (hlim.frequently hd))
    (le_iInf₂ fun d₀ hd₀ ↦ ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_)
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hlim.eventually (ENNReal.eventually_mul_mul_inv_rpow_le ENNReal.one_ne_top hρ₀ hlt))
  refine iInf₂_le d (frequently_atTop.2 fun M ↦ ?_)
  set M' := max M K₀
  obtain ⟨ε, hεN, hε₀, hε⟩ :=
    (hd₀.and_eventually (Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ M')))).exists
  obtain ⟨k, hM'k, hk₁, hk₂⟩ := exists_ge_mul_pow_succ_lt_and_le hρ₁ hε₀ hε.le
  refine ⟨k, (le_max_left M K₀).trans hM'k, ?_⟩
  calc N (c * ρ ^ k) ≤ N ε := hN hk₂
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hεN
    _ ≤ ((ρ * (c * ρ ^ k) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
        ENNReal.rpow_le_rpow
          (ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 (by
            rw [mul_left_comm, ← pow_succ']
            exact hk₁.le)))
          d₀.coe_nonneg
    _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
        simpa only [one_mul, Function.comp_apply] using hK₀ k ((le_max_right M K₀).trans hM'k)

end TauCeti
