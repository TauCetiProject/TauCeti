/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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

end TauCeti
