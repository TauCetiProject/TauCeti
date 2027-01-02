/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.HolderQuotient
public import TauCeti.Analysis.Holder.Little.Cusp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Hölder quotients of the power cusps `|x|^β`

These checks calibrate the full and little Hölder spaces on the real line with the power cusps
`|x|^β`, `0 < β ≤ 1`. The `α`-Hölder difference quotient of `|x|^β` between `0` and `h ≠ 0` is
`|h|^β / |h|^α = |h|^(β - α)` (`TauCeti.Examples.HolderCusp.dist_abs_rpow_div_rpow`).

* For `β = α` it is `1` at every scale, so the cusp `|x|^α` is not little `α`-Hölder.
* For `0 < β < α` it tends to `∞` as `h → 0`: at `α = 3/4`, `β = 1/4` and `h = 1/16` it is `4`.
  So `|x|^β` is not `α`-Hölder near `0`, and no cutoff changes that
  (`TauCeti.not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow`).
* For `0 < α < β ≤ 1` it tends to `0`: at `α = 1/4`, `β = 3/4` and `h = 1/16` it is `1/4`.
  Accordingly `|x|^β` is little `α`-Hölder although, for `β < 1`, it is not differentiable at `0`:
  little Hölder membership does not require smoothness.
* For every `g` differentiable at `0`, and `0 < α < 1`, the `α`-Hölder constant of `|x|^α - g`
  on any neighbourhood of `0` is at least `1`, since the quotients of `g` tend to `0`: smooth
  functions do not approximate the cusp in the Hölder seminorm.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace TauCeti.Examples.HolderCusp

/-- For `β > 0`, the distance between the values of `|x|^β` at `h` and at `0` is `|h| ^ β`. -/
theorem dist_abs_rpow_abs_zero_rpow {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    dist (|h| ^ β) (|(0 : ℝ)| ^ β) = |h| ^ β := by
  rw [abs_zero, Real.zero_rpow hβ.ne', Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) β)]

/-- The `α`-Hölder difference quotient of `|x|^β`, `β > 0`, between `0` and `h ≠ 0` is
`|h| ^ (β - α)`. -/
theorem dist_abs_rpow_div_rpow {α β : ℝ} (hβ : 0 < β) {h : ℝ} (hh : h ≠ 0) :
    dist (|h| ^ β) (|(0 : ℝ)| ^ β) / dist h 0 ^ α = |h| ^ (β - α) := by
  rw [dist_abs_rpow_abs_zero_rpow hβ, Real.dist_eq, sub_zero, Real.rpow_sub (abs_pos.2 hh)]

/-! ### Full Hölder spaces -/

/-- The cusp `|x|^α`, `α > 0`, has `α`-Hölder difference quotient `1` between `0` and every
`h ≠ 0`. -/
theorem dist_abs_rpow_div_rpow_self {α : ℝ} (hα : 0 < α) {h : ℝ} (hh : h ≠ 0) :
    dist (|h| ^ α) (|(0 : ℝ)| ^ α) / dist h 0 ^ α = 1 := by
  rw [dist_abs_rpow_div_rpow hα hh, sub_self, Real.rpow_zero]

/-- For `0 < β < α`, the `α`-Hölder difference quotient of `|x|^β` between `0` and `h` tends to
`∞` as `h → 0`. -/
theorem tendsto_dist_abs_rpow_div_rpow_atTop {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    Tendsto (fun h : ℝ ↦ dist (|h| ^ β) (|(0 : ℝ)| ^ β) / dist h 0 ^ α) (𝓝[≠] 0) atTop := by
  refine ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hβα)).comp tendsto_abs_nhdsNE_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (dist_abs_rpow_div_rpow hβ hh).symm

/-- At `α = 3/4`, `β = 1/4` and `h = 1/16`, the `α`-Hölder difference quotient of `|x|^β` between
`0` and `h` is `(1/16)^(-1/2) = 4`. -/
theorem dist_abs_rpow_div_rpow_one_quarter_three_quarters :
    dist (|(1 / 16 : ℝ)| ^ (1 / 4 : ℝ)) (|(0 : ℝ)| ^ (1 / 4 : ℝ)) /
      dist (1 / 16 : ℝ) 0 ^ (3 / 4 : ℝ) = 4 := by
  rw [dist_abs_rpow_div_rpow (by norm_num) (by norm_num),
    show |(1 / 16 : ℝ)| = (1 / 4) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Little Hölder spaces -/

/-- For `0 < α < β`, the `α`-Hölder difference quotient of `|x|^β` between `0` and `h` tends to
`0` as `h → 0`. -/
theorem tendsto_dist_abs_rpow_div_rpow_zero {α β : ℝ} (hαβ : α < β) (hβ : 0 < β) :
    Tendsto (fun h : ℝ ↦ dist (|h| ^ β) (|(0 : ℝ)| ^ β) / dist h 0 ^ α) (𝓝[≠] 0) (𝓝 0) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have h := ((Real.continuous_rpow_const hβα.le).tendsto 0).comp
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)
  rw [Real.zero_rpow hβα.ne'] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (dist_abs_rpow_div_rpow hβ hh).symm

/-- At `α = 1/4`, `β = 3/4` and `h = 1/16`, the `α`-Hölder difference quotient of `|x|^β` between
`0` and `h` is `(1/16)^(1/2) = 1/4`. -/
theorem dist_abs_rpow_div_rpow_three_quarters_one_quarter :
    dist (|(1 / 16 : ℝ)| ^ (3 / 4 : ℝ)) (|(0 : ℝ)| ^ (3 / 4 : ℝ)) /
      dist (1 / 16 : ℝ) 0 ^ (1 / 4 : ℝ) = 1 / 4 := by
  rw [dist_abs_rpow_div_rpow (by norm_num) (by norm_num),
    show |(1 / 16 : ℝ)| = (1 / 4) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For `0 < α < β ≤ 1`, the power `|x|^β` is little `α`-Hölder. -/
theorem memLittleHolder_abs_rpow {α β : ℝ≥0} (hαβ : α < β) (hβ : β ≤ 1) :
    MemLittleHolder α fun x : ℝ ↦ |x| ^ (β : ℝ) := by
  have h := holderWith_norm_rpow (E := ℝ) hβ
  simp only [Real.norm_eq_abs] at h
  exact h.memLittleHolder hαβ

/-- For `0 < β < 1`, the power `|x|^β` is not differentiable at `0`. -/
theorem not_differentiableAt_abs_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x| ^ β) 0 := by
  -- For `β < α < 1`, the `α`-Hölder quotients of `|x|^β` at `0` tend to `∞`, whereas those of a
  -- function differentiable at `0` tend to `0`.
  intro hd
  set α : ℝ≥0 := ⟨(β + 1) / 2, by positivity⟩
  have hα : (α : ℝ) = (β + 1) / 2 := NNReal.coe_mk _ _
  have hβα : β < α := by rw [hα]; linarith
  have hα1 : α < 1 := by rw [← NNReal.coe_lt_coe, hα, NNReal.coe_one]; linarith
  exact not_tendsto_atTop_of_tendsto_nhds (hd.tendsto_dist_div_rpow_nhdsNE hα1)
    (tendsto_dist_abs_rpow_div_rpow_atTop hβ0 hβα)

/-- **Smooth functions do not approximate the cusp.** For `0 < α < 1` and every `g` differentiable
at `0`, the `α`-Hölder constant of `|x|^α - g` on a neighbourhood of `0` is at least `1`. -/
theorem one_le_of_holderOnWith_abs_rpow_sub {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g 0) {C : ℝ≥0} {s : Set ℝ} (hs : s ∈ 𝓝 0)
    (h : HolderOnWith C α (fun x ↦ |x| ^ (α : ℝ) - g x) s) : 1 ≤ C := by
  refine one_le_of_holderOnWith_sub (f := fun x : ℝ ↦ |x| ^ (α : ℝ)) hs ?_
    (hg.tendsto_dist_div_rpow_nhdsNE hα1) h
  refine Eventually.of_forall fun x ↦ ge_of_eq ?_
  rw [dist_abs_rpow_abs_zero_rpow (NNReal.coe_pos.2 hα0), Real.dist_eq, sub_zero]

end TauCeti.Examples.HolderCusp
