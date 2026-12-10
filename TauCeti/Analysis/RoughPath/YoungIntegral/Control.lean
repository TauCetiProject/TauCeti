/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Sewing.Control
public import TauCeti.Analysis.RoughPath.YoungIntegral.Basic

/-!
# The Young–Loève estimate with controls

Let `ωX` and `ωY` be controls on `[a, b]` and `α, β ≥ 0` with `α + β > 1`. If the increments of
an integrator `X : ℝ → E` and of an integrand `Y : ℝ → E →L[𝕜] F` satisfy
`‖X t - X s‖ ≤ ωX(s, t) ^ α` and `‖Y t - Y s‖ ≤ ωY(s, t) ^ β` for `a ≤ s ≤ t ≤ b`, then the Young
integral `∫_s^t Y dX` is additive on `[a, b]`, it is the limit of the Riemann–Stieltjes sums
along partitions of vanishing mesh, and it satisfies the Young–Loève estimate
`‖∫_s^t Y dX - Y s (X t - X s)‖ ≤ 1 / (1 - 2 ^ (1 - (α + β))) ωX(s, t) ^ α ωY(s, t) ^ β`.
Moreover, for `α > 0` the indefinite integral `t ↦ ∫_a^t Y dX` has finite `1/α`-variation.

With `ωX`, `ωY` the `p`-th and `q`-th powers of the `p`- and `q`-variations of `X` and `Y`, and
`α = 1/p`, `β = 1/q`, this is the Young–Loève estimate for paths of finite `p`- and
`q`-variation with `1/p + 1/q > 1`. With `ωX = ωY` the length control `t - s` it is Young's
theorem for Hölder paths, with constants `1`.

The defect of the Young increments `(u, v) ↦ Y u (X v - X u)` is `(Y s - Y u) (X t - X u)`, of
size at most `ωX(s, t) ^ α ωY(s, t) ^ β = ω(s, t) ^ (α + β)` for the control
`ω = ωX ^ (α / (α + β)) ωY ^ (β / (α + β))` (`TauCeti.ControlOn.rpowMulRpow`), so the sewing
lemma with a control applies.

## Main results

* `TauCeti.norm_youngIncrement_defect_le_control`: the defect bound.
* `TauCeti.youngIntegral_control`: additivity and the Young–Loève estimate.
* `TauCeti.hasPartitionLimit_youngIntegral_control`: the Riemann–Stieltjes sums converge to the
  Young integral.
* `TauCeti.norm_youngIntegral_le_control`: the increment bound
  `‖∫_s^t Y dX‖ ≤ (‖Y s‖ + K ωY(s, t) ^ β) ωX(s, t) ^ α`.
* `TauCeti.rEVariationOn_youngIntegral_le_control`: the `1/α`-variation of `t ↦ ∫_a^t Y dX` on
  `[a, b]` is at most `(‖Y a‖ + (1 + K) ωY(a, b) ^ β) ωX(a, b) ^ α`.

Here `K = 1 / (1 - 2 ^ (1 - (α + β)))`.

## References

* T. J. Lyons, M. Caruana and T. Lévy, *Differential Equations Driven by Rough Paths*, Springer,
  2007, Theorem 1.16.
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, Theorem 6.8.
-/

public section

noncomputable section

open Set
open scoped NNReal ENNReal

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : ℝ} {α β : ℝ≥0} {ωX ωY : ControlOn ℝ (Icc a b)}
  {X : ℝ → E} {Y : ℝ → E →L[𝕜] F}

/-- The defect of the Young increments of `X` and `Y` on `[a, b]` is at most
`ωX(s, t) ^ α ωY(s, t) ^ β` when `‖X t - X s‖ ≤ ωX(s, t) ^ α` and `‖Y t - Y s‖ ≤ ωY(s, t) ^ β`
for `a ≤ s ≤ t ≤ b`. -/
theorem norm_youngIncrement_defect_le_control
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ))
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ))
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    ‖Y s (X t - X s) - Y s (X u - X s) - Y u (X t - X u)‖ ≤
      (ωX.toFun s t : ℝ) ^ (α : ℝ) * (ωY.toFun s t : ℝ) ^ (β : ℝ) := by
  have hdef : Y s (X t - X s) - Y s (X u - X s) - Y u (X t - X u) = (Y s - Y u) (X t - X u) := by
    rw [← map_sub, sub_sub_sub_cancel_right, sub_apply]
  have hsI : s ∈ Icc a b := ⟨hs, (hsu.trans hut).trans ht⟩
  have huI : u ∈ Icc a b := ⟨hs.trans hsu, hut.trans ht⟩
  have htI : t ∈ Icc a b := ⟨(hs.trans hsu).trans hut, ht⟩
  -- Shrinking the interval decreases the controls.
  have hωX : (ωX.toFun u t : ℝ) ^ (α : ℝ) ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ) := by
    gcongr
    exact ωX.toFun_le_toFun_left hsI huI htI hsu hut
  have hωY : (ωY.toFun s u : ℝ) ^ (β : ℝ) ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ) := by
    gcongr
    exact ωY.toFun_le_toFun_right hsI huI htI hsu hut
  have hYn : ‖Y s - Y u‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ) := by
    rw [norm_sub_rev]
    exact (hY s u hs hsu (hut.trans ht)).trans hωY
  rw [hdef, mul_comm]
  calc ‖(Y s - Y u) (X t - X u)‖ ≤ ‖Y s - Y u‖ * ‖X t - X u‖ := (Y s - Y u).le_opNorm _
    _ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ) * (ωX.toFun s t : ℝ) ^ (α : ℝ) :=
      mul_le_mul hYn ((hX u t (hs.trans hsu) hut ht).trans hωX) (norm_nonneg _)
        ((norm_nonneg _).trans hYn)

/-- For `α + β > 0` there is a control `ω` with `ω ^ (α + β) = ωX ^ α ωY ^ β`, namely
`ωX ^ (α / (α + β)) ωY ^ (β / (α + β))`. -/
private theorem exists_controlOn_rpow_eq (hαβ : 0 < (α : ℝ) + β) :
    ∃ ω : ControlOn ℝ (Icc a b), ∀ s t, (ω.toFun s t : ℝ) ^ ((α : ℝ) + β) =
      (ωX.toFun s t : ℝ) ^ (α : ℝ) * (ωY.toFun s t : ℝ) ^ (β : ℝ) := by
  refine ⟨ωX.rpowMulRpow ωY (div_nonneg α.coe_nonneg hαβ.le) (div_nonneg β.coe_nonneg hαβ.le)
    (by rw [← add_div, div_self hαβ.ne']), fun s t ↦ ?_⟩
  rw [ControlOn.rpowMulRpow_toFun, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hαβ.ne', div_mul_cancel₀ _ hαβ.ne']

variable [CompleteSpace F]

/-- **The Young–Loève estimate with controls** (Lyons–Caruana–Lévy, Theorem 1.16;
Friz–Victoir, Theorem 6.8): let `ωX`, `ωY` be controls on `[a, b]` and `α + β > 1`. If
`‖X t - X s‖ ≤ ωX(s, t) ^ α` and `‖Y t - Y s‖ ≤ ωY(s, t) ^ β` for `a ≤ s ≤ t ≤ b`, then the
Young integral is additive on `[a, b]` and
`‖∫_s^t Y dX - Y s (X t - X s)‖ ≤ 1 / (1 - 2 ^ (1 - (α + β))) ωX(s, t) ^ α ωY(s, t) ^ β` for
`a ≤ s ≤ t ≤ b`. -/
theorem youngIntegral_control (hαβ : 1 < (α : ℝ) + β)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ))
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ)) :
    (∀ s u t, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
      youngIntegral X Y s t = youngIntegral X Y s u + youngIntegral X Y u t) ∧
    ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖youngIntegral X Y s t - Y s (X t - X s)‖ ≤
        1 / (1 - 2 ^ (1 - ((α : ℝ) + β))) * (ωX.toFun s t : ℝ) ^ (α : ℝ) *
          (ωY.toFun s t : ℝ) ^ (β : ℝ) := by
  obtain ⟨ω, hω⟩ := exists_controlOn_rpow_eq (a := a) (b := b) (ωX := ωX) (ωY := ωY)
    (zero_lt_one.trans hαβ)
  have hδ := fun s u t (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) ↦
    (norm_youngIncrement_defect_le_control hX hY hs hsu hut ht).trans_eq (hω s t).symm
  simp only [youngIntegral_def]
  refine ⟨fun s u t hs hsu hut ht ↦ (sewing_add_adjacent_control hαβ ω hδ hs hsu hut ht).symm,
    fun s t hs hst ht ↦ ?_⟩
  rw [mul_assoc, ← hω]
  exact norm_sewing_sub_le_control hαβ ω hδ hs hst ht

/-- Under the hypotheses of the Young–Loève estimate `TauCeti.youngIntegral_control`, the
Riemann–Stieltjes sums `∑ Y u_k (X u_{k+1} - X u_k)` along partitions of `[s, t]` converge to
`∫_s^t Y dX` as the mesh tends to zero, for `a ≤ s` and `t ≤ b`. -/
theorem hasPartitionLimit_youngIntegral_control (hαβ : 1 < (α : ℝ) + β)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ))
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ))
    {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    HasPartitionLimit (fun u v ↦ Y u (X v - X u)) s t (youngIntegral X Y s t) := by
  obtain ⟨ω, hω⟩ := exists_controlOn_rpow_eq (a := a) (b := b) (ωX := ωX) (ωY := ωY)
    (zero_lt_one.trans hαβ)
  rw [youngIntegral_def]
  exact hasPartitionLimit_sewing_control hαβ ω (fun s u t hs hsu hut ht ↦
    (norm_youngIncrement_defect_le_control hX hY hs hsu hut ht).trans_eq (hω s t).symm) hs ht

/-- **The increment of a Young integral**: under the hypotheses of the Young–Loève estimate
`TauCeti.youngIntegral_control`,
`‖∫_s^t Y dX‖ ≤ (‖Y s‖ + 1 / (1 - 2 ^ (1 - (α + β))) ωY(s, t) ^ β) ωX(s, t) ^ α` for
`a ≤ s ≤ t ≤ b`. -/
theorem norm_youngIntegral_le_control (hαβ : 1 < (α : ℝ) + β)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ))
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ))
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖youngIntegral X Y s t‖ ≤
      (‖Y s‖ + 1 / (1 - 2 ^ (1 - ((α : ℝ) + β))) * (ωY.toFun s t : ℝ) ^ (β : ℝ)) *
        (ωX.toFun s t : ℝ) ^ (α : ℝ) := by
  have h₁ := (youngIntegral_control hαβ hX hY).2 s t hs hst ht
  have h₂ : ‖Y s (X t - X s)‖ ≤ ‖Y s‖ * (ωX.toFun s t : ℝ) ^ (α : ℝ) :=
    (Y s).le_opNorm_of_le (hX s t hs hst ht)
  calc ‖youngIntegral X Y s t‖
      ≤ ‖youngIntegral X Y s t - Y s (X t - X s)‖ + ‖Y s (X t - X s)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

/-- **The indefinite Young integral has finite variation**: under the hypotheses of the
Young–Loève estimate `TauCeti.youngIntegral_control` and for `α > 0`, the `1/α`-variation of
`t ↦ ∫_a^t Y dX` on `[a, b]` is at most
`(‖Y a‖ + (1 + 1 / (1 - 2 ^ (1 - (α + β)))) ωY(a, b) ^ β) ωX(a, b) ^ α`. -/
theorem rEVariationOn_youngIntegral_le_control (hα : 0 < α) (hαβ : 1 < (α : ℝ) + β)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖X t - X s‖ ≤ (ωX.toFun s t : ℝ) ^ (α : ℝ))
    (hY : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖Y t - Y s‖ ≤ (ωY.toFun s t : ℝ) ^ (β : ℝ)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) (fun t ↦ youngIntegral X Y a t) (Icc a b) ≤
      ENNReal.ofReal (‖Y a‖ + (1 + 1 / (1 - 2 ^ (1 - ((α : ℝ) + β)))) *
        (ωY.toFun a b : ℝ) ^ (β : ℝ)) * (ωX.toFun a b : ℝ≥0∞) ^ (α : ℝ) := by
  set K : ℝ := 1 / (1 - 2 ^ (1 - ((α : ℝ) + β)))
  have hK : 0 ≤ K := one_div_nonneg.2 (sub_nonneg.2
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)))
  refine rEVariationOn_inv_le_of_controlOn ωX hα fun x y hx hxy hy ↦ ?_
  have hxI : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, hx.trans (hxy.trans hy)⟩
  have hbI : b ∈ Icc a b := ⟨hx.trans (hxy.trans hy), le_rfl⟩
  -- The integrand is bounded on `[a, b]` and its control is largest on `[a, b]`.
  have hYx : ‖Y x‖ ≤ ‖Y a‖ + (ωY.toFun a b : ℝ) ^ (β : ℝ) := by
    calc ‖Y x‖ ≤ ‖Y a‖ + ‖Y x - Y a‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by
        gcongr
        refine (hY a x le_rfl hx (hxy.trans hy)).trans ?_
        gcongr
        exact ωY.toFun_le_toFun_right haI hxI hbI hx (hxy.trans hy)
  have hωY : (ωY.toFun x y : ℝ) ^ (β : ℝ) ≤ (ωY.toFun a b : ℝ) ^ (β : ℝ) := by
    gcongr
    exact (ωY.toFun_le_toFun_left haI hxI hyI hx hxy).trans
      (ωY.toFun_le_toFun_right haI hyI hbI (hx.trans hxy) hy)
  have hadd := (youngIntegral_control hαβ hX hY).1 a x y le_rfl hx hxy hy
  rw [edist_dist, dist_eq_norm, hadd, add_sub_cancel_left,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg (ωX.toFun x y).coe_nonneg
      α.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((norm_youngIntegral_le_control hαβ hX hY hx hxy hy).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  calc ‖Y x‖ + K * (ωY.toFun x y : ℝ) ^ (β : ℝ)
      ≤ ‖Y a‖ + (ωY.toFun a b : ℝ) ^ (β : ℝ) + K * (ωY.toFun a b : ℝ) ^ (β : ℝ) := by
        gcongr
    _ = ‖Y a‖ + (1 + K) * (ωY.toFun a b : ℝ) ^ (β : ℝ) := by ring

end TauCeti
