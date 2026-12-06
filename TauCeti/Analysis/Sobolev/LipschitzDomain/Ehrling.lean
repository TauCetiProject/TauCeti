/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Ehrling's inequality on `H¹₀` of a bounded Lipschitz domain

Let `Ω ⊆ ℝ^{n+1}` be a bounded Lipschitz domain and `2 ≤ p < ∞`. For every `ε > 0` there is a
constant `C` such that every `u ∈ H¹₀(Ω)` with `∇u ∈ Lᵖ(Ω)` satisfies

`‖u‖_{Lᵖ(Ω)} ≤ ε ‖∇u‖_{Lᵖ(Ω)} + C ‖∇u‖_{L²(Ω)}`

(`TauCeti.W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain`).

Such a `u` lies in `W^{1,p}_0(Ω)`, since the complement of the bounded Lipschitz domain `Ω` has
measure density bounded below
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). The value
map `W^{1,p}_0(Ω) → Lᵖ(Ω)` is compact (Rellich–Kondrachov, `TauCeti.W1p0.isCompactOperator_valueL`)
and `Lᵖ(Ω) → L²(Ω)` is injective, so Ehrling's inequality
(`IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm`) bounds `‖u‖_{Lᵖ}` by
`ε ‖u‖_{W^{1,p}} + C_ε ‖u‖_{L²}`. The Poincaré inequality on a ball containing `Ω` bounds
`‖u‖_{L²}` by `‖∇u‖_{L²}`, and the term `ε ‖u‖_{Lᵖ}` is absorbed.

The inequality absorbs the lower-order term `‖u‖_{Lᵖ(Ω)}` of global `W^{1,p}` estimates for
divergence-form equations, where the energy estimate bounds `‖∇u‖_{L²(Ω)}` by the data.

## References

* G. Ehrling, *On a type of eigenvalue problem for certain elliptic differential operators*,
  Math. Scand. **2** (1954), 267–285.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

attribute [local instance] W1p0.instNormedAddCommGroup

/-- The real form of
`TauCeti.W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain`. -/
private theorem exists_toReal_eLpNorm_value_le {p : ℝ≥0∞}
    (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hL : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω 2, u ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      (eLpNorm (W1p.value u) p (volume.restrict Ω)).toReal ≤
        ε * (eLpNorm (W1p.gradient u) p (volume.restrict Ω)).toReal +
          C * (eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)).toReal := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  set μ := volume.restrict (Ω : Set E)
  -- Ehrling's inequality for `W^{1,p}_0(Ω) → Lᵖ(Ω) → L²(Ω)`, with `ε' = min ε 1 / 2 ≤ 1 / 2`.
  set ε' := min ε 1 / 2
  have hε' : 0 < ε' := half_pos (lt_min hε one_pos)
  obtain ⟨C₁, hC₁, hE⟩ := IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm
    (i := (W1p0.valueL (mu := volume) (Omega := Ω) (p := p)).toLinearMap)
    (W1p0.isCompactOperator_valueL hp_top hΩ) (Lp.ofExponentLEL_injective (𝕜 := ℝ) hp) hε'
  -- The Poincaré inequality `‖u‖_{L²(Ω)} ≤ 2R ‖∇u‖_{L²(Ω)}` for `Ω ⊆ B(0, R)`.
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : E)).1 hΩ
  set R := max R₀ 0
  have hR : (Ω : Set E) ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  refine ⟨2 * C₁ * (2 * R),
    mul_nonneg (mul_nonneg zero_le_two hC₁) (mul_nonneg zero_le_two (le_max_right _ _)),
    fun u hu0 hgp => ?_⟩
  obtain ⟨θ, hθ, hdens⟩ := hL.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff
    (μ := (volume : Measure E)) hΩ.isCompact_frontier one_pos
  obtain ⟨w, hw0, hwv, hwg⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hp_top hΩ hθ one_pos
      hdens hu0 hgp
  set X := eLpNorm (W1p.gradient u) p μ
  set Y := eLpNorm (W1p.value u) p μ
  set W := eLpNorm (W1p.gradient u) 2 μ
  -- Ehrling's inequality at `w`, read in `eLpNorm`: `Y ≤ ε' (Y + X) + C₁ ‖u‖_{L²(Ω)}`.
  have hEw := hE ⟨w, hw0⟩
  simp only [ContinuousLinearMap.coe_coe, W1p0.valueL_apply] at hEw
  have h1 : ‖W1p.value w‖ = Y.toReal := by rw [Lp.norm_def, eLpNorm_congr_ae hwv]
  have h2 : ‖Lp.ofExponentLEL ℝ ℝ hp (W1p.value w)‖ = ‖W1p.value u‖ := by
    rw [Lp.norm_def, Lp.coeFn_ofExponentLEL, eLpNorm_congr_ae hwv, Lp.norm_def]
  have hnormw : ‖(w : W1p volume Ω p)‖ ≤ Y.toReal + X.toReal := by
    refine (W1p.norm_le_norm_value_add_norm_gradient w).trans_eq ?_
    rw [h1, Lp.norm_def, eLpNorm_congr_ae hwg]
  have hEreal : Y.toReal ≤ ε' * (Y.toReal + X.toReal) + C₁ * ‖W1p.value u‖ := by
    rw [← h1, ← h2]
    exact hEw.trans (add_le_add_left (mul_le_mul_of_nonneg_left (h1 ▸ hnormw) hε'.le) _)
  have hP : ‖W1p.value u‖ ≤ 2 * R * W.toReal := by
    rw [← Lp.norm_def]
    exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR hu0
  -- Absorb `ε' Y`: `Y ≤ ε X + 2 C₁ (2R) W`.
  have hε'1 : ε' ≤ 1 / 2 := by
    simp only [ε']
    linarith [min_le_right ε 1]
  have hε'ε : ε' ≤ ε / 2 := by
    simp only [ε']
    linarith [min_le_left ε 1]
  nlinarith [mul_nonneg (sub_nonneg.2 hε'1) (ENNReal.toReal_nonneg (a := Y)),
    mul_nonneg (sub_nonneg.2 hε'ε) (ENNReal.toReal_nonneg (a := X)),
    mul_le_mul_of_nonneg_left hP hC₁]

/-- **Ehrling's inequality on `W^{1,p}_0(Ω)`, with the Poincaré inequality.** Let `Ω ⊆ ℝ^{n+1}` be
a bounded Lipschitz domain and `2 ≤ p < ∞`. For every `ε > 0` there is `C` such that every
`u ∈ H¹₀(Ω)` with `∇u ∈ Lᵖ(Ω)` satisfies `‖u‖_{Lᵖ(Ω)} ≤ ε ‖∇u‖_{Lᵖ(Ω)} + C ‖∇u‖_{L²(Ω)}`. -/
theorem W1p.exists_eLpNorm_value_le_mul_eLpNorm_gradient_add_mul_of_isLipschitzDomain
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp_top : p ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hL : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω 2, u ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.gradient u) p (volume.restrict Ω) →
      eLpNorm (W1p.value u) p (volume.restrict Ω) ≤
        ENNReal.ofReal ε * eLpNorm (W1p.gradient u) p (volume.restrict Ω) +
          C * eLpNorm (W1p.gradient u) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨C, hC, h⟩ := exists_toReal_eLpNorm_value_le hp hp_top hΩ hL hε
  refine ⟨C.toNNReal, fun u hu0 hgp => ?_⟩
  -- All three norms are finite: `∇u ∈ Lᵖ(Ω)`, hence `u ∈ Lᵖ(Ω)` on the Lipschitz domain `Ω`.
  have hX := hgp.eLpNorm_ne_top
  have hY :=
    (W1p.memLp_value_of_memLp_gradient_of_isLipschitzDomain hp_top hL hΩ hgp).eLpNorm_ne_top
  have hW := Lp.eLpNorm_ne_top (W1p.gradient u)
  calc eLpNorm (W1p.value u) p (volume.restrict Ω)
      = ENNReal.ofReal (eLpNorm (W1p.value u) p (volume.restrict Ω)).toReal :=
        (ENNReal.ofReal_toReal hY).symm
    _ ≤ ENNReal.ofReal (ε * (eLpNorm (W1p.gradient u) p (volume.restrict Ω)).toReal +
          C * (eLpNorm (W1p.gradient u) 2 (volume.restrict Ω)).toReal) :=
        ENNReal.ofReal_le_ofReal (h u hu0 hgp)
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hε.le ENNReal.toReal_nonneg)
          (mul_nonneg hC ENNReal.toReal_nonneg), ENNReal.ofReal_mul hε.le,
          ENNReal.ofReal_toReal hX, ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hW,
          ENNReal.ofNNReal_toNNReal]

end TauCeti
