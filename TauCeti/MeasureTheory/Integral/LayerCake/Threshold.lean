/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: the layer-cake formula in `ℝ≥0∞`.
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Integrating a comparison of distribution functions above a threshold

Let `f` and `g` be `ℝ≥0∞`-valued functions on two measure spaces, with measures `n` and `m`. If

`n {f > t} ≤ A t ^ a m {g > c t}` for every height `t ≥ t₀`,

then integrating against `δ t ^ (δ - 1) dt` bounds `∫ f ^ δ dn` by `t₀ ^ δ n(univ)`, which accounts
for the heights below `t₀`, plus `A δ / (a + δ)` times `∫ (g / c) ^ (a + δ) dm`
(`TauCeti.lintegral_rpow_le_add_of_measure_lt_le_rpow_mul`).

The factor `δ / (a + δ)` is what makes the bound useful for `a > 0`: it tends to `0` with `δ`. When
`dn = f dm`, `g = f` and `a = 1`, both integrals are comparable to `∫ f ^ (1 + δ) dm`, and for small
`δ` the last term can be absorbed. This is how reverse Hölder inequalities follow from level-set
estimates, as in F. W. Gehring, *The `Lᵖ`-integrability of the partial derivatives of a
quasiconformal mapping*, Acta Math. **130** (1973), 265–277.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- **A comparison of distribution functions above a threshold integrates.** Let `0 ≤ δ` and
`0 < a + δ`, let `g` be almost everywhere measurable, and suppose that

`n {f > t} ≤ A t ^ a m {g > c t}` for every finite `t > 0` with `t ≥ t₀`.

Then `∫ f ^ δ dn ≤ t₀ ^ δ n(univ) + A δ / (a + δ) ∫ (g / c) ^ (a + δ) dm`. No condition is placed on
`f`, `A`, `c` or `t₀`, and `f` and `g` may live on different spaces. -/
theorem lintegral_rpow_le_add_of_measure_lt_le_rpow_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {n : Measure α} {m : Measure β} {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hg : AEMeasurable g m) {a δ : ℝ} (hδ : 0 ≤ δ) (haδ : 0 < a + δ) {A c t₀ : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, 0 < t → t₀ ≤ t →
      n {x | (t : ℝ≥0∞) < f x} ≤ A * (t : ℝ≥0∞) ^ a * m {y | c * t < g y}) :
    ∫⁻ x, f x ^ δ ∂n ≤
      t₀ ^ δ * n univ + A * ENNReal.ofReal (δ / (a + δ)) * ∫⁻ y, (g y / c) ^ (a + δ) ∂m := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  -- The layer-cake integrands of the constant `t₀` and of `g / c`.
  set F₀ : ℝ → ℝ≥0∞ := fun t ↦ n {_x | ENNReal.ofReal t < t₀} * ENNReal.ofReal (t ^ (δ - 1))
  set F₁ : ℝ → ℝ≥0∞ := fun t ↦
    m {y | ENNReal.ofReal t < g y / c} * ENNReal.ofReal (t ^ (a + δ - 1))
  have hF₀ : Measurable F₀ := (n.measurable_measure_ofReal_lt fun _ ↦ t₀).mul (by fun_prop)
  have hF₁ : Measurable F₁ := (m.measurable_measure_ofReal_lt _).mul (by fun_prop)
  have hsplit : ∀ t ∈ Ioi (0 : ℝ), n {x | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (δ - 1)) ≤
      F₀ t + A * F₁ t := fun t (ht : 0 < t) ↦ by
    rcases lt_or_ge (ENNReal.ofReal t) t₀ with htt | htt
    · refine le_add_right ?_
      simp only [F₀, htt, ofPred_true]
      gcongr
      exact subset_univ _
    · refine le_add_left ?_
      have hpow : ENNReal.ofReal (t ^ (a + δ - 1)) =
          ENNReal.ofReal t ^ a * ENNReal.ofReal (t ^ (δ - 1)) := by
        rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add ht, add_sub_assoc]
      have hlt := h t.toNNReal (Real.toNNReal_pos.2 ht)
      rw [ENNReal.ofNNReal_toNNReal] at hlt
      calc _ ≤ A * ENNReal.ofReal t ^ a * m {y | c * ENNReal.ofReal t < g y} *
              ENNReal.ofReal (t ^ (δ - 1)) := mul_le_mul_left (hlt htt) _
        _ = A * F₁ t := by
          simp only [F₁, ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top)
            (.inr (ENNReal.ofReal_pos.2 ht).ne'), mul_comm _ c, hpow]
          ring
  have hI₀ : ENNReal.ofReal δ * ∫⁻ t in Ioi (0 : ℝ), F₀ t = t₀ ^ δ * n univ := by
    rw [← lintegral_const]
    exact (lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul n aemeasurable_const hδ).symm
  have hI₁ : ENNReal.ofReal (a + δ) * ∫⁻ t in Ioi (0 : ℝ), F₁ t = ∫⁻ y, (g y / c) ^ (a + δ) ∂m :=
    (lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul m (hg.div_const c) haδ).symm
  have hδ' : ENNReal.ofReal δ = ENNReal.ofReal (δ / (a + δ)) * ENNReal.ofReal (a + δ) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ haδ.ne']
  calc ∫⁻ x, f x ^ δ ∂n
      ≤ ENNReal.ofReal δ * ∫⁻ t in Ioi (0 : ℝ), (F₀ t + A * F₁ t) :=
        (n.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hδ).trans
          (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hsplit) _)
    _ = ENNReal.ofReal δ * (∫⁻ t in Ioi (0 : ℝ), F₀ t) +
          A * (ENNReal.ofReal δ * ∫⁻ t in Ioi (0 : ℝ), F₁ t) := by
        rw [lintegral_add_left hF₀, lintegral_const_mul _ hF₁]
        ring
    _ = _ := by
        rw [hI₀, hδ', mul_assoc (ENNReal.ofReal (δ / (a + δ))), hI₁, ← mul_assoc A]

end TauCeti
