/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The Rubio de Francia iteration algorithm

This file develops the abstract **Rubio de Francia iteration algorithm** for an operator
`M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and a scaling constant `C : ℝ≥0∞`:

`rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x`.

When `M` is countably subadditive, positively homogeneous (for finite scalars), and bounded on
`Lᵖ(ν)` with constant `C ∈ (0, ∞)`, the majorant `H = rubioDeFrancia M C h` satisfies:

1. `h ≤ H` pointwise (`TauCeti.le_rubioDeFrancia`);
2. `‖H‖_{Lᵖ(ν)} ≤ 2 ‖h‖_{Lᵖ(ν)}` (`TauCeti.eLpNorm_rubioDeFrancia_le`);
3. `M H ≤ (2 * C) * H` pointwise (`TauCeti.apply_rubioDeFrancia_le`).

## Main declarations

* `TauCeti.rubioDeFrancia`: the Rubio de Francia iteration operator.
* `TauCeti.le_rubioDeFrancia`, `TauCeti.rubioDeFrancia_mono`, `TauCeti.rubioDeFrancia_zero`,
  `TauCeti.rubioDeFrancia_const_mul`: basic pointwise properties.
* `TauCeti.measurable_rubioDeFrancia`, `TauCeti.aemeasurable_rubioDeFrancia`: measurability.
* `TauCeti.apply_rubioDeFrancia_le` and `TauCeti.apply_rubioDeFrancia_le_of_aemeasurable`:
  the eigenfunction (`A₁`) bound `M (R h) ≤ (2 * C) * R h`.
* `TauCeti.eLpNorm_rubioDeFrancia_le` and `TauCeti.lintegral_rubioDeFrancia_rpow_le`:
  the `Lᵖ` norm bound `‖R h‖_p ≤ 2 ‖h‖_p`.

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Chapter 3.
-/

public section

namespace TauCeti

open MeasureTheory Filter
open scoped ENNReal NNReal

section Algorithm

variable {X : Type*}

/-- The **Rubio de Francia iteration operator** associated with an operator
`M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and scaling constant `C : ℝ≥0∞`:

`rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x`. -/
noncomputable def rubioDeFrancia (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞)
    (h : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x

/-- Unfolding lemma for `rubioDeFrancia`. -/
theorem rubioDeFrancia_def (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x :=
  (rfl)

/-- The Rubio de Francia majorant dominates the input function pointwise. -/
theorem le_rubioDeFrancia (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    h x ≤ rubioDeFrancia M C h x := by
  simpa [rubioDeFrancia_def] using
    le_tsum (f := fun k : ℕ ↦ (2 * C)⁻¹ ^ k * M^[k] h x) 0

/-- Monotonicity of `rubioDeFrancia` in the input function when `M` is monotone. -/
theorem rubioDeFrancia_mono {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : Monotone M) (C : ℝ≥0∞)
    {h₁ h₂ : X → ℝ≥0∞} (hle : h₁ ≤ h₂) :
    rubioDeFrancia M C h₁ ≤ rubioDeFrancia M C h₂ := fun x ↦
  tsum_le_tsum fun k ↦ by gcongr; exact hM.iterate k hle x

/-- If `M 0 = 0`, then `rubioDeFrancia M C 0 = 0`. -/
theorem rubioDeFrancia_zero {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : M 0 = 0) (C : ℝ≥0∞) (x : X) :
    rubioDeFrancia M C 0 x = 0 := by
  have hiter : ∀ k : ℕ, M^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hM]
  simp [rubioDeFrancia_def, hiter]

/-- Positive homogeneity of `rubioDeFrancia` for finite scalars when `M` is positively
homogeneous. -/
theorem rubioDeFrancia_const_mul {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x = c * M u x)
    (C : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) (h : X → ℝ≥0∞) (x : X) :
    rubioDeFrancia M C (fun y ↦ c * h y) x = c * rubioDeFrancia M C h x := by
  have hiter : ∀ k : ℕ, M^[k] (fun y ↦ c * h y) = fun y ↦ c * M^[k] h y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext y
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hhom c _ y hc]
  simp_rw [rubioDeFrancia_def, hiter, ← ENNReal.tsum_mul_left]
  congr 1; ext k; ring

/-- Measurability of `rubioDeFrancia M C h` when `M` preserves measurability. -/
theorem measurable_rubioDeFrancia [MeasurableSpace X] {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM : ∀ u, Measurable u → Measurable (M u)) (C : ℝ≥0∞) {h : X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (rubioDeFrancia M C h) := by
  have hiter : ∀ k : ℕ, Measurable (M^[k] h) := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  have hrew : rubioDeFrancia M C h =
      fun x ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, (2 * C)⁻¹ ^ k * M^[k] h x := by
    ext x; rw [rubioDeFrancia_def, ENNReal.tsum_eq_iSup_nat]
  rw [hrew]
  exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hiter k)

/-- Almost everywhere measurability of `rubioDeFrancia M C h` when `M` preserves a.e.
measurability. -/
theorem aemeasurable_rubioDeFrancia [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    (C : ℝ≥0∞) {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    AEMeasurable (rubioDeFrancia M C h) ν := by
  have hiter : ∀ k : ℕ, AEMeasurable (M^[k] h) ν := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  have hrew : rubioDeFrancia M C h =
      fun x ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, (2 * C)⁻¹ ^ k * M^[k] h x := by
    ext x; rw [rubioDeFrancia_def, ENNReal.tsum_eq_iSup_nat]
  rw [hrew]
  exact AEMeasurable.iSup fun N ↦
    Finset.aemeasurable_fun_sum _ fun k _ ↦ aemeasurable_const.mul (hiter k)

/-- Helper: shift-and-bound step shared by `apply_rubioDeFrancia_le` and its a.e. variant. -/
private theorem tsum_apply_rubioDeFrancia_le {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) (h : X → ℝ≥0∞) (x : X) :
    ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x ≤ (2 * C) * rubioDeFrancia M C h x := by
  have h2C0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  have h2Ctop : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hCtop
  have hinv_ne_top : (2 * C)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h2C0
  calc ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x
      ≤ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k + 1] h x := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [Function.iterate_succ_apply']
        exact hhom ((2 * C)⁻¹ ^ k) (M^[k] h) x (ENNReal.pow_ne_top hinv_ne_top)
    _ = (2 * C) * ∑' k : ℕ, (2 * C)⁻¹ ^ (k + 1) * M^[k + 1] h x := by
        rw [← ENNReal.tsum_mul_left]
        congr 1; ext k
        rw [pow_succ', ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel h2C0 h2Ctop, one_mul]
    _ ≤ (2 * C) * rubioDeFrancia M C h x := by
        gcongr
        rw [rubioDeFrancia_def, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N ↦ le_iSup_of_le (N + 1) ?_
        rw [Finset.sum_range_succ']
        exact le_self_add

/-- **The eigenfunction (`A₁`) property of the Rubio de Francia majorant.** If `M` is countably
subadditive and positively homogeneous for finite scalars, and `0 < C < ∞`, then
`M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x`. -/
theorem apply_rubioDeFrancia_le {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞) (x : X), M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) (h : X → ℝ≥0∞) (x : X) :
    M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x :=
  (hsub (fun k y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x).trans
    (tsum_apply_rubioDeFrancia_le hhom hC0 hCtop h x)

/-- Variant of `TauCeti.apply_rubioDeFrancia_le` where countable subadditivity is only assumed
for sequences of almost everywhere measurable functions. -/
theorem apply_rubioDeFrancia_le_of_aemeasurable [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) ν) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) (x : X) :
    M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x := by
  have hiter_meas : ∀ k : ℕ, AEMeasurable (M^[k] h) ν := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  exact (hsub (fun k y ↦ (2 * C)⁻¹ ^ k * M^[k] h y)
    (fun k ↦ (hiter_meas k).const_mul _) x).trans
    (tsum_apply_rubioDeFrancia_le hhom hC0 hCtop h x)

/-- Helper: scaling `eLpNorm` of an `ℝ≥0∞`-valued function by a finite constant `c`. -/
private theorem eLpNorm_const_mul_le [MeasurableSpace X] {ν : Measure X} {c : ℝ≥0∞} (hc : c ≠ ∞)
    {u : X → ℝ≥0∞} (hu : AEMeasurable u ν) (p : ℝ≥0∞) :
    eLpNorm (fun y ↦ c * u y) p ν ≤ c * eLpNorm u p ν := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero (hu.const_mul c).aestronglyMeasurable,
      eLpNorm_exponent_zero hu.aestronglyMeasurable, mul_zero]
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top (hu.const_mul c).aestronglyMeasurable,
      eLpNorm_exponent_top hu.aestronglyMeasurable, eLpNormEssSup, eLpNormEssSup]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (f := u) (μ := ν)] with x hx
    exact mul_le_mul_right hx c
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hu.const_mul c).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hu.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have hrew : (fun y ↦ (c * u y) ^ p.toReal) = fun y ↦ c ^ p.toReal * u y ^ p.toReal := by
      ext y; exact ENNReal.mul_rpow_of_nonneg _ _ hpr.le
    rw [hrew, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr.le hc),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

/-- **The `Lᵖ` norm bound for the Rubio de Francia majorant.** If `1 ≤ p`, `0 < C < ∞`, and
`M` preserves a.e. measurability and is bounded on `Lᵖ(ν)` with constant `C`, then
`eLpNorm (rubioDeFrancia M C h) p ν ≤ 2 * eLpNorm h p ν`. -/
theorem eLpNorm_rubioDeFrancia_le [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    (hbound : ∀ u, AEMeasurable u ν → eLpNorm (M u) p ν ≤ C * eLpNorm u p ν)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    eLpNorm (rubioDeFrancia M C h) p ν ≤ 2 * eLpNorm h p ν := by
  have h2C0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  have hinv_ne_top : (2 * C)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h2C0
  have hiter_meas : ∀ k : ℕ, AEMeasurable (M^[k] h) ν := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  have hiter_bound : ∀ k : ℕ, eLpNorm (M^[k] h) p ν ≤ C ^ k * eLpNorm h p ν := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hbound _ (hiter_meas k)).trans (by gcongr)
  have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
      simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm
    rw [hsub, inv_inv]
  calc eLpNorm (rubioDeFrancia M C h) p ν
      ≤ ∑' k : ℕ, eLpNorm (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) p ν :=
        eLpNorm_tsum_le (fun k ↦ aemeasurable_const.mul (hiter_meas k)) hp
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * eLpNorm h p ν := by
        refine tsum_le_tsum fun k ↦ ?_
        calc eLpNorm (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) p ν
            ≤ (2 * C)⁻¹ ^ k * eLpNorm (M^[k] h) p ν :=
              eLpNorm_const_mul_le (ENNReal.pow_ne_top hinv_ne_top) (hiter_meas k) p
          _ ≤ (2 * C)⁻¹ ^ k * (C ^ k * eLpNorm h p ν) := by gcongr; exact hiter_bound k
          _ = ((2 * C)⁻¹ * C) ^ k * eLpNorm h p ν := by rw [← mul_assoc, ← mul_pow]
          _ = (2⁻¹ : ℝ≥0∞) ^ k * eLpNorm h p ν := by
              congr 2
              rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, mul_one]
    _ = 2 * eLpNorm h p ν := by rw [ENNReal.tsum_mul_right, hgeom]

/-- The `lintegral` form of `TauCeti.eLpNorm_rubioDeFrancia_le` for finite `1 ≤ p`. -/
theorem lintegral_rubioDeFrancia_rpow_le [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞)
    (hbound : ∀ u, AEMeasurable u ν → eLpNorm (M u) (ENNReal.ofReal p) ν ≤
      C * eLpNorm u (ENNReal.ofReal p) ν)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    ∫⁻ x, (rubioDeFrancia M C h x) ^ p ∂ν ≤ 2 ^ p * ∫⁻ x, (h x) ^ p ∂ν := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hle := eLpNorm_rubioDeFrancia_le hM hp1 hC0 hCtop hbound hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
      (aemeasurable_rubioDeFrancia hM C hh).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at hle
  simp only [eNorm_eq_self] at hle
  have hrpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

end Algorithm

end TauCeti
