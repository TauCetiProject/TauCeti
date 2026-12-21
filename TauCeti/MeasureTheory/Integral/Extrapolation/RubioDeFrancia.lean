/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# The Rubio de Francia algorithm and extrapolation theorem

This file develops the abstract **Rubio de Francia iteration algorithm** and proves the
**Rubio de Francia extrapolation theorem** for pairs of nonnegative functions, together with its
**vector-valued** corollary.

Given an operator `M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and a scaling constant `C : ℝ≥0∞`, the Rubio de
Francia operator is the geometric series of iterates

`rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x`.

When `M` is countably subadditive, positively homogeneous (for finite scalars), and bounded on
`Lᵖ(ν)` with constant `C ∈ (0, ∞)`, the majorant `H = rubioDeFrancia M C h` satisfies:

1. `h ≤ H` pointwise (`TauCeti.le_rubioDeFrancia`);
2. `‖H‖_{Lᵖ(ν)} ≤ 2 ‖h‖_{Lᵖ(ν)}` (`TauCeti.eLpNorm_rubioDeFrancia_le`);
3. `M H ≤ (2 * C) * H` pointwise (`TauCeti.apply_rubioDeFrancia_le`).

Applying this algorithm simultaneously on `Lᵖ(w dμ)` and `L^{p'}(w^{1 - p'} dμ)` produces a pair
of `M`-eigenfunctions `H₁, H₂` whose factored weight `v = H₂ * H₁^{1 - p₀}` turns a weighted
`L^{p₀}` inequality for a pair `(f, g)` into a weighted `Lᵖ` inequality for every
`1 < p < ∞`, following the unified proof of Cruz-Uribe, Martell, and Pérez (2011).

## Main declarations

* `TauCeti.rubioDeFrancia`: the Rubio de Francia iteration operator.
* `TauCeti.apply_rubioDeFrancia_le` and `TauCeti.apply_rubioDeFrancia_le_of_aemeasurable`:
  the eigenfunction (`A₁`) bound `M (R h) ≤ 2 C · R h`.
* `TauCeti.eLpNorm_rubioDeFrancia_le`: the `Lᵖ` norm bound `‖R h‖_p ≤ 2 ‖h‖_p`.
* `TauCeti.lintegral_rpow_mul_le_of_extrapolation_one`: extrapolation from `p₀ = 1` to all
  `1 < p < ∞`.
* `TauCeti.lintegral_rpow_mul_le_of_extrapolation`: Rubio de Francia extrapolation from any
  `1 ≤ p₀ < ∞` to all `1 < p < ∞`.
* `TauCeti.eLpNorm_le_of_extrapolation`: the `eLpNorm` form on `μ.withDensity w`.
* `TauCeti.lintegral_rpow_tsum_rpow_mul_le_of_extrapolation` and
  `TauCeti.eLpNorm_tsum_rpow_rpow_inv_le_of_extrapolation`: vector-valued extrapolation for
  countable families of pairs.

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Theorem 3.9.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §7.5.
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

/-- **The eigenfunction (`A₁`) property of the Rubio de Francia majorant.** If `M` is countably
subadditive and positively homogeneous for finite scalars, and `0 < C < ∞`, then
`M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x`. -/
theorem apply_rubioDeFrancia_le {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞) (x : X), M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) (h : X → ℝ≥0∞) (x : X) :
    M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x := by
  have h2C0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  have h2Ctop : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hCtop
  have hinv_ne_top : (2 * C)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h2C0
  calc M (rubioDeFrancia M C h) x
      ≤ ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x :=
        hsub (fun k y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x
    _ ≤ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k + 1] h x := by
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
  have h2C0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  have h2Ctop : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hCtop
  have hinv_ne_top : (2 * C)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h2C0
  have hiter_meas : ∀ k : ℕ, AEMeasurable (M^[k] h) ν := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  calc M (rubioDeFrancia M C h) x
      ≤ ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x :=
        hsub (fun k y ↦ (2 * C)⁻¹ ^ k * M^[k] h y)
          (fun k ↦ (hiter_meas k).const_mul _) x
    _ ≤ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k + 1] h x := by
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

private theorem rpow_one_div_le_mul_imp {p : ℝ} (hp0 : 0 < p) {a b C : ℝ≥0∞}
    (h : a ^ (1 / p) ≤ C * b ^ (1 / p)) : a ≤ C ^ p * b := by
  have hp := ENNReal.rpow_le_rpow h hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hp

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
  exact rpow_one_div_le_mul_imp hp0 hle

end Algorithm

section Extrapolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Helper: `eLpNorm` on `μ.withDensity w` expressed via `lintegral` with weight `w`. -/
private theorem eLpNorm_withDensity_eq {p : ℝ} (hp : 0 < p) {w u : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hu : AEMeasurable u μ) :
    eLpNorm u (ENNReal.ofReal p) (μ.withDensity w) =
      (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hu' : AEMeasurable u (μ.withDensity w) := hu.mono_ac (withDensity_absolutelyContinuous μ w)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu'.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw (hu.pow_const p)]
  congr 1; apply lintegral_congr; intro x; exact mul_comm _ _

/-- Helper: `(a / b) ^ (1 - r) = a ^ (1 - r) * b ^ (r - 1)` for `a ≠ 0`, `b ≠ ∞`. -/
private theorem ennreal_div_rpow_one_sub {a b : ℝ≥0∞} {r : ℝ}
    (ha0 : a ≠ 0) (hbtop : b ≠ ∞) :
    (a / b) ^ (1 - r) = a ^ (1 - r) * b ^ (r - 1) := by
  rw [ENNReal.div_eq_inv_mul,
    ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hbtop) ha0,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]

/-- Helper: antitone power `b ^ r ≤ a ^ r` when `a ≤ b` and `r ≤ 0`. -/
private theorem ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {r : ℝ} (hab : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  conv_lhs => rw [← neg_neg r, ENNReal.rpow_neg]
  conv_rhs => rw [← neg_neg r, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hr))

/-- Helper: `a ^ p = a * a ^ (p - 1)` for `1 ≤ p`. -/
private theorem ennreal_rpow_eq_mul_rpow_sub_one (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    a ^ p = a * a ^ (p - 1) := by
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (sub_nonneg.mpr hp), ENNReal.rpow_one]

/-- Helper: Hölder pairing between `Lᵖ(w dμ)` and `L^{q}(w^{1 - q} dμ)`. -/
private theorem lintegral_mul_le_weighted_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {w u v : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤
      (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) *
        (∫⁻ x, v x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hrewrite : (fun x ↦ u x * v x) =ᵐ[μ]
      fun x ↦ (u x * w x ^ (1 / p)) * (v x * w x ^ (-(1 / p))) := by
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hx0.ne' hxtop, add_neg_cancel,
      ENNReal.rpow_zero, mul_one]
  rw [lintegral_congr_ae hrewrite]
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hu.mul (hw.pow_const (1 / p))) (hv.mul (hw.pow_const (-(1 / p))))
  refine hle.trans_eq ?_
  congr 1
  · congr 1; apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  · congr 1; apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul]
    have hexp : -(1 / p) * q = 1 - q := by
      have hsum := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hsum ⊢
      linarith
    rw [hexp]

/-- Helper: `∫⁻ (u / A) ^ p * w = 1` when `A = (∫⁻ u ^ p * w) ^ (1 / p) ∈ (0, ∞)`. -/
private theorem lintegral_div_rpow_mul_eq_one {p : ℝ} (hp : 0 < p) {w u : X → ℝ≥0∞}
    (hI0 : ∫⁻ x, u x ^ p * w x ∂μ ≠ 0) (hItop : ∫⁻ x, u x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, (u x / (∫⁻ y, u y ^ p * w y ∂μ) ^ (1 / p)) ^ p * w x ∂μ = 1 := by
  set I := ∫⁻ y, u y ^ p * w y ∂μ
  have hAp : (I ^ (1 / p)) ^ p = I := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hrew : (fun x ↦ (u x / I ^ (1 / p)) ^ p * w x) =
      fun x ↦ I⁻¹ * (u x ^ p * w x) := by
    ext x
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.inv_rpow, hAp, mul_assoc]
  rw [hrew, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI0),
    ENNReal.inv_mul_cancel hI0 hItop]

/-- Helper: rewrite `∫⁻ x, u x ^ r ∂(μ.withDensity d)` as `∫⁻ x, u x ^ r * d x ∂μ`. -/
private theorem lintegral_withDensity_rpow {d u : X → ℝ≥0∞} {r : ℝ}
    (hd : AEMeasurable d μ) (hu : AEMeasurable u μ) :
    ∫⁻ x, u x ^ r ∂(μ.withDensity d) = ∫⁻ x, u x ^ r * d x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd (hu.pow_const r)]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Helper: dual Rubio de Francia majorant `H₂ = rubioDeFrancia M K₂ ((f / A)^(p - 1) * w)` has
`L^q(σ)` norm at most `2`. -/
private theorem rubioDeFrancia_dual_norm_le
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    let A := (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p)
    let H₂ := rubioDeFrancia M K₂ (fun x ↦ (f x / A) ^ (p - 1) * w x)
    (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 := by
  intro A H₂
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  set σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - q)
  have hσ_meas : AEMeasurable σ μ := hw.pow_const _
  have hσ_ne0 : ∀ᵐ x ∂μ, σ x ≠ 0 := by
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    exact (ENNReal.rpow_pos hx0 hxtop).ne'
  have hM_meas_σ : ∀ u, AEMeasurable u (μ.withDensity σ) → AEMeasurable (M u) (μ.withDensity σ) :=
    fun u hu ↦ (hM_meas u (hu.mono_ac (withDensity_absolutelyContinuous' hσ_meas hσ_ne0))).mono_ac
      (withDensity_absolutelyContinuous μ σ)
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hh₂_norm : ∫⁻ x, h₂ x ^ q * σ x ∂μ = 1 := by
    have hrew : (fun x ↦ h₂ x ^ q * σ x) =ᵐ[μ] fun x ↦ (f x / A) ^ p * w x := by
      filter_upwards [hw_pos, hw_top] with x hx0 hxtop
      dsimp only [h₂, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ hx0.ne' hxtop]
      have hpq1 : (p - 1) * q = p := by
        have hsum := hpq.inv_add_inv_eq_one
        field_simp [hp0.ne', hq0.ne'] at hsum ⊢
        linarith
      rw [hpq1, show q + (1 - q) = 1 by ring, ENNReal.rpow_one]
    rw [lintegral_congr_ae hrew]
    exact lintegral_div_rpow_mul_eq_one hp0 hI0 hfin
  have hbound := lintegral_rubioDeFrancia_rpow_le hM_meas_σ hq1.le hK₂0 hK₂top hM_dual
    (hh₂_meas.mono_ac (withDensity_absolutelyContinuous μ σ))
  rw [lintegral_withDensity_rpow hσ_meas hH₂_meas,
    lintegral_withDensity_rpow hσ_meas hh₂_meas, hh₂_norm, mul_one] at hbound
  have hr := ENNReal.rpow_le_rpow hbound (show 0 ≤ 1 / q by positivity)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

/-- Helper: upper bound `∫⁻ u ^ p₀ * (H₂ * H₁ ^ (1 - p₀)) ≤ C ^ (p₀ - 1) * ∫⁻ u * H₂` when
`u / C ≤ H₁` pointwise and `u < ∞` a.e. -/
private theorem lintegral_rpow_mul_factored_le {p₀ : ℝ} (hp₀ : 1 < p₀) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    {u H₁ H₂ : X → ℝ≥0∞} (hu_top : ∀ᵐ x ∂μ, u x ≠ ∞) (hle : ∀ x, u x / C ≤ H₁ x) :
    ∫⁻ x, u x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ C ^ (p₀ - 1) * ∫⁻ x, u x * H₂ x ∂μ := by
  have hp₀_pos : 0 < p₀ := by linarith
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hCtop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hu_top] with x hux_top
  rcases eq_or_ne (u x) 0 with hux0 | hux0
  · simp [hux0, ENNReal.zero_rpow_of_pos hp₀_pos]
  · have hle1 : H₁ x ^ (1 - p₀) ≤ (u x / C) ^ (1 - p₀) :=
      ennreal_rpow_le_rpow_of_nonpos (hle x) (by linarith)
    have hdiv : (u x / C) ^ (1 - p₀) = u x ^ (1 - p₀) * C ^ (p₀ - 1) :=
      ennreal_div_rpow_one_sub hux0 hCtop
    calc u x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀))
        ≤ u x ^ p₀ * (H₂ x * (u x / C) ^ (1 - p₀)) := by gcongr
      _ = C ^ (p₀ - 1) * (u x * H₂ x) := by
          rw [hdiv]
          have huxp : u x ^ p₀ * u x ^ (1 - p₀) = u x := by
            rw [← ENNReal.rpow_add _ _ hux0 hux_top, show p₀ + (1 - p₀) = 1 by ring,
              ENNReal.rpow_one]
          calc u x ^ p₀ * (H₂ x * (u x ^ (1 - p₀) * C ^ (p₀ - 1)))
              = C ^ (p₀ - 1) * ((u x ^ p₀ * u x ^ (1 - p₀)) * H₂ x) := by ring
            _ = C ^ (p₀ - 1) * (u x * H₂ x) := by rw [huxp]

/-- Helper: Hölder lower bound
`1 ≤ (A ^ (-p₀) * ∫⁻ f ^ p₀ * v) ^ (1 / p₀) * (∫⁻ H₁ * H₂) ^ (1 / q₀)`
for `v = H₂ * H₁ ^ (1 - p₀)` when `f / A ≤ H₁` and `(f / A) ^ (p - 1) * w ≤ H₂`. -/
private theorem one_le_factored_holder_bound
    {p₀ q₀ p : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀) (hp1 : 1 < p)
    {w f H₁ H₂ : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hH₁ : AEMeasurable H₁ μ) (hH₂ : AEMeasurable H₂ μ)
    (hH₁_top : ∀ᵐ x ∂μ, H₁ x ≠ ∞) (hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞)
    (hH₁_ge : ∀ x, f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p) ≤ H₁ x)
    (hH₂_ge : ∀ x, (f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (p - 1) * w x ≤ H₂ x) :
    1 ≤ (((∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (-p₀) *
      ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ) ^ (1 / p₀) *
      (∫⁻ x, H₁ x * H₂ x ∂μ) ^ (1 / q₀) := by
  set A := (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)
  have hp0 : 0 < p := by linarith
  have hp₀_pos : 0 < p₀ := hp₀q₀.pos
  have hq₀_pos : 0 < q₀ := hp₀q₀.symm.pos
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have h1 : 1 ≤ ∫⁻ x, (f x / A) * H₂ x ∂μ := by
    have hrew : (fun x ↦ (f x / A) ^ p * w x) =
        fun x ↦ (f x / A) * ((f x / A) ^ (p - 1) * w x) := by
      ext x; rw [← mul_assoc, ennreal_rpow_eq_mul_rpow_sub_one _ hp1.le]
    rw [← lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, hrew]
    exact lintegral_mono fun x ↦ by gcongr; exact hH₂_ge x
  have hsplit : (fun x ↦ (f x / A) * H₂ x) ≤ᵐ[μ]
      fun x ↦ ((f x / A) * H₁ x ^ ((1 - p₀) / p₀) * H₂ x ^ (1 / p₀)) *
        (H₁ x ^ ((p₀ - 1) / p₀) * H₂ x ^ (1 / q₀)) := by
    filter_upwards [hH₁_top, hH₂_top] with x hH₁x hH₂x
    rcases eq_or_ne (f x) 0 with hfx0 | hfx0
    · simp [hfx0]
    rcases eq_or_ne (H₂ x) 0 with hH₂0 | hH₂0
    · simp [hH₂0]
    have hH₁pos : 0 < H₁ x := lt_of_lt_of_le (ENNReal.div_pos hfx0 hAtop) (hH₁_ge x)
    have h1H₁ : H₁ x ^ ((1 - p₀) / p₀) * H₁ x ^ ((p₀ - 1) / p₀) = 1 := by
      rw [← ENNReal.rpow_add _ _ hH₁pos.ne' hH₁x,
        show (1 - p₀) / p₀ + (p₀ - 1) / p₀ = 0 by ring, ENNReal.rpow_zero]
    have h1H₂ : H₂ x ^ (1 / p₀) * H₂ x ^ (1 / q₀) = H₂ x := by
      rw [← ENNReal.rpow_add _ _ hH₂0 hH₂x, one_div, one_div, hp₀q₀.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    refine le_of_eq ?_
    calc (f x / A) * H₂ x
        = (f x / A) * (1 * H₂ x) := by rw [one_mul]
      _ = ((f x / A) * H₁ x ^ ((1 - p₀) / p₀) * H₂ x ^ (1 / p₀)) *
            (H₁ x ^ ((p₀ - 1) / p₀) * H₂ x ^ (1 / q₀)) := by
          conv_lhs => rw [← h1H₁, ← h1H₂]
          ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp₀q₀
    (((hf.div_const A).mul (hH₁.pow_const ((1 - p₀) / p₀))).mul (hH₂.pow_const (1 / p₀)))
    ((hH₁.pow_const ((p₀ - 1) / p₀)).mul (hH₂.pow_const (1 / q₀)))
  refine h1.trans ((lintegral_mono_ae hsplit).trans (hholder.trans_eq ?_))
  congr 1
  · congr 1
    have hAneg : A ^ (-p₀) ≠ ∞ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne'
    rw [← lintegral_const_mul' _ _ hAneg]
    apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₀_pos.ne',
      one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
      ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    ring
  · congr 1
    apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one]
    have hexp : (p₀ - 1) / p₀ * q₀ = 1 := by
      have hsum := hp₀q₀.inv_add_inv_eq_one
      field_simp [hp₀_pos.ne', hq₀_pos.ne'] at hsum ⊢
      linarith
    rw [hexp, ENNReal.rpow_one]

/-- Helper: almost everywhere finiteness of `u` from `∫⁻ u ^ r * d < ∞` and `d ≠ 0` a.e. -/
private theorem ae_ne_top_of_lintegral_rpow_mul_ne_top {r : ℝ} (hr : 0 < r) {u d : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hd : AEMeasurable d μ) (hd0 : ∀ᵐ x ∂μ, d x ≠ 0)
    (hfin : ∫⁻ x, u x ^ r * d x ∂μ ≠ ∞) : ∀ᵐ x ∂μ, u x ≠ ∞ := by
  filter_upwards [ae_lt_top' ((hu.pow_const r).mul hd) hfin, hd0] with x hx hdx
  dsimp only [Pi.mul_apply] at hx
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hr, ENNReal.top_mul hdx] at hx
  exact lt_irrefl ∞ hx

/-- **Rubio de Francia extrapolation from `p₀ = 1` (`A₁` weights) to all `1 < p < ∞`.**
Let `M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` be countably subadditive on a.e. measurable sequences,
positively homogeneous for finite scalars, and preserving a.e. measurability w.r.t. `μ`. Fix
`1 < p < ∞` with Hölder conjugate `q`, and a weight `w` with `0 < w < ∞` a.e. such that
`M` is bounded on `L^q(μ.withDensity (w ^ (1 - q)))` with constant `K₂ ∈ (0, ∞)`. If a pair
`(f, g)` of a.e. measurable nonnegative functions satisfies `∫⁻ f * v ∂μ ≤ N * ∫⁻ g * v ∂μ` for
every a.e. measurable `v` with `M v ≤ (2 * K₂) * v` and `∫⁻ f * v ∂μ ≠ ∞`, then
`∫⁻ f ^ p * w ∂μ ≤ (2 * N) ^ p * ∫⁻ g ^ p * w ∂μ` whenever `∫⁻ f ^ p * w ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation_one
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ N : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v : X → ℝ≥0∞, AEMeasurable v μ → (∀ x, M v x ≤ (2 * K₂) * v x) →
      ∫⁻ x, f x * v x ∂μ ≠ ∞ → ∫⁻ x, f x * v x ∂μ ≤ N * ∫⁻ x, g x * v x ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (2 * N) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  set I := ∫⁻ x, f x ^ p * w x ∂μ
  set J := ∫⁻ x, g x ^ p * w x ∂μ
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0]
  set A := I ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x :=
    apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₂0 hK₂top hh₂_meas
  have hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 :=
    rubioDeFrancia_dual_norm_le hM_meas hpq hw hw_pos hw_top hK₂0 hK₂top hM_dual hf hI0 hfin
  have hfH₂_le : ∫⁻ x, f x * H₂ x ∂μ ≤ 2 * A := by
    calc ∫⁻ x, f x * H₂ x ∂μ
        ≤ I ^ (1 / p) * (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) :=
          lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hf hH₂_meas
      _ ≤ A * 2 := by gcongr
      _ = 2 * A := mul_comm _ _
  have hfH₂_ne_top : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hAtop) hfH₂_le
  have hgH₂_le : ∫⁻ x, g x * H₂ x ∂μ ≤ 2 * J ^ (1 / p) := by
    calc ∫⁻ x, g x * H₂ x ∂μ
        ≤ J ^ (1 / p) * (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) :=
          lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hg hH₂_meas
      _ ≤ J ^ (1 / p) * 2 := by gcongr
      _ = 2 * J ^ (1 / p) := mul_comm _ _
  have hA_le : A ≤ (2 * N) * J ^ (1 / p) := by
    have h1 : 1 ≤ ∫⁻ x, (f x / A) * H₂ x ∂μ := by
      have hrew : (fun x ↦ (f x / A) ^ p * w x) = fun x ↦ (f x / A) * h₂ x := by
        ext x; dsimp only [h₂]; rw [← mul_assoc, ennreal_rpow_eq_mul_rpow_sub_one _ hp1.le]
      rw [← lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, hrew]
      exact lintegral_mono fun x ↦ by gcongr; exact le_rubioDeFrancia M K₂ h₂ x
    have hA_le_int : A ≤ ∫⁻ x, f x * H₂ x ∂μ := by
      have hmul := mul_le_mul_right h1 A
      rw [mul_one, ← lintegral_const_mul' A _ hAtop] at hmul
      refine hmul.trans_eq (lintegral_congr fun x ↦ ?_)
      rw [← mul_assoc, ENNReal.mul_div_cancel hA0 hAtop]
    calc A ≤ ∫⁻ x, f x * H₂ x ∂μ := hA_le_int
      _ ≤ N * ∫⁻ x, g x * H₂ x ∂μ := hextrap H₂ hH₂_meas hH₂_A1 hfH₂_ne_top
      _ ≤ N * (2 * J ^ (1 / p)) := by gcongr
      _ = (2 * N) * J ^ (1 / p) := by ring
  have hrpow := ENNReal.rpow_le_rpow hA_le hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
  exact hrpow

/-- Helper: algebraic finish of the extrapolation bound from the Hölder lower bound. -/
private theorem extrapolation_finish_algebra {p₀ q₀ : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀)
    {A B N : ℝ≥0∞} (hA0 : A ≠ 0) (hAtop : A ≠ ∞)
    (hstep : 1 ≤ (A ^ (-p₀) * (N * (2 * B ^ p₀))) ^ (1 / p₀) * 8 ^ (1 / q₀)) :
    A ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B := by
  have hp₀_pos : 0 < p₀ := hp₀q₀.pos
  have hA_inv : (A ^ (-p₀)) ^ (1 / p₀) = A⁻¹ := by
    rw [← ENNReal.rpow_mul, neg_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_neg_one]
  have hB_pow : (B ^ p₀) ^ (1 / p₀) = B := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp₀_pos.ne', ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hA_inv, hB_pow] at hstep
  have h28 : (2 : ℝ≥0∞) ^ (1 / p₀) * 8 ^ (1 / q₀) = 2 ^ (3 - 2 / p₀) := by
    rw [show (8 : ℝ≥0∞) = 2 ^ (3 : ℝ) by norm_num, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
    have hq₀_inv : 1 / q₀ = 1 - 1 / p₀ := by
      have hsum := hp₀q₀.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
    rw [hq₀_inv]; ring
  have hmul := mul_le_mul_right hstep A
  rw [mul_one] at hmul
  calc A ≤ A * (A⁻¹ * (N ^ (1 / p₀) * (2 ^ (1 / p₀) * B)) * 8 ^ (1 / q₀)) := hmul
    _ = (A * A⁻¹) * ((2 ^ (1 / p₀) * 8 ^ (1 / q₀)) * N ^ (1 / p₀) * B) := by ring
    _ = (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B := by
        rw [ENNReal.mul_inv_cancel hA0 hAtop, one_mul, h28]

/-- **Rubio de Francia's extrapolation theorem** for pairs of nonnegative functions, from any
`1 ≤ p₀ < ∞` to all `1 < p < ∞`.

Let `M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` be countably subadditive on a.e. measurable sequences,
positively homogeneous for finite scalars, and preserving a.e. measurability w.r.t. `μ`. Fix
`1 ≤ p₀`, `1 < p < ∞` with Hölder conjugate `q`, and a weight `w` with `0 < w < ∞` a.e.
such that `M` is bounded on `Lᵖ(μ.withDensity w)` with constant `K₁ ∈ (0, ∞)` and on
`L^q(μ.withDensity (w ^ (1 - q)))` with constant `K₂ ∈ (0, ∞)`. If a pair `(f, g)` of a.e.
measurable nonnegative functions satisfies

`∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤ N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ`

for all a.e. measurable `v₀, v₁` with `M v₀ ≤ (2 * K₂) * v₀`, `M v₁ ≤ (2 * K₁) * v₁`, and
finite left-hand side, then

`∫⁻ x, f x ^ p * w x ∂μ ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ`

whenever `∫⁻ x, f x ^ p * w x ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  -- Step 1: Handle `p₀ = 1` via `lintegral_rpow_mul_le_of_extrapolation_one`.
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_gt
  · have hconst : (2 : ℝ≥0∞) ^ (3 - 2 / (1 : ℝ)) * N ^ (1 / (1 : ℝ)) = 2 * N := by norm_num
    rw [hconst]
    refine lintegral_rpow_mul_le_of_extrapolation_one hsub hhom hM_meas hpq hw hw_pos hw_top
      hK₂0 hK₂top hM_dual hf hg (fun v hv hv_A1 hfv_fin ↦ ?_) hfin
    have h1 := hextrap v (rubioDeFrancia M K₁ 0) hv
      (aemeasurable_rubioDeFrancia hM_meas K₁ aemeasurable_const) hv_A1
      (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top aemeasurable_const)
    simpa using h1 (by simpa using hfv_fin)
  -- Step 2: Setup for `1 < p₀` and trivial cases `I = 0` or `J = ∞ ∧ N ≠ 0`.
  have hp₀_pos : 0 < p₀ := by linarith
  set q₀ : ℝ := p₀ / (p₀ - 1)
  have hp₀q₀ : p₀.HolderConjugate q₀ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp₀_gt, ?_⟩
    dsimp only [q₀]; field_simp [hp₀_pos.ne', (sub_pos.mpr hp₀_gt).ne']; ring
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  set I := ∫⁻ x, f x ^ p * w x ∂μ
  set J := ∫⁻ x, g x ^ p * w x ∂μ
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0]
  by_cases hJN : J = ∞ ∧ N ≠ 0
  · rcases hJN with ⟨hJtop, hN0⟩
    have hC0 : (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (mul_ne_zero
        (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hN0) (by positivity)).ne')) hp0.le).ne'
    rw [hJtop, ENNReal.mul_top hC0]; exact le_top
  -- Step 3: Build the dual majorant `H₂` and establish a.e. finiteness of `f` and `H₂`.
  set A := I ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hw_ne0 : ∀ᵐ x ∂μ, w x ≠ 0 := hw_pos.mono fun _ h ↦ h.ne'
  have hM_meas_w : ∀ u, AEMeasurable u (μ.withDensity w) → AEMeasurable (M u) (μ.withDensity w) :=
    fun u hu ↦ (hM_meas u (hu.mono_ac (withDensity_absolutelyContinuous' hw hw_ne0))).mono_ac
      (withDensity_absolutelyContinuous μ w)
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x :=
    apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₂0 hK₂top hh₂_meas
  have hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 :=
    rubioDeFrancia_dual_norm_le hM_meas hpq hw hw_pos hw_top hK₂0 hK₂top hM_dual hf hI0 hfin
  have hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞ := by
    have hfinH₂ : ∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ ≠ ∞ := by
      have hr := ENNReal.rpow_le_rpow hH₂_norm hq0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
      exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by norm_num)) hr
    exact ae_ne_top_of_lintegral_rpow_mul_ne_top hq0 hH₂_meas (hw.pow_const _)
      (by filter_upwards [hw_pos, hw_top] with x hx0 hxt; exact (ENNReal.rpow_pos hx0 hxt).ne')
      hfinH₂
  have hf_top : ∀ᵐ x ∂μ, f x ≠ ∞ := ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hf hw hw_ne0 hfin
  have hfH₂_fin : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞ := by
    have hle : ∫⁻ x, f x * H₂ x ∂μ ≤ A * 2 :=
      (lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hf hH₂_meas).trans (by gcongr)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) hle
  -- Step 4: Handle `J = 0 ∨ N = 0` (contradiction with `I ≠ 0` using `h₁ = f / A`).
  by_cases hJN0 : J = 0 ∨ N = 0
  · set h₁ : X → ℝ≥0∞ := fun x ↦ f x / A
    have hh₁_meas : AEMeasurable h₁ μ := hf.div_const A
    set H₁ := rubioDeFrancia M K₁ h₁
    have hH₁_meas : AEMeasurable H₁ μ := aemeasurable_rubioDeFrancia hM_meas K₁ hh₁_meas
    have hH₁_fin : ∫⁻ x, H₁ x ^ p * w x ∂μ ≠ ∞ := by
      have hb := lintegral_rubioDeFrancia_rpow_le hM_meas_w hp1.le hK₁0 hK₁top hM_primal
        (hh₁_meas.mono_ac (withDensity_absolutelyContinuous μ w))
      rw [lintegral_withDensity_rpow hw hH₁_meas, lintegral_withDensity_rpow hw hh₁_meas,
        lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, mul_one] at hb
      exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)) hb
    have hfv_fin : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop)
        hfH₂_fin) (lintegral_rpow_mul_factored_le hp₀_gt hAtop hf_top (le_rubioDeFrancia M K₁ h₁))
    have hlow := one_le_factored_holder_bound hp₀q₀ hp1 hf hH₁_meas hH₂_meas
      (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hH₁_meas hw hw_ne0 hH₁_fin) hH₂_top hI0 hfin
      (le_rubioDeFrancia M K₁ h₁) (le_rubioDeFrancia M K₂ h₂)
    have hfv_zero : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ = 0 := by
      have hle := hextrap H₂ H₁ hH₂_meas hH₁_meas hH₂_A1
        (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top hh₁_meas) hfv_fin
      rcases hJN0 with hJ0 | hN0
      · have hg0 : ∀ᵐ x ∂μ, g x = 0 := by
          filter_upwards [(lintegral_eq_zero_iff' ((hg.pow_const p).mul hw)).mp hJ0,
            hw_ne0] with x hx hwx
          by_contra hgx
          exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hgx) hp0.le).ne'
            ((mul_eq_zero.mp hx).resolve_right hwx)
        have hgv0 : ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ = 0 := by
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hg0] with x hx; simp [hx, ENNReal.zero_rpow_of_pos hp₀_pos]
        rw [hgv0, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
      · rw [hN0, zero_mul] at hle; exact nonpos_iff_eq_zero.mp hle
    rw [hfv_zero, mul_zero, ENNReal.zero_rpow_of_pos (by positivity), zero_mul] at hlow
    exact absurd hlow (by norm_num)
  -- Step 5: Main case `0 < J < ∞` and `N ≠ 0` using `h₁ = f / A + g / B`.
  push Not at hJN0
  rcases hJN0 with ⟨hJ0, hN0⟩
  have hJtop : J ≠ ∞ := fun h ↦ hJN ⟨h, hN0⟩
  set B := J ^ (1 / p)
  have hB0 : B ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJtop).ne'
  have hBtop : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJtop
  set h₁ : X → ℝ≥0∞ := fun x ↦ f x / A + g x / B
  have hh₁_meas : AEMeasurable h₁ μ := (hf.div_const A).add (hg.div_const B)
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hh₁_eLp : eLpNorm h₁ (ENNReal.ofReal p) (μ.withDensity w) ≤ 2 := by
    calc eLpNorm h₁ (ENNReal.ofReal p) (μ.withDensity w)
        ≤ eLpNorm (fun x ↦ f x / A) (ENNReal.ofReal p) (μ.withDensity w) +
            eLpNorm (fun x ↦ g x / B) (ENNReal.ofReal p) (μ.withDensity w) := eLpNorm_add_le hp1'
      _ = 1 + 1 := by
          rw [eLpNorm_withDensity_eq hp0 hw (hf.div_const A),
            eLpNorm_withDensity_eq hp0 hw (hg.div_const B),
            lintegral_div_rpow_mul_eq_one hp0 hI0 hfin,
            lintegral_div_rpow_mul_eq_one hp0 hJ0 hJtop, ENNReal.one_rpow]
      _ = 2 := by norm_num
  set H₁ := rubioDeFrancia M K₁ h₁
  have hH₁_meas : AEMeasurable H₁ μ := aemeasurable_rubioDeFrancia hM_meas K₁ hh₁_meas
  have hH₁_norm : (∫⁻ x, H₁ x ^ p * w x ∂μ) ^ (1 / p) ≤ 4 := by
    have hb := eLpNorm_rubioDeFrancia_le hM_meas_w hp1' hK₁0 hK₁top hM_primal
      (hh₁_meas.mono_ac (withDensity_absolutelyContinuous μ w))
    rw [eLpNorm_withDensity_eq hp0 hw hH₁_meas] at hb
    calc (∫⁻ x, H₁ x ^ p * w x ∂μ) ^ (1 / p)
        ≤ 2 * eLpNorm h₁ (ENNReal.ofReal p) (μ.withDensity w) := hb
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have hH₁_fin : ∫⁻ x, H₁ x ^ p * w x ∂μ ≠ ∞ := by
    have hr := ENNReal.rpow_le_rpow hH₁_norm hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hr
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)) hr
  have hH₁H₂ : ∫⁻ x, H₁ x * H₂ x ∂μ ≤ 8 := by
    calc ∫⁻ x, H₁ x * H₂ x ∂μ
        ≤ (∫⁻ x, H₁ x ^ p * w x ∂μ) ^ (1 / p) * (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) :=
          lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hH₁_meas hH₂_meas
      _ ≤ 4 * 2 := by gcongr
      _ = 8 := by norm_num
  have hfv_fin : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop)
      hfH₂_fin) (lintegral_rpow_mul_factored_le hp₀_gt hAtop hf_top
        fun x ↦ le_self_add.trans (le_rubioDeFrancia M K₁ h₁ x))
  have hgv_le : ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ 2 * B ^ p₀ := by
    have hg_top : ∀ᵐ x ∂μ, g x ≠ ∞ := ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hg hw hw_ne0 hJtop
    have h1 := lintegral_rpow_mul_factored_le (H₂ := H₂) hp₀_gt hBtop hg_top
      fun x ↦ le_add_self.trans (le_rubioDeFrancia M K₁ h₁ x)
    have hgH₂ : ∫⁻ x, g x * H₂ x ∂μ ≤ B * 2 :=
      (lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hg hH₂_meas).trans (by gcongr)
    calc ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ
        ≤ B ^ (p₀ - 1) * (B * 2) := h1.trans (by gcongr)
      _ = 2 * (B ^ (p₀ - 1) * B) := by ring
      _ = 2 * B ^ p₀ := by
          congr 1; conv_rhs => rw [show p₀ = (p₀ - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ hB0 hBtop, ENNReal.rpow_one]
  -- Step 6: Combine the Hölder lower bound with `hextrap` and `hgv_le`.
  have hlow := one_le_factored_holder_bound hp₀q₀ hp1 hf hH₁_meas hH₂_meas
    (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hH₁_meas hw hw_ne0 hH₁_fin) hH₂_top hI0 hfin
    (fun x ↦ le_self_add.trans (le_rubioDeFrancia M K₁ h₁ x)) (le_rubioDeFrancia M K₂ h₂)
  have hfv_le_N : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ N * (2 * B ^ p₀) :=
    (hextrap H₂ H₁ hH₂_meas hH₁_meas hH₂_A1
      (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top hh₁_meas)
      hfv_fin).trans (by gcongr)
  have hA_le : A ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B :=
    extrapolation_finish_algebra hp₀q₀ hA0 hAtop (hlow.trans (by gcongr))
  have hrpow := ENNReal.rpow_le_rpow hA_le hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
  exact hrpow

/-- The `eLpNorm` form of `TauCeti.lintegral_rpow_mul_le_of_extrapolation` on
`μ.withDensity w`. -/
theorem eLpNorm_le_of_extrapolation
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) ≠ ∞) :
    eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * eLpNorm g (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp0 : 0 < p := hpq.pos
  rw [eLpNorm_withDensity_eq hp0 hw hf] at hfin ⊢
  rw [eLpNorm_withDensity_eq hp0 hw hg]
  have hfin' : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact hfin rfl
  have hle := lintegral_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos hw_top
    hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual hf hg hextrap hfin'
  have hr := ENNReal.rpow_le_rpow hle (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr
  exact hr

/-- **Vector-valued Rubio de Francia extrapolation** (`lintegral` form).
From a uniform weighted `L^{p₀}` bound for a countable family of pairs `(f i, g i)` at a single
exponent `1 ≤ p₀ < ∞`, Tonelli's theorem gives the `L^{p₀}` bound for the `ℓ^{p₀}`-norm pair
`((∑' i, f i ^ p₀) ^ (1 / p₀), (∑' i, g i ^ p₀) ^ (1 / p₀))`, and Rubio de Francia extrapolation
yields the weighted `Lᵖ(ℓ^{p₀})` inequality for every `1 < p < ∞`. -/
theorem lintegral_rpow_tsum_rpow_mul_le_of_extrapolation
    {ι : Type*} [Countable ι]
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hextrap : ∀ (i : ι) (v₀ v₁ : X → ℝ≥0∞), AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p *
        ∫⁻ x, ((∑' i, g i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ := by
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have htsum_meas : ∀ (u : ι → X → ℝ≥0∞), (∀ i, AEMeasurable (u i) μ) →
      AEMeasurable (fun x ↦ (∑' i, u i x ^ p₀) ^ (1 / p₀)) μ := fun u hu ↦ by
    have := Encodable.ofCountable ι
    set s : ℕ → Finset ι := fun n ↦
      (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
    have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
      ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
        simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
    have hrew : (fun x ↦ ∑' i, u i x ^ p₀) = fun x ↦ ⨆ n, ∑ i ∈ s n, u i x ^ p₀ := by
      ext x; exact tsum_eq_iSup_sum' s hs
    exact (hrew ▸ AEMeasurable.iSup fun n ↦
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hu i).pow_const p₀).pow_const (1 / p₀)
  refine lintegral_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos hw_top
    hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual (htsum_meas f hf) (htsum_meas g hg)
    (fun v₀ v₁ hv₀ hv₁ hv₀_A1 hv₁_A1 hF_fin ↦ ?_) hfin
  set v : X → ℝ≥0∞ := fun x ↦ v₀ x * v₁ x ^ (1 - p₀)
  have hv_meas : AEMeasurable v μ := hv₀.mul (hv₁.pow_const _)
  have hF_eq : ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x ∂μ =
      ∑' i, ∫⁻ x, f i x ^ p₀ * v x ∂μ := by
    have h1 : (fun x ↦ ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x) =
        fun x ↦ ∑' i, f i x ^ p₀ * v x := by
      ext x
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
        ENNReal.tsum_mul_right]
    rw [h1]
    exact lintegral_tsum (f := fun i x ↦ f i x ^ p₀ * v x) fun i ↦
      ((hf i).pow_const p₀).mul hv_meas
  have hG_eq : ∫⁻ x, ((∑' i, g i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x ∂μ =
      ∑' i, ∫⁻ x, g i x ^ p₀ * v x ∂μ := by
    have h1 : (fun x ↦ ((∑' i, g i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x) =
        fun x ↦ ∑' i, g i x ^ p₀ * v x := by
      ext x
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
        ENNReal.tsum_mul_right]
    rw [h1]
    exact lintegral_tsum (f := fun i x ↦ g i x ^ p₀ * v x) fun i ↦
      ((hg i).pow_const p₀).mul hv_meas
  rw [hF_eq] at hF_fin ⊢
  rw [hG_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ hextrap i v₀ v₁ hv₀ hv₁ hv₀_A1 hv₁_A1 ?_
  exact ne_top_of_le_ne_top hF_fin (le_tsum (f := fun j ↦ ∫⁻ x, f j x ^ p₀ * v x ∂μ) i)

/-- **Vector-valued Rubio de Francia extrapolation** (`eLpNorm` form on `μ.withDensity w`). -/
theorem eLpNorm_tsum_rpow_rpow_inv_le_of_extrapolation
    {ι : Type*} [Countable ι]
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hextrap : ∀ (i : ι) (v₀ v₁ : X → ℝ≥0∞), AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : eLpNorm (fun x ↦ (∑' i, f i x ^ p₀) ^ (1 / p₀))
      (ENNReal.ofReal p) (μ.withDensity w) ≠ ∞) :
    eLpNorm (fun x ↦ (∑' i, f i x ^ p₀) ^ (1 / p₀)) (ENNReal.ofReal p) (μ.withDensity w) ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) *
        eLpNorm (fun x ↦ (∑' i, g i x ^ p₀) ^ (1 / p₀)) (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp0 : 0 < p := hpq.pos
  have htsum_meas : ∀ (u : ι → X → ℝ≥0∞), (∀ i, AEMeasurable (u i) μ) →
      AEMeasurable (fun x ↦ (∑' i, u i x ^ p₀) ^ (1 / p₀)) μ := fun u hu ↦ by
    have := Encodable.ofCountable ι
    set s : ℕ → Finset ι := fun n ↦
      (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
    have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
      ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
        simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
    have hrew : (fun x ↦ ∑' i, u i x ^ p₀) = fun x ↦ ⨆ n, ∑ i ∈ s n, u i x ^ p₀ := by
      ext x; exact tsum_eq_iSup_sum' s hs
    exact (hrew ▸ AEMeasurable.iSup fun n ↦
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hu i).pow_const p₀).pow_const (1 / p₀)
  rw [eLpNorm_withDensity_eq hp0 hw (htsum_meas f hf)] at hfin ⊢
  rw [eLpNorm_withDensity_eq hp0 hw (htsum_meas g hg)]
  have hfin' : ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact hfin rfl
  have hle := lintegral_rpow_tsum_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos
    hw_top hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual hf hg hextrap hfin'
  have hr := ENNReal.rpow_le_rpow hle (show 0 ≤ 1 / p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr
  exact hr

end Extrapolation

end TauCeti
