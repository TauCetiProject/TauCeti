/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Rubio de Francia iteration algorithm

This file defines the abstract **Rubio de Francia iteration operator** associated with an operator
`M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and a scaling constant `C : ℝ≥0∞`:

`rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x`.

It establishes the basic pointwise, measurability, and eigenfunction (`A₁`) properties of this
majorant:

1. `h ≤ rubioDeFrancia M C h` pointwise (`TauCeti.le_rubioDeFrancia`);
2. monotonicity, vanishing at `0`, positive homogeneity, and (a.e.) measurability;
3. `M (rubioDeFrancia M C h) ≤ (2 * C) * rubioDeFrancia M C h` pointwise when `0 < C < ∞` and `M`
   is countably subadditive and sub-homogeneous for finite scalars
   (`TauCeti.apply_rubioDeFrancia_le`).

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Chapter 3.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {X : Type*}

/-- The **Rubio de Francia iteration operator** associated with an operator
`M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` and scaling constant `C : ℝ≥0∞`:

`rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x`. -/
noncomputable def rubioDeFrancia (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞)
    (h : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x

/-- Unfolding lemma for `rubioDeFrancia`. -/
theorem rubioDeFrancia_apply (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    rubioDeFrancia M C h x = ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h x :=
  (rfl)

/-- The Rubio de Francia majorant dominates the input function pointwise. -/
theorem le_rubioDeFrancia (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    h x ≤ rubioDeFrancia M C h x := by
  simpa [rubioDeFrancia_apply] using
    le_tsum (f := fun k : ℕ ↦ (2 * C)⁻¹ ^ k * M^[k] h x) 0

/-- Monotonicity of `rubioDeFrancia` in the input function when `M` is monotone. -/
theorem rubioDeFrancia_mono {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : Monotone M) (C : ℝ≥0∞)
    {h₁ h₂ : X → ℝ≥0∞} (hle : h₁ ≤ h₂) :
    rubioDeFrancia M C h₁ ≤ rubioDeFrancia M C h₂ := fun x ↦
  tsum_le_tsum fun k ↦ by gcongr; exact hM.iterate k hle x

/-- If `M 0 = 0`, then `rubioDeFrancia M C 0 x = 0`. -/
theorem rubioDeFrancia_zero {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : M 0 = 0) (C : ℝ≥0∞) (x : X) :
    rubioDeFrancia M C 0 x = 0 := by
  have hiter (k : ℕ) : M^[k] 0 = 0 := Function.IsFixedPt.iterate hM k
  simp [rubioDeFrancia_apply, hiter]

/-- Positive homogeneity of `rubioDeFrancia` for any scalar `c` with which `M` commutes. -/
theorem rubioDeFrancia_const_mul {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} {c : ℝ≥0∞}
    (hhom : ∀ (u : X → ℝ≥0∞) (x : X), M (fun y ↦ c * u y) x = c * M u x)
    (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    rubioDeFrancia M C (fun y ↦ c * h y) x = c * rubioDeFrancia M C h x := by
  have hc : Function.Commute M (fun u y ↦ c * u y) := fun u ↦ funext (hhom u)
  have hiter (k : ℕ) : M^[k] (fun y ↦ c * h y) = fun y ↦ c * M^[k] h y :=
    hc.iterate_left k h
  simp_rw [rubioDeFrancia_apply, hiter, ← ENNReal.tsum_mul_left]
  congr 1; ext k; ring

/-- Measurability of `rubioDeFrancia M C h` when `M` preserves measurability. -/
theorem measurable_rubioDeFrancia [MeasurableSpace X] {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM : ∀ u, Measurable u → Measurable (M u)) (C : ℝ≥0∞) {h : X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (rubioDeFrancia M C h) := by
  have hiter : ∀ k : ℕ, Measurable (M^[k] h) := fun k ↦ by
    induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact hM _ ih
  rw [funext (rubioDeFrancia_apply M C h)]
  exact Measurable.tsum fun k ↦ (hiter k).const_mul _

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
  rw [funext (rubioDeFrancia_apply M C h)]
  exact AEMeasurable.tsum fun k ↦ (hiter k).const_mul _

/-- **The eigenfunction (`A₁`) property of the Rubio de Francia majorant.** If `M` is countably
subadditive and sub-homogeneous for finite scalars, and `0 < C < ∞`, then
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
      = M (fun y ↦ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h y) x := by
        rw [funext (rubioDeFrancia_apply M C h)]
    _ ≤ ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x := hsub _ x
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
        rw [rubioDeFrancia_apply]
        exact le_add_self.trans_eq (tsum_eq_zero_add'
          (f := fun k : ℕ ↦ (2 * C)⁻¹ ^ k * M^[k] h x) CompleteLattice.summable).symm

end TauCeti
