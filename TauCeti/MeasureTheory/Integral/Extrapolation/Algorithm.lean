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

1. the characteristic recursion
   `rubioDeFrancia M C h x = h x + (2 * C)⁻¹ * rubioDeFrancia M C (M h) x`
   (`TauCeti.rubioDeFrancia_eq_add`) and `h ≤ rubioDeFrancia M C h` pointwise
   (`TauCeti.le_rubioDeFrancia`);
2. monotonicity, vanishing at `0`, positive homogeneity, and (a.e.) measurability;
3. `M (rubioDeFrancia M C h) ≤ (2 * C) * rubioDeFrancia M C h` pointwise when `0 < C < ∞`, `h` is
   a.e. measurable, and `M` preserves a.e. measurability and is countably subadditive and
   sub-homogeneous for finite scalars on a.e.-measurable functions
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

/-- Characteristic recursion for `rubioDeFrancia`: separating the `k = 0` term gives
`rubioDeFrancia M C h x = h x + (2 * C)⁻¹ * rubioDeFrancia M C (M h) x`. -/
theorem rubioDeFrancia_eq_add (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞)
    (h : X → ℝ≥0∞) (x : X) :
    rubioDeFrancia M C h x = h x + (2 * C)⁻¹ * rubioDeFrancia M C (M h) x := by
  rw [rubioDeFrancia_apply, tsum_eq_zero_add' CompleteLattice.summable, pow_zero, one_mul,
    Function.iterate_zero_apply, rubioDeFrancia_apply, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun k ↦ by rw [pow_succ', mul_assoc, Function.iterate_succ_apply]

/-- The Rubio de Francia majorant dominates the input function pointwise. -/
theorem le_rubioDeFrancia (M : (X → ℝ≥0∞) → (X → ℝ≥0∞)) (C : ℝ≥0∞) (h : X → ℝ≥0∞) (x : X) :
    h x ≤ rubioDeFrancia M C h x := by
  rw [rubioDeFrancia_eq_add]
  exact le_self_add

/-- Monotonicity of `rubioDeFrancia` in the input function when `M` is monotone. -/
theorem rubioDeFrancia_monotone {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : Monotone M) (C : ℝ≥0∞) :
    Monotone (rubioDeFrancia M C) := fun _ _ hle x ↦
  tsum_le_tsum fun k ↦ by gcongr; exact hM.iterate k hle x

/-- If `M 0 = 0`, then `rubioDeFrancia M C 0 = 0`. -/
@[simp]
theorem rubioDeFrancia_zero {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : M 0 = 0) (C : ℝ≥0∞) :
    rubioDeFrancia M C 0 = 0 := by
  ext x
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
  have hiter : ∀ k : ℕ, Measurable (M^[k] h) :=
    fun k ↦ Function.Iterate.rec (fun u ↦ Measurable u) hh hM k
  rw [funext (rubioDeFrancia_apply M C h)]
  exact Measurable.tsum fun k ↦ (hiter k).const_mul _

/-- Almost everywhere measurability of `rubioDeFrancia M C h` when `M` preserves a.e.
measurability. -/
theorem aemeasurable_rubioDeFrancia [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)} (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    (C : ℝ≥0∞) {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    AEMeasurable (rubioDeFrancia M C h) ν := by
  have hiter : ∀ k : ℕ, AEMeasurable (M^[k] h) ν :=
    fun k ↦ Function.Iterate.rec (fun u ↦ AEMeasurable u ν) hh hM k
  rw [funext (rubioDeFrancia_apply M C h)]
  exact AEMeasurable.tsum fun k ↦ (hiter k).const_mul _

/-- **The eigenfunction (`A₁`) property of the Rubio de Francia majorant.** If `M` preserves a.e.
measurability and is countably subadditive and sub-homogeneous for finite scalars on
a.e.-measurable functions, `h` is a.e. measurable, and `0 < C < ∞`, then
`M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x`. -/
theorem apply_rubioDeFrancia_le [MeasurableSpace X] {ν : Measure X}
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν)
    (hsub : ∀ u : ℕ → X → ℝ≥0∞, (∀ k, AEMeasurable (u k) ν) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞), c ≠ ∞ → AEMeasurable u ν →
      ∀ x, M (fun y ↦ c * u y) x ≤ c * M u x)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) (x : X) :
    M (rubioDeFrancia M C h) x ≤ (2 * C) * rubioDeFrancia M C h x := by
  have h2C0 : 2 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
  have h2Ctop : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hCtop
  have hinv_ne_top : (2 * C)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h2C0
  have hiter : ∀ k : ℕ, AEMeasurable (M^[k] h) ν :=
    fun k ↦ Function.Iterate.rec (fun u ↦ AEMeasurable u ν) hh hM k
  calc M (rubioDeFrancia M C h) x
      = M (fun y ↦ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] h y) x := by
        rw [funext (rubioDeFrancia_apply M C h)]
    _ ≤ ∑' k : ℕ, M (fun y ↦ (2 * C)⁻¹ ^ k * M^[k] h y) x :=
        hsub _ (fun k ↦ (hiter k).const_mul _) x
    _ ≤ ∑' k : ℕ, (2 * C)⁻¹ ^ k * M^[k] (M h) x := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
        exact hhom ((2 * C)⁻¹ ^ k) (M^[k] h) (ENNReal.pow_ne_top hinv_ne_top) (hiter k) x
    _ = rubioDeFrancia M C (M h) x := (rubioDeFrancia_apply M C (M h) x).symm
    _ = (2 * C) * ((2 * C)⁻¹ * rubioDeFrancia M C (M h) x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h2C0 h2Ctop, one_mul]
    _ ≤ (2 * C) * rubioDeFrancia M C h x := by
        gcongr
        exact le_add_self.trans_eq (rubioDeFrancia_eq_add M C h x).symm

end TauCeti
