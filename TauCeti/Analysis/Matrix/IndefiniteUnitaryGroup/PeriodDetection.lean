/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quantitative budgets for deep-level period detection

In detecting a form by restricting periods from a larger unitary group, one splits according to
whether the first minimum is below the short-vector threshold. Above the threshold, the depth of
the level times the first minimum must dominate the square of the column separation parameter.
The real estimate has to absorb both the mass of the reproducing-kernel majorant and the loss
from the lower bounds for the local coefficient pairings. These comparisons are uniform in the
number of infinite places.

The constants are from `New.Exchange.HasDeepLevelSizes.pow_places_le_div` and
`New.Exchange.HasDeepLevelSizes.sq_le_pow_mul_firstMinimum` in
[`New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean`][deep-level].

[deep-level]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
-/

public section

open MeasureTheory

namespace TauCeti

/-- The scale `ρ` in deep-level period detection pays for the product of the local kernel masses,
including the pairing loss `β ^ γ` and the translation cost `(2 * β) ^ (3 * A)` at each place.
Here `n` is the rank, `f` the number of places and `A` the decay exponent. -/
theorem deepLevel_majorant_pow_le {n f A γ : ℕ} {β ρ : ℝ} (hβ : 2 ≤ β)
    (hn : 2 * n ^ 2 + 1 ≤ A) (hγ : γ ≤ A) (hρ : β ^ (20 * A * (f + 1)) ≤ ρ) :
    (8 * β ^ (2 * n ^ 2) * 2 ^ (2 * A)) ^ f * (16 * β) *
      (β ^ γ * (2 * β) ^ (3 * A)) ^ f ≤ ρ := by
  have hβ₁ : 1 ≤ β := by linarith
  have h₈ : 8 ≤ β ^ 3 := by
    calc 8 = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hβ 3
  have h₁₆ : 16 ≤ β ^ 4 := by
    calc 16 = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hβ 4
  have hexp : 3 + 2 * n ^ 2 + 2 * A + γ + 2 * (3 * A) ≤ 12 * A := by omega
  calc
    _ ≤ (β ^ 3 * β ^ (2 * n ^ 2) * β ^ (2 * A)) ^ f * (β ^ 4 * β) *
          (β ^ γ * (β * β) ^ (3 * A)) ^ f := by
        gcongr
    _ = β ^ ((3 + 2 * n ^ 2 + 2 * A + γ + 2 * (3 * A)) * f + 5) := by
        simp only [← pow_two β, ← pow_mul, ← pow_add, ← pow_succ]
        ring
    _ ≤ β ^ (20 * A * (f + 1)) := by
        apply pow_le_pow_right₀ hβ₁
        have := Nat.mul_le_mul_right f hexp
        nlinarith
    _ ≤ ρ := hρ

/-- A product of integrable majorants with nonnegative local masses has the mass required
for deep-level period detection. The local bounds are uniform, but the measured spaces and
kernels may depend on the place. -/
theorem integral_deepLevel_majorant_le {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {n A γ : ℕ} {β ρ : ℝ} (hβ : 2 ≤ β) (hn : 2 * n ^ 2 + 1 ≤ A) (hγ : γ ≤ A)
    (hρ : β ^ (20 * A * (Fintype.card ι + 1)) ≤ ρ) (K : ∀ i, X i → ℝ)
    (hK : ∀ i, Integrable (K i) (μ i))
    (hlocal : ∀ i, (∫ x, K i x ∂μ i) ∈ Set.Icc 0 (8 * β ^ (2 * n ^ 2) * 2 ^ (2 * A))) :
    Integrable (fun x : ∀ i, X i ↦ ∏ i, K i (x i)) (Measure.pi μ) ∧
      (∫ x : ∀ i, X i, ∏ i, K i (x i) ∂Measure.pi μ) ≤
        ρ / (16 * β) / (β ^ γ * (2 * β) ^ (3 * A)) ^ Fintype.card ι := by
  have hβ₀ : 0 < β := by linarith
  refine ⟨Integrable.fintype_prod_dep hK, ?_⟩
  have hcost : 0 < (β ^ γ * (2 * β) ^ (3 * A)) ^ Fintype.card ι :=
    pow_pos (mul_pos (pow_pos hβ₀ _) (pow_pos (mul_pos two_pos hβ₀) _)) _
  rw [le_div_iff₀ hcost, le_div_iff₀ (mul_pos (by norm_num) hβ₀)]
  calc
    _ ≤ (8 * β ^ (2 * n ^ 2) * 2 ^ (2 * A)) ^ Fintype.card ι *
        (β ^ γ * (2 * β) ^ (3 * A)) ^ Fintype.card ι * (16 * β) := by
      rw [integral_fintype_prod_eq_prod]
      gcongr
      calc
        _ ≤ ∏ _i : ι, 8 * β ^ (2 * n ^ 2) * 2 ^ (2 * A) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hlocal i).1) fun i _ ↦ (hlocal i).2
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ρ := by
      rw [mul_right_comm]
      exact deepLevel_majorant_pow_le hβ hn hγ hρ

/-- Outside the short-vector region, the level depth needed to separate nonidentity columns
follows from `ρ ^ (3 * n + 2) ≤ depth`. The threshold uses a translation radius `ρ⁻²` and a
positive cusp constant `C`; it is enough that `C ≤ ρ`. -/
theorem sq_le_depth_mul_firstMinimum {n : ℕ} {C ρ depth firstMin : ℝ}
    (hC : 0 < C) (hCρ : C ≤ ρ) (hdepth : ρ ^ (3 * n + 2) ≤ depth)
    (hmin : ((ρ ^ 2 * C)⁻¹) ^ n ≤ firstMin) : ρ ^ 2 ≤ depth * firstMin := by
  have hρ : 0 < ρ := hC.trans_le hCρ
  have hbase : (ρ ^ 3)⁻¹ ≤ (ρ ^ 2 * C)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity), pow_succ]
    exact mul_le_mul_of_nonneg_left hCρ (sq_nonneg ρ)
  have hlower : (ρ ^ (3 * n))⁻¹ ≤ firstMin := by
    rw [pow_mul, ← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) hbase _).trans hmin
  have hdepth₀ : 0 ≤ depth := (by positivity : 0 ≤ ρ ^ (3 * n + 2)).trans hdepth
  calc
    ρ ^ 2 = ρ ^ (3 * n + 2) * (ρ ^ (3 * n))⁻¹ := by
      rw [pow_add, mul_comm (ρ ^ (3 * n)), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ depth * firstMin := mul_le_mul hdepth hlower (by positivity) hdepth₀

end TauCeti
