/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
public import TauCeti.Probability.RandomSums.Norm.Double
public import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Diagonals of product-randomized arrays

Let `ν` be a unit law, that is, uniform signs over `ℝ` or uniform phases over `ℂ`
(`MeasureTheory.Measure.IsUnitLaw`). A square array `x : ι × ι → E` randomized by products
`εᵢ ε'ⱼ` of two independent families of coefficients of law `ν` has the double random norm
`MeasureTheory.Measure.doubleNorm ν p x`. Its diagonal `i ↦ x (i, i)` is randomized by the
products `εᵢ ε'ᵢ`, which are again independent with law `ν`. This file shows:

* `MeasureTheory.Measure.doubleNorm_diagonal`: the double random norm of a diagonal array is the
  random norm of its diagonal entries.
* `MeasureTheory.Measure.lawNorm_diag_le_doubleNorm`: for `1 ≤ p`, passing from a square array
  to its diagonal is contractive, `lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x`. Changing
  the signs of the `i`-th row and column together leaves the double random norm unchanged, and
  the average of these sign changes over all sign vectors is the diagonal part of the array.
* `MeasureTheory.Measure.eNorm_sum_apply_le_mul_lawNorm`: if every sum `∑ i, aᵢ • Vᵢ` of
  operators with unimodular coefficients has norm at most `B`, then
  `‖∑ i, Vᵢ yᵢ‖ ≤ B * lawNorm ν p y` for `1 ≤ p`. This needs only that `ν` is invariant under
  negation and concentrated on the scalars of norm one. For fixed unimodular coefficients `zᵢ`,
  averaging `(∑ i, wᵢ zᵢ⁻¹ • Vᵢ) (∑ i, wᵢ zᵢ • yᵢ)` over all sign vectors `w` gives
  `∑ i, Vᵢ yᵢ`; then take the `Lᵖ` norm in the `zᵢ`.

All three hold at every exponent `p`, including `p = ∞`, subject to `1 ≤ p` for the last two.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Lemma 8.4.5 and Proposition 8.4.6, pp. 214–216.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- Summing `wᵢ wⱼ` over all sign vectors `w`, as scalars of `𝕜`, gives the number of sign
vectors on the diagonal and zero off it. -/
private theorem sum_units_mul_units [DecidableEq ι] (i j : ι) :
    ∑ w : ι → ℤˣ, ((w i : ℤ) : 𝕜) * ((w j : ℤ) : 𝕜) =
      if i = j then (Fintype.card (ι → ℤˣ) : 𝕜) else 0 := by
  have hN : (Fintype.card (ι → ℤˣ) : ℝ) ≠ 0 := by positivity
  have h := TauCeti.expect_units_apply_mul_apply i j
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff hN] at h
  have h' := congrArg (fun r : ℝ ↦ (r : 𝕜)) h
  push_cast at h'
  rw [h']
  split_ifs <;> simp

/-- The extended norm of a natural number in `𝕜`. -/
private theorem eNorm_natCast_rclike (n : ℕ) : ‖(n : 𝕜)‖ₑ = n := by
  rw [← ofReal_norm, RCLike.norm_natCast, ENNReal.ofReal_natCast]

/-- The double random norm of a diagonal array with respect to a unit law is the random norm of
its diagonal entries, at every exponent. -/
theorem doubleNorm_diagonal [DecidableEq ι] (hν : IsUnitLaw ν) (x : ι → E) :
    doubleNorm ν p (fun ij : ι × ι ↦ if ij.1 = ij.2 then x ij.1 else 0) = lawNorm ν p x := by
  rw [doubleNorm_eq_eLpNorm_lawNorm]
  conv_rhs => rw [lawNorm_eq_eLpNorm_lawNorm_smul hν.symmetricLaw hν.ae_norm_eq_one]
  congr 1
  funext w
  congr 1
  funext i
  simp [smul_ite]

/-- **Diagonal projection.** For a unit law and `1 ≤ p`, the random norm of the diagonal of a
square array is at most its double random norm with products of independent row and column
coefficients. This holds at every exponent, including `p = ∞`. -/
theorem lawNorm_diag_le_doubleNorm (hν : IsUnitLaw ν) (hp : 1 ≤ p) (x : ι × ι → E) :
    lawNorm ν p (fun i ↦ x (i, i)) ≤ doubleNorm ν p x := by
  classical
  have : ν.IsNegInvariant :=
    ⟨by simpa [Measure.neg_def] using hν.map_const_mul (a := -1) (by simp)⟩
  set N := Fintype.card (ι → ℤˣ)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  -- Averaging the sign changes `x (i, j) ↦ wᵢ wⱼ • x (i, j)` keeps exactly the diagonal.
  have hsum : (N : 𝕜) • (fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) =
      ∑ w : ι → ℤˣ, fun ij ↦ (w ij.1 * w ij.2) • x ij := by
    funext ij
    rw [Finset.sum_apply, Pi.smul_apply]
    simp_rw [Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, Units.val_mul, Int.cast_mul,
      ← Finset.sum_smul, sum_units_mul_units]
    obtain ⟨i, j⟩ := ij
    rcases eq_or_ne i j with rfl | h
    · simp [N]
    · simp [h]
  rw [← doubleNorm_diagonal hν (fun i ↦ x (i, i))]
  refine (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 ?_
  calc
    (N : ℝ≥0∞) * doubleNorm ν p (fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) =
        doubleNorm ν p ((N : 𝕜) •
          fun ij : ι × ι ↦ if ij.1 = ij.2 then x (ij.1, ij.1) else 0) := by
      rw [doubleNorm_smul, eNorm_natCast_rclike]
    _ = doubleNorm ν p (∑ w : ι → ℤˣ, fun ij ↦ (w ij.1 * w ij.2) • x ij) := by rw [hsum]
    _ ≤ ∑ w : ι → ℤˣ, doubleNorm ν p (fun ij ↦ (w ij.1 * w ij.2) • x ij) :=
      doubleNorm_sum_le hp _ _
    _ = N * doubleNorm ν p x := by simp [N]

/-- For nonzero scalars `zᵢ`, averaging `(∑ m, wₘ zₘ⁻¹ • Vₘ) (∑ n, zₙ wₙ • yₙ)` over all sign
vectors `w` recovers `∑ i, Vᵢ yᵢ`. -/
private theorem card_smul_sum_apply_eq [DecidableEq ι] (V : ι → E →L[𝕜] F) (y : ι → E)
    {z : ι → 𝕜} (hz : ∀ i, z i ≠ 0) :
    (Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i) =
      ∑ w : ι → ℤˣ, (∑ m, (((w m : ℤ) : 𝕜) * (z m)⁻¹) • V m)
        (∑ n, z n • (((w n : ℤ) : 𝕜) • y n)) := by
  calc
    (Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i) =
        ∑ m, (Fintype.card (ι → ℤˣ) : 𝕜) • V m (y m) := Finset.smul_sum
    _ = ∑ m, ∑ n, ((∑ w : ι → ℤˣ, ((w m : ℤ) : 𝕜) * ((w n : ℤ) : 𝕜)) * ((z m)⁻¹ * z n)) •
          V m (y n) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [sum_units_mul_units, ite_mul, zero_mul, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [inv_mul_cancel₀ (hz m), mul_one]
    _ = ∑ w : ι → ℤˣ, ∑ m, ∑ n,
          ((((w m : ℤ) : 𝕜) * ((w n : ℤ) : 𝕜)) * ((z m)⁻¹ * z n)) • V m (y n) := by
      simp only [Finset.sum_mul, Finset.sum_smul]
      exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [_root_.sum_apply, _root_.smul_apply, _root_.map_sum, _root_.map_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      ring

/-- For unimodular scalars `zᵢ`, the bound `B` on unimodular sums of the `Vᵢ` bounds
`‖∑ i, Vᵢ yᵢ‖`, times the number of sign vectors, by the sum over sign vectors `w` of
`B * ‖∑ i, zᵢ wᵢ • yᵢ‖`. -/
private theorem card_mul_eNorm_sum_apply_le [DecidableEq ι] {V : ι → E →L[𝕜] F} {B : ℝ≥0∞}
    (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B) (y : ι → E) {z : ι → 𝕜}
    (hz : ∀ i, ‖z i‖ = 1) :
    (Fintype.card (ι → ℤˣ) : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ ≤
      ∑ w : ι → ℤˣ, B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ := by
  have hz0 (i : ι) : z i ≠ 0 := fun h ↦ by simpa [h] using hz i
  have hunit (w : ι → ℤˣ) (m : ι) : ‖((w m : ℤ) : 𝕜) * (z m)⁻¹‖ = 1 := by
    rcases Int.units_eq_one_or (w m) with h | h <;> simp [h, hz m]
  calc
    (Fintype.card (ι → ℤˣ) : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ =
        ‖(Fintype.card (ι → ℤˣ) : 𝕜) • ∑ i, V i (y i)‖ₑ := by
      rw [eNorm_smul, eNorm_natCast_rclike]
    _ ≤ ∑ w : ι → ℤˣ, ‖(∑ m, (((w m : ℤ) : 𝕜) * (z m)⁻¹) • V m)
          (∑ n, z n • (((w n : ℤ) : 𝕜) • y n))‖ₑ := by
      rw [card_smul_sum_apply_eq V y hz0]
      exact eNorm_sum_le _ _
    _ ≤ ∑ w : ι → ℤˣ, B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ :=
      Finset.sum_le_sum fun w _ ↦ (ContinuousLinearMap.le_opENorm _ _).trans
        (mul_le_mul_left (hV _ (hunit w)) _)

/-- **Sums of operators with unimodular coefficients.** For a sign-symmetric unimodular law, such
as uniform signs or phases, and `1 ≤ p`, if every sum `∑ i, aᵢ • Vᵢ` of the operators `Vᵢ` with
coefficients of norm one has norm at most `B`, then `‖∑ i, Vᵢ yᵢ‖` is at most `B` times the random
norm of the vectors `yᵢ`. This holds at every exponent, including `p = ∞`. -/
theorem eNorm_sum_apply_le_mul_lawNorm [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hp : 1 ≤ p)
    {V : ι → E →L[𝕜] F} {B : ℝ≥0∞}
    (hV : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • V i‖ₑ ≤ B) (y : ι → E) :
    ‖∑ i, V i (y i)‖ₑ ≤ B * lawNorm ν p y := by
  classical
  set N := Fintype.card (ι → ℤˣ)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  set f : (ι → ℤˣ) → (ι → 𝕜) → ℝ≥0∞ := fun w z ↦ B * ‖∑ i, z i • (((w i : ℤ) : 𝕜) • y i)‖ₑ
  -- Bound the constant `N * ‖∑ i, Vᵢ yᵢ‖` pointwise in the unimodular coefficients `zᵢ`, then
  -- take the `Lᵖ` norm in the `zᵢ`; each sign vector contributes `B * lawNorm ν p y`.
  have hpt : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν), (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ ≤
      (∑ w : ι → ℤˣ, f w) z := by
    filter_upwards [Measure.ae_pi_of_ae (p := fun _ c ↦ ‖c‖ = 1) fun _ ↦ hν] with z hz
    simpa [Finset.sum_apply, f, N] using card_mul_eNorm_sum_apply_le hV y hz
  have hw (w : ι → ℤˣ) : eLpNorm (f w) p (Measure.pi fun _ : ι ↦ ν) = B * lawNorm ν p y := by
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hp),
      eLpNorm_eNorm _ (by fun_prop : Continuous fun z : ι → 𝕜 ↦
        ∑ i, z i • (((w i : ℤ) : 𝕜) • y i)).aestronglyMeasurable, ← lawNorm_def]
    simpa [Units.smul_def, Int.cast_smul_eq_zsmul] using
      congrArg (B * ·) (lawNorm_units_smul (ν := ν) (p := p) w y)
  refine (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 ?_
  calc
    (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ =
        eLpNorm (fun _ : ι → 𝕜 ↦ (N : ℝ≥0∞) * ‖∑ i, V i (y i)‖ₑ) p
          (Measure.pi fun _ : ι ↦ ν) := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
      simp
    _ ≤ eLpNorm (∑ w : ι → ℤˣ, f w) p (Measure.pi fun _ : ι ↦ ν) :=
      eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (hpt.mono fun z hz ↦ by simpa using hz)
    _ ≤ ∑ w : ι → ℤˣ, eLpNorm (f w) p (Measure.pi fun _ : ι ↦ ν) := eLpNorm_sum_le hp
    _ = N * (B * lawNorm ν p y) := by simp [hw, N]

end MeasureTheory.Measure
