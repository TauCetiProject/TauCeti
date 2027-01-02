/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Double
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Rotating the rows and columns of double random sums with real signs

Let `x : ι × κ → E` be a finite array in a complex normed space, and consider its double random
norm `MeasureTheory.Measure.doubleNorm` for independent real signs of the rows and columns, at a
moment `s ≥ 1`. Multiplying the rows and the columns by complex scalars in the closed unit disc
increases this norm by a factor of at most `π / 2` each
(`MeasureTheory.Measure.doubleNorm_rademacherMeasure_smul_left_le`,
`MeasureTheory.Measure.doubleNorm_rademacherMeasure_smul_right_le`,
`MeasureTheory.Measure.doubleNorm_rademacherMeasure_smul_le`). For a coefficient law that is
invariant under all unimodular complex scalars there would be no loss, but real signs are only
invariant under a change of sign.

An inequality between the double random norms of two arrays therefore follows, up to an absolute
factor, from the inequality for the averages over a finite family of rotations of the rows and
columns (`MeasureTheory.Measure.doubleNorm_rademacherMeasure_le_of_sum_rpow_le`). This is the
averaging step of the transference method. In the application to matrices with the Schatten
`p`-norm, `1 < p < ∞`, at the matching moment `s = p`, the rotations are given by the characters of
a finite cyclic group, and the sum of the `p`-th powers of the norms of the rotated double sums is
bounded in `TauCeti.Analysis.Matrix.Schatten.Transference`.

## References

* R. R. Coifman and G. Weiss, *Transference Methods in Analysis*, CBMS Regional Conference Series
  in Mathematics 31, American Mathematical Society, 1976.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory
open TauCeti.Probability
open scoped ENNReal Real

namespace MeasureTheory.Measure

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℝ≥0∞}

/-- Multiplying the rows of an array by complex scalars in the closed unit disc increases the
real-sign double random norm by at most a factor of `π / 2` for moments at least one. -/
theorem doubleNorm_rademacherMeasure_smul_left_le (hs : 1 ≤ s) (x : ι × κ → E)
    {α : ι → ℂ} (hα : ∀ i, ‖α i‖ ≤ 1) :
    doubleNorm rademacherMeasure s (fun ij ↦ α ij.1 • x ij) ≤
      ENNReal.ofReal (π / 2) * doubleNorm rademacherMeasure s x := by
  have hle (w : κ → ℝ) : lawNorm rademacherMeasure s (fun i ↦ ∑ j, w j • α i • x (i, j)) ≤
      ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s fun i ↦ ∑ j, w j • x (i, j) := by
    have h := lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hs (fun i ↦ ∑ j, w j • x (i, j)) hα
    simpa only [Finset.smul_sum, smul_comm (_ : ℂ) (_ : ℝ) (_ : E)] using h
  have hm : Measurable fun w : κ → ℝ ↦
      lawNorm rademacherMeasure s fun i ↦ ∑ j, w j • α i • x (i, j) :=
    measurable_lawNorm_apply fun i ↦
      (by fun_prop : Continuous fun w : κ → ℝ ↦ ∑ j, w j • α i • x (i, j)).stronglyMeasurable
  rw [doubleNorm_eq_eLpNorm_lawNorm_left, doubleNorm_eq_eLpNorm_lawNorm_left]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s hm.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  simpa only [eNorm_eq_self] using hle w

/-- Multiplying the columns of an array by complex scalars in the closed unit disc increases the
real-sign double random norm by at most a factor of `π / 2` for moments at least one. -/
theorem doubleNorm_rademacherMeasure_smul_right_le (hs : 1 ≤ s) (x : ι × κ → E)
    {β : κ → ℂ} (hβ : ∀ j, ‖β j‖ ≤ 1) :
    doubleNorm rademacherMeasure s (fun ij ↦ β ij.2 • x ij) ≤
      ENNReal.ofReal (π / 2) * doubleNorm rademacherMeasure s x := by
  rw [← doubleNorm_comp_swap, ← doubleNorm_comp_swap x]
  exact doubleNorm_rademacherMeasure_smul_left_le hs (x ∘ Prod.swap) hβ

/-- Multiplying the rows and the columns of an array by complex scalars in the closed unit disc
increases the real-sign double random norm by at most a factor of `(π / 2) ^ 2` for moments at
least one. -/
theorem doubleNorm_rademacherMeasure_smul_le (hs : 1 ≤ s) (x : ι × κ → E) {α : ι → ℂ}
    {β : κ → ℂ} (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ j, ‖β j‖ ≤ 1) :
    doubleNorm rademacherMeasure s (fun ij ↦ (α ij.1 * β ij.2) • x ij) ≤
      ENNReal.ofReal (π / 2) ^ 2 * doubleNorm rademacherMeasure s x := by
  simp only [mul_smul]
  refine (doubleNorm_rademacherMeasure_smul_left_le hs (fun ij ↦ β ij.2 • x ij) hα).trans ?_
  rw [sq, mul_assoc]
  gcongr
  exact doubleNorm_rademacherMeasure_smul_right_le hs x hβ

private theorem doubleNorm_rademacherMeasure_rpow_eq_lintegral (hs0 : s ≠ 0) (hs : s ≠ ∞)
    (x : ι × κ → E) (α : ι → ℂ) (β : κ → ℂ) :
    doubleNorm rademacherMeasure s (fun ij ↦ (α ij.1 * β ij.2) • x ij) ^ s.toReal =
      ∫⁻ z, ‖∑ ij : ι × κ, (α ij.1 * β ij.2) • (z.1 ij.1 * z.2 ij.2) • x ij‖ₑ ^ s.toReal
        ∂((Measure.pi fun _ : ι ↦ rademacherMeasure).prod
          (Measure.pi fun _ : κ ↦ rademacherMeasure)) := by
  have hm : Continuous fun z : (ι → ℝ) × (κ → ℝ) ↦
      ∑ ij : ι × κ, (z.1 ij.1 * z.2 ij.2) • (α ij.1 * β ij.2) • x ij := by fun_prop
  rw [doubleNorm_eq_eLpNorm_sum,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hs0 hs hm.aestronglyMeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [Finset.sum_congr rfl fun ij _ ↦ smul_comm (z.1 ij.1 * z.2 ij.2) (α ij.1 * β ij.2) (x ij)]

private theorem ae_forall_norm_eq_one :
    ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ rademacherMeasure).prod
      (Measure.pi fun _ : κ ↦ rademacherMeasure), (∀ i, ‖z.1 i‖ = 1) ∧ ∀ j, ‖z.2 j‖ = 1 := by
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_pi_of_ae fun _ : ι ↦
    isUnitLaw_rademacherMeasure.ae_norm_eq_one), quasiMeasurePreserving_snd.ae
    (ae_pi_of_ae fun _ : κ ↦ isUnitLaw_rademacherMeasure.ae_norm_eq_one)] with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

/-- **Averaging over rotations of the rows and columns.** Let `1 ≤ s < ∞`, let `x` and `y` be
arrays in a complex normed space, and let `α t` and `β t` be families of unimodular multipliers of
the rows and of the columns, for `t` in a finite set `T`. If for all signs `aᵢ, bⱼ = ±1` of the rows
and columns the `s`-th powers of the norms of the rotated double sums, summed over `T`, satisfy
`∑ t, ‖∑ i j, αᵢ(t) βⱼ(t) aᵢ bⱼ yᵢⱼ‖ˢ ≤ Cˢ ∑ t, ‖∑ i j, αᵢ(t) βⱼ(t) aᵢ bⱼ xᵢⱼ‖ˢ`, then the
double random norm of `y` for real signs is at most `(π / 2)⁴ C` times that of `x`. -/
theorem doubleNorm_rademacherMeasure_le_of_sum_rpow_le {T : Type*} [Fintype T] [Nonempty T]
    (hs : 1 ≤ s) (hs' : s ≠ ∞) {C : ℝ} (hC : 0 ≤ C) {α : T → ι → ℂ} {β : T → κ → ℂ}
    (hα : ∀ t i, ‖α t i‖ = 1) (hβ : ∀ t j, ‖β t j‖ = 1) {x y : ι × κ → E}
    (h : ∀ (a : ι → ℝ) (b : κ → ℝ), (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
      ∑ t, ‖∑ ij : ι × κ, (α t ij.1 * β t ij.2) • (a ij.1 * b ij.2) • y ij‖ ^ s.toReal ≤
        C ^ s.toReal *
          ∑ t, ‖∑ ij : ι × κ, (α t ij.1 * β t ij.2) • (a ij.1 * b ij.2) • x ij‖ ^ s.toReal) :
    doubleNorm rademacherMeasure s y ≤
      ENNReal.ofReal (π / 2) ^ 4 * ENNReal.ofReal C * doubleNorm rademacherMeasure s x := by
  have hs0 : s ≠ 0 := (one_pos.trans_le hs).ne'
  have hP : 0 < s.toReal := ENNReal.toReal_pos hs0 hs'
  set K := ENNReal.ofReal (π / 2) ^ 2 with hK
  let r (t : T) (x : ι × κ → E) : ι × κ → E := fun ij ↦ (α t ij.1 * β t ij.2) • x ij
  have hin (t : T) : doubleNorm rademacherMeasure s (r t x) ≤
      K * doubleNorm rademacherMeasure s x :=
    doubleNorm_rademacherMeasure_smul_le hs x (fun i ↦ (hα t i).le) fun j ↦ (hβ t j).le
  have hout (t : T) : doubleNorm rademacherMeasure s y ≤
      K * doubleNorm rademacherMeasure s (r t y) := by
    have h := doubleNorm_rademacherMeasure_smul_le hs (r t y) (α := fun i ↦ (α t i)⁻¹)
      (β := fun j ↦ (β t j)⁻¹) (fun i ↦ by simp [hα]) fun j ↦ by simp [hβ]
    have hα0 (i : ι) : α t i ≠ 0 := norm_ne_zero_iff.1 (by simp [hα])
    have hβ0 (j : κ) : β t j ≠ 0 := norm_ne_zero_iff.1 (by simp [hβ])
    simpa only [r, ← mul_inv, inv_smul_smul₀ (mul_ne_zero (hα0 _) (hβ0 _))] using h
  -- Integrate the hypothesis over the signs.
  have hsum : ∑ t, doubleNorm rademacherMeasure s (r t y) ^ s.toReal ≤
      ENNReal.ofReal C ^ s.toReal * ∑ t, doubleNorm rademacherMeasure s (r t x) ^ s.toReal := by
    simp only [r, doubleNorm_rademacherMeasure_rpow_eq_lintegral hs0 hs']
    rw [← lintegral_finsetSum _ fun t _ ↦ by fun_prop,
      ← lintegral_finsetSum _ fun t _ ↦ by fun_prop, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_forall_norm_eq_one] with z hz
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hC _), ENNReal.ofReal_sum_of_nonneg
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _, ← ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) hP.le, ← ENNReal.ofReal_rpow_of_nonneg hC hP.le, ofReal_norm] using
      ENNReal.ofReal_le_ofReal (h z.1 z.2 hz.1 hz.2)
  refine (ENNReal.rpow_le_rpow_iff hP).1 <|
    (ENNReal.mul_le_mul_iff_right (a := (Fintype.card T : ℝ≥0∞)) (by simp)
      (ENNReal.natCast_ne_top _)).1 ?_
  calc (Fintype.card T : ℝ≥0∞) * doubleNorm rademacherMeasure s y ^ s.toReal
      = ∑ _t : T, doubleNorm rademacherMeasure s y ^ s.toReal := by simp
    _ ≤ ∑ t, (K * doubleNorm rademacherMeasure s (r t y)) ^ s.toReal := by
        gcongr with t
        exact hout t
    _ = K ^ s.toReal * ∑ t, doubleNorm rademacherMeasure s (r t y) ^ s.toReal := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hP.le, Finset.mul_sum]
    _ ≤ K ^ s.toReal * (ENNReal.ofReal C ^ s.toReal *
          ∑ _t : T, (K * doubleNorm rademacherMeasure s x) ^ s.toReal) := by
        gcongr
        refine hsum.trans ?_
        gcongr with t
        exact hin t
    _ = _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hP.le, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← hK, sq K,
          ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        ring

end MeasureTheory.Measure
