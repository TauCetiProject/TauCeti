/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.StrongLaw

/-!
# Mean squared Frobenius norms of random matrices

Square-integrability of the entries controls the expected squared Frobenius norm.
For entries with the same law, the mean squared Frobenius norm is the number of entries
times the second absolute moment of that law, regardless of dependence.

For the `n × n` corners of an array with pairwise independent, identically distributed,
square-integrable entries, the strong law of large numbers upgrades this to an almost-sure
statement: the squared Frobenius norm divided by the number `n ^ 2` of entries converges almost
surely to the second absolute moment of an entry. In the normalization `Xₙ / √n` of non-Hermitian
random matrices this says that `‖Xₙ / √n‖_F ^ 2 / n`, the second moment of the singular-value
measure of `Xₙ / √n`, stays almost surely bounded. This is the almost-sure form of hypothesis (i)
of the replacement principle (Tao–Vu–Krishnapur 2010, Theorem 2.1), and the bounded-Frobenius
hypothesis of `Matrix.ae_tendsto_eigenvalueMeasure_of_ae_tendsto_singularValueMeasure`.

## Main results

* `TauCeti.Probability.integrable_frobenius_norm_sq` and
  `TauCeti.Probability.integral_frobenius_norm_sq_of_identDistrib`: integrability and the mean
  of the squared Frobenius norm.
* `TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq`: the almost-sure limit of the
  normalized squared Frobenius norms of the square corners of an i.i.d. array.
* `TauCeti.Probability.ae_eventually_sum_sum_norm_sq_le`: an almost-sure bound for the square sums
  of its rectangular corners with converging aspect ratio.

## References

* T. Tao, V. Vu, with an appendix by M. Krishnapur, *Random matrices: universality of ESDs and
  the circular law*, Ann. Probab. 38 (2010), Theorem 2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace TauCeti.Probability

variable {Ω p n E : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype n]
  [SeminormedAddCommGroup E] {P : Measure Ω} {X : Ω → Matrix p n E}

/-- The squared Frobenius norm of a matrix with square-integrable entries is integrable. -/
theorem integrable_frobenius_norm_sq (hX : ∀ i j, MemLp (fun ω ↦ X ω i j) 2 P) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hnorm : MemLp (fun ω ↦ ‖X ω i j‖) 2 P :=
    (hX i j).of_le_eNorm (hX i j).aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  exact hnorm.integrable_sq

/-- With a common entry law the expected squared Frobenius norm is the entry count times
the second absolute moment. For non-square-integrable data both Bochner integrals are zero. -/
theorem integral_frobenius_norm_sq_of_identDistrib [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Z : Ω' → E}
    (hid : ∀ i j, IdentDistrib (fun ω ↦ X ω i j) Z P Q) :
    (∫ ω, ‖X ω‖ ^ 2 ∂P) =
      (Fintype.card p * Fintype.card n : ℝ) * ∫ ω, ‖Z ω‖ ^ 2 ∂Q := by
  have hsq (i : p) (j : n) : IdentDistrib (fun ω ↦ ‖X ω i j‖ ^ 2) (fun ω ↦ ‖Z ω‖ ^ 2) P Q :=
    (hid i j).comp (by fun_prop : Measurable (fun z : E ↦ ‖z‖ ^ 2))
  by_cases hZ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) Q
  · have hint (i : p) (j : n) := (hsq i j).integrable_iff.2 hZ
    simp_rw [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hint _ j), fun i j ↦ (hsq i j).integral_eq]
    simp [mul_assoc]
  rw [integral_undef hZ, mul_zero]
  rcases isEmpty_or_nonempty p with hp | hp
  · simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  apply integral_undef
  obtain ⟨i⟩ := hp
  obtain ⟨j⟩ := hn
  intro hX
  apply hZ
  refine (hsq i j).integrable_iff.1 (hX.mono' (hsq i j).aemeasurable_fst.aestronglyMeasurable ?_)
  refine .of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), Matrix.frobenius_norm_sq_eq_sum_norm_sq]
  exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖X ω i k‖)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (‖X ω k l‖))
      (Finset.mem_univ i))

/-- **Strong law for normalized Frobenius norms.** If the entries of an array indexed by `ℕ × ℕ`
are pairwise independent and identically distributed with finite second moment, then almost surely
the squared Frobenius norms of the `n × n` corners, divided by the number `n ^ 2` of entries,
converge to the second absolute moment of an entry. -/
theorem ae_tendsto_frobenius_norm_sq_div_sq [MeasurableSpace E] [OpensMeasurableSpace E]
    {x : ℕ × ℕ → Ω → E} (h2 : MemLp (x (0, 0)) 2 P)
    (hind : Pairwise fun ij kl ↦ IndepFun (x ij) (x kl) P)
    (hid : ∀ ij, IdentDistrib (x ij) (x (0, 0)) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k : ℕ ↦ ‖Matrix.of fun i j : Fin k ↦ x (i, j) ω‖ ^ 2 / (k : ℝ) ^ 2) Filter.atTop
      (nhds (∫ ω, ‖x (0, 0) ω‖ ^ 2 ∂P)) := by
  have hsq : Measurable fun v : E ↦ ‖v‖ ^ 2 := by fun_prop
  have hnorm : MemLp (fun ω ↦ ‖x (0, 0) ω‖) 2 P :=
    h2.of_le_eNorm h2.aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  filter_upwards [ae_tendsto_inv_smul_sum_fin_prod_fin (X := fun ij ω ↦ ‖x ij ω‖ ^ 2)
    hnorm.integrable_sq (fun _ _ h ↦ (hind h).comp hsq hsq) (fun ij ↦ (hid ij).comp hsq)]
    with ω hω
  simpa only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Matrix.of_apply, ← Fintype.sum_prod_type',
    smul_eq_mul, div_eq_inv_mul] using hω

/-- If the entries of an array indexed by `ℕ × ℕ` are pairwise independent and identically
distributed with finite second moment and `d(n) / n → y > 0`, then almost surely the sums of the
squared entries of the `d(n) × n` corners are eventually at most `c σ d(n) n`. Here `σ` is any
number above the second absolute moment of an entry, and `c = (y + 1) + (y⁻¹ + 1)` only depends on
the limiting aspect ratio. -/
theorem ae_eventually_sum_sum_norm_sq_le [MeasurableSpace E] [OpensMeasurableSpace E]
    {x : ℕ × ℕ → Ω → E} (h2 : MemLp (x (0, 0)) 2 P)
    (hind : Pairwise fun ij kl ↦ IndepFun (x ij) (x kl) P)
    (hid : ∀ ij, IdentDistrib (x ij) (x (0, 0)) P P) {d : ℕ → ℕ} {y : ℝ}
    (hd : Filter.Tendsto (fun n ↦ (d n : ℝ) / n) Filter.atTop (nhds y)) (hy : 0 < y) {σ : ℝ}
    (hσ : ∫ ω, ‖x (0, 0) ω‖ ^ 2 ∂P < σ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ∑ i : Fin (d n), ∑ j : Fin n, ‖x (i, j) ω‖ ^ 2 ≤
      (y + 1 + (y⁻¹ + 1)) * σ * (d n * n) := by
  have hσ0 : 0 ≤ σ := (integral_nonneg fun ω ↦ sq_nonneg _).trans hσ.le
  have hdi := hd.inv₀ hy.ne'
  filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq h2 hind hid] with ω hω
  -- Compare the `d(n) × n` corner with the square corner of size `max d(n) n`.
  have hN : Filter.Tendsto (fun n ↦ max (d n) n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ le_max_right _ _) Filter.tendsto_id
  filter_upwards [(hω.comp hN).eventually_lt_const hσ, hd.eventually_lt_const (lt_add_one y),
    hdi.eventually_lt_const (lt_add_one y⁻¹), hd.eventually_const_lt hy,
    Filter.eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d n := (div_pos_iff_of_pos_right hn').1 h₄
  have hNpos : (0 : ℝ) < (max (d n) n : ℕ) := by exact_mod_cast lt_max_of_lt_right hn
  have hsum : ∑ i : Fin (d n), ∑ j : Fin n, ‖x (i, j) ω‖ ^ 2 ≤
      ‖Matrix.of fun i j : Fin (max (d n) n) ↦ x (i, j) ω‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_submatrix_le
      (Matrix.of fun i j : Fin (max (d n) n) ↦ x (i, j) ω)
      (Fin.castLE_injective (le_max_left (d n) n)) (Fin.castLE_injective (le_max_right (d n) n))) 2
    simpa only [Matrix.frobenius_norm_sq_eq_sum_norm_sq (Matrix.submatrix _ _ _),
      Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE] using h
  have hle : ((max (d n) n : ℕ) : ℝ) ^ 2 ≤ (y + 1 + (y⁻¹ + 1)) * (d n * n) := by
    have h₂' := (div_lt_iff₀ hn').1 h₂
    rw [inv_div, div_lt_iff₀ hd0] at h₃
    have h₅ : 0 < y⁻¹ := by positivity
    rcases le_total (d n) n with h | h
    · rw [max_eq_right h]
      nlinarith [mul_pos hd0 hn', mul_pos hy (mul_pos hd0 hn'), mul_lt_mul_of_pos_right h₃ hn']
    · rw [max_eq_left h]
      nlinarith [mul_pos hd0 hn', mul_pos h₅ (mul_pos hd0 hn'), mul_lt_mul_of_pos_right h₂' hd0]
  simp only [Function.comp_apply] at h₁
  rw [div_lt_iff₀ (pow_pos hNpos 2)] at h₁
  calc _ ≤ σ * ((max (d n) n : ℕ) : ℝ) ^ 2 := hsum.trans h₁.le
    _ ≤ σ * ((y + 1 + (y⁻¹ + 1)) * (d n * n)) := mul_le_mul_of_nonneg_left hle hσ0
    _ = _ := by ring

end TauCeti.Probability
