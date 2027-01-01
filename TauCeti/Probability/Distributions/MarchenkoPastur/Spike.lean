/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Outlier
public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
import TauCeti.Analysis.Matrix.Eigenvalues.Order
import TauCeti.Topology.Order.Lattice

/-!
# The secular equation of a spike above the Marchenko–Pastur edge

Let `s = marchenkoPasturCompanion y` be the companion transform of the Marchenko–Pastur law
`MP_y`, from `TauCeti.Probability.Distributions.MarchenkoPastur.Companion`. This file proves the
deterministic facts behind the outlier of the rank-one spiked sample covariance
`T^{1/2} X Xᴴ T^{1/2} / n` with `T = diag(ℓ, 1, …, 1)`. The nonzero eigenvalues of this matrix are
those of a rank-one perturbation, with weight `ℓ`, of the companion matrix of the other rows, and
eigenvalues above the bulk solve a secular equation whose limit is `1 + ℓ s(x) = 0`. Above the
edge `(1 + √y)²` this limiting equation has a solution exactly when `ℓ > 1 + √y`, and the solution
is then `ψ(ℓ) = ℓ (1 + y / (ℓ - 1))`; the sign of `1 + ℓ s(x)` changes there and nowhere else. At
`ψ(ℓ)` the derivative of `s` is `(ℓ - 1)² / (ℓ² ((ℓ - 1)² - y))`, so
`(ℓ ψ(ℓ) s'(ψ(ℓ)))⁻¹ = (1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))`, the limiting squared overlap
of the leading sample eigenvector with the spike. At the threshold `ℓ = 1 + √y` the outlier location
is the edge and, for `y > 0`, the overlap vanishes.

`y.marchenkoPasturSpikeLimit ℓ` is the limit of the sample eigenvalue that a spike `ℓ` creates:
`ψ(ℓ)` for `ℓ > 1 + √y`, and the edge otherwise. It is monotone in `ℓ`, and at `x` above the edge
the sign of `1 + ℓ s(x)` is that of `x - y.marchenkoPasturSpikeLimit ℓ`.

The last part applies this to Hermitian matrices `H` whose largest eigenvalue tends to the edge and
whose isotropic resolvent `uᴴ (H - x)⁻¹ u` tends to `s(x)` at real `x` above the edge: it gives the
limits of the largest eigenvalue of `H + ℓ u uᴴ` and of the overlap of its top eigenvectors with
`u`, from the general theorems of `TauCeti.Analysis.Matrix.Resolvent.Outlier`.

## Main results

* `TauCeti.Probability.one_add_sqrt_sq_lt_mul_one_add_div_sub_one`: the outlier location lies
  above the upper edge.
* `Real.mul_one_add_div_sub_one_sub_one_add_sqrt_sq`: the signed difference of the two is
  `(ℓ - 1 - √y)² / (ℓ - 1)`.
* `TauCeti.Probability.one_add_mul_marchenkoPasturCompanion_eq_zero_iff`,
  `TauCeti.Probability.one_add_mul_marchenkoPasturCompanion_pos_iff`,
  `TauCeti.Probability.one_add_mul_marchenkoPasturCompanion_neg_iff`: the limiting secular
  equation of a spike and its sign.
* `NNReal.strictMonoOn_mul_one_add_div_sub_one`: strict monotonicity of the outlier location.
* `NNReal.marchenkoPasturSpikeLimit`: the limit of the sample eigenvalue of a spike,
  with its monotonicity `NNReal.monotone_marchenkoPasturSpikeLimit` and the signs
  `TauCeti.Probability.one_add_mul_marchenkoPasturCompanion_pos_iff_marchenkoPasturSpikeLimit_lt`,
  `TauCeti.Probability.one_add_mul_marchenkoPasturCompanion_neg_iff_lt_marchenkoPasturSpikeLimit`,
  also at the population variance `max ℓ 0` of a spike `ℓ` of either sign:
  `TauCeti.Probability.one_add_max_zero_mul_marchenkoPasturCompanion_pos_iff`,
  `TauCeti.Probability.one_add_max_zero_mul_marchenkoPasturCompanion_neg_iff`.
* `TauCeti.Probability.marchenkoPasturCompanion_mul_one_add_div_sub_one`: the value `-ℓ⁻¹` of the
  companion transform at the outlier location.
* `TauCeti.Probability.deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one`,
  `TauCeti.Probability.inv_mul_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one`: the
  derivative at the outlier location and the limiting squared overlap.
* `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur`: the largest
  eigenvalue of a rank-one perturbation with a Marchenko–Pastur isotropic resolvent.
* `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_lt`,
  `TauCeti.Probability.tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_le`: the squared overlap
  of its top eigenvectors with the perturbation, above the threshold and, for `y > 0` and `ℓ > 0`,
  at or below it.
* `TauCeti.Probability.tendsto_zero_of_frequently_nhdsGT_one_add_sqrt`: a criterion for the squared
  overlap to vanish at or below the threshold, by comparison with spikes above it.

## References

* J. Baik, J. W. Silverstein, *Eigenvalues of large sample covariance matrices of spiked
  population models*, J. Multivariate Anal. 97 (2006), 1382–1408.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, §3.1.
* J. Yao, S. Zheng, Z. Bai, *Large Sample Covariance Matrices and High-Dimensional Data Analysis*,
  Cambridge University Press, 2015, Theorems 11.3 and 11.5.
-/

public section

noncomputable section

open Filter Topology
open scoped NNReal

namespace TauCeti.Probability

variable {y : ℝ≥0} {x : ℝ}

/-- For `ℓ > 1 + √y`, the quantity `ℓ - 1` is positive. -/
private lemma sub_one_pos_of_one_add_sqrt_lt {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) : 0 < ℓ - 1 := by
  linarith [Real.sqrt_nonneg (y : ℝ)]

/-- The signed difference of the outlier location `ℓ (1 + y / (ℓ - 1))` and the edge `(1 + √y)²` is
`(ℓ - 1 - √y)² / (ℓ - 1)`. For `ℓ > 1`, in particular for `ℓ > 1 + √y`, it is nonnegative and is the
distance of the two. -/
theorem _root_.Real.mul_one_add_div_sub_one_sub_one_add_sqrt_sq {y ℓ : ℝ} (hy : 0 ≤ y)
    (hℓ : ℓ ≠ 1) : ℓ * (1 + y / (ℓ - 1)) - (1 + √y) ^ 2 = (ℓ - 1 - √y) ^ 2 / (ℓ - 1) := by
  have h : ℓ - 1 ≠ 0 := sub_ne_zero.2 hℓ
  field_simp
  linear_combination (-ℓ) * Real.sq_sqrt hy

/-- For `ℓ > 1 + √y`, the outlier location `ℓ (1 + y / (ℓ - 1))` lies above the upper edge
`(1 + √y)²` of `MP_y`; the two agree at `ℓ = 1 + √y`, by
`Real.mul_one_add_div_sub_one_one_add_sqrt`. -/
theorem one_add_sqrt_sq_lt_mul_one_add_div_sub_one {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) :
    (1 + √(y : ℝ)) ^ 2 < ℓ * (1 + y / (ℓ - 1)) := by
  have hu := sub_one_pos_of_one_add_sqrt_lt hℓ
  rw [← sub_pos, Real.mul_one_add_div_sub_one_sub_one_add_sqrt_sq y.coe_nonneg (sub_pos.1 hu).ne']
  exact div_pos (pow_pos (by linarith) 2) hu

/-- At the threshold `ℓ = 1 + √y`, the outlier location `ℓ (1 + y / (ℓ - 1))` is `(1 + √y)²`, which
is the upper edge of `MP_y` for `y ≥ 0`. -/
theorem _root_.Real.mul_one_add_div_sub_one_one_add_sqrt (y : ℝ) :
    (1 + √y) * (1 + y / (1 + √y - 1)) = (1 + √y) ^ 2 := by
  rw [add_sub_cancel_left, Real.div_sqrt, sq]

/-- At the threshold `ℓ = 1 + √y` with `y > 0`, the numerator `1 - y / (ℓ - 1)²` of the limiting
squared overlap vanishes. -/
theorem _root_.Real.one_sub_div_sub_one_sq_one_add_sqrt {y : ℝ} (hy : 0 < y) :
    1 - y / (1 + √y - 1) ^ 2 = 0 := by
  rw [add_sub_cancel_left, Real.sq_sqrt hy.le, div_self hy.ne', sub_self]

/-- For `ℓ > 1 + √y`, the quantity `(ℓ - 1)² - y` is positive. -/
private lemma sub_one_sq_sub_pos {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) : 0 < (ℓ - 1) ^ 2 - y := by
  have hr := Real.sq_sqrt y.coe_nonneg
  nlinarith [Real.sqrt_nonneg (y : ℝ)]

/-- At `s = -ℓ⁻¹` and the outlier location `ψ = ℓ (1 + y / (ℓ - 1))`, the quantity
`2 ψ s + (ψ + 1 - y)` is `((ℓ - 1)² - y) / (ℓ - 1)`. -/
private lemma two_mul_mul_neg_inv_add {ℓ : ℝ} (hℓ0 : ℓ ≠ 0) (hℓ1 : ℓ - 1 ≠ 0) :
    2 * (ℓ * (1 + y / (ℓ - 1))) * -ℓ⁻¹ + (ℓ * (1 + y / (ℓ - 1)) + 1 - y) =
      ((ℓ - 1) ^ 2 - y) / (ℓ - 1) := by
  field_simp
  ring

/-- **The limiting secular equation of a spike.** Above the upper edge of `MP_y`, the equation
`1 + ℓ s(x) = 0` in the companion transform `s` holds exactly when `ℓ > 1 + √y` and
`x = ℓ (1 + y / (ℓ - 1))`. -/
theorem one_add_mul_marchenkoPasturCompanion_eq_zero_iff {ℓ : ℝ}
    (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    1 + ℓ * marchenkoPasturCompanion y x = 0 ↔ 1 + √(y : ℝ) < ℓ ∧ x = ℓ * (1 + y / (ℓ - 1)) := by
  have hq := marchenkoPasturCompanion_quadratic_eq_zero_of_lt hx
  have hP := two_mul_mul_marchenkoPasturCompanion_add_pos hx
  have hs := marchenkoPasturCompanion_neg hx
  have hlow := neg_inv_one_add_sqrt_lt_marchenkoPasturCompanion hx
  have hr0 := Real.sqrt_nonneg (y : ℝ)
  set s := marchenkoPasturCompanion y x
  constructor
  · intro h
    have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at h
    have hsℓ : s = -ℓ⁻¹ := by field_simp; linear_combination h
    have hℓ : 1 + √(y : ℝ) < ℓ := by
      rw [hsℓ, neg_lt_neg_iff] at hlow
      have hℓpos : 0 < ℓ := by
        by_contra! hℓ'
        have : 0 ≤ -ℓ⁻¹ := neg_nonneg.2 (inv_nonpos.2 hℓ')
        linarith
      exact (inv_lt_inv₀ hℓpos (by positivity)).1 hlow
    have hℓ1 : ℓ - 1 ≠ 0 := by linarith
    refine ⟨hℓ, ?_⟩
    rw [hsℓ] at hq
    field_simp at hq ⊢
    linear_combination -hq
  · rintro ⟨hℓ, rfl⟩
    have hℓ1 := sub_one_pos_of_one_add_sqrt_lt hℓ
    have hℓ0 : ℓ ≠ 0 := by linarith
    have ht : (ℓ * (1 + y / (ℓ - 1))) * (-ℓ⁻¹ * -ℓ⁻¹) +
        (ℓ * (1 + y / (ℓ - 1)) + 1 - y) * -ℓ⁻¹ + 1 = 0 := by
      field_simp
      ring
    have ht' : 0 < 2 * (ℓ * (1 + y / (ℓ - 1))) * -ℓ⁻¹ + (ℓ * (1 + y / (ℓ - 1)) + 1 - y) := by
      rw [two_mul_mul_neg_inv_add hℓ0 hℓ1.ne']
      exact div_pos (sub_one_sq_sub_pos hℓ) hℓ1
    -- Both `s` and `-ℓ⁻¹` are roots to the right of the midpoint, so they coincide.
    have h : (s - -ℓ⁻¹) * (ℓ * (1 + y / (ℓ - 1)) * (s + -ℓ⁻¹) + (ℓ * (1 + y / (ℓ - 1)) + 1 - y)) =
        0 := by
      linear_combination hq - ht
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (by linarith))]
    field_simp
    ring

/-- **The sign of the limiting secular function of a spike.** Above the upper edge of `MP_y`,
`1 + ℓ s(x) > 0` for the companion transform `s` exactly when `ℓ ≤ 1 + √y` or
`x > ℓ (1 + y / (ℓ - 1))`. -/
theorem one_add_mul_marchenkoPasturCompanion_pos_iff {ℓ : ℝ} (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    0 < 1 + ℓ * marchenkoPasturCompanion y x ↔
      ℓ ≤ 1 + √(y : ℝ) ∨ ℓ * (1 + y / (ℓ - 1)) < x := by
  have hs := marchenkoPasturCompanion_neg hx
  have hlow := neg_one_lt_mul_marchenkoPasturCompanion hx
  rcases le_or_gt ℓ (1 + √(y : ℝ)) with hℓ | hℓ
  · simp only [hℓ, true_or, iff_true]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hℓ) hs.le]
  -- Above the threshold, compare with the value `-ℓ⁻¹` at the outlier location.
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  have hℓ0 : 0 < ℓ := by linarith [Real.sqrt_nonneg (y : ℝ)]
  have h0 := ((one_add_mul_marchenkoPasturCompanion_eq_zero_iff hψ).2 ⟨hℓ, rfl⟩)
  simp only [not_le.2 hℓ, false_or]
  rw [← strictMonoOn_marchenkoPasturCompanion.lt_iff_lt hψ hx]
  constructor <;> intro h <;> nlinarith

/-- Above the upper edge of `MP_y`, `1 + ℓ s(x) < 0` for the companion transform `s` exactly
when `ℓ > 1 + √y` and `x < ℓ (1 + y / (ℓ - 1))`. -/
theorem one_add_mul_marchenkoPasturCompanion_neg_iff {ℓ : ℝ} (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    1 + ℓ * marchenkoPasturCompanion y x < 0 ↔
      1 + √(y : ℝ) < ℓ ∧ x < ℓ * (1 + y / (ℓ - 1)) := by
  have hpos := one_add_mul_marchenkoPasturCompanion_pos_iff (ℓ := ℓ) hx
  have heq := one_add_mul_marchenkoPasturCompanion_eq_zero_iff (ℓ := ℓ) hx
  constructor
  · intro h
    have h1 : ¬ 0 < 1 + ℓ * marchenkoPasturCompanion y x := by linarith
    have h2 : ¬ 1 + ℓ * marchenkoPasturCompanion y x = 0 := h.ne
    rw [hpos] at h1
    rw [heq] at h2
    push Not at h1
    exact ⟨h1.1, lt_of_le_of_ne h1.2 fun h' ↦ h2 ⟨h1.1, h'⟩⟩
  · rintro ⟨hℓ, hlt⟩
    rcases lt_trichotomy (1 + ℓ * marchenkoPasturCompanion y x) 0 with h | h | h
    · exact h
    · exact absurd (heq.1 h).2 hlt.ne
    · rcases hpos.1 h with h' | h' <;> linarith

/-- The outlier location `ℓ (1 + y / (ℓ - 1))` is strictly increasing in the spike `ℓ > 1 + √y`. -/
theorem _root_.NNReal.strictMonoOn_mul_one_add_div_sub_one (y : ℝ≥0) :
    StrictMonoOn (fun ℓ : ℝ ↦ ℓ * (1 + y / (ℓ - 1))) (Set.Ioi (1 + √(y : ℝ))) := by
  intro ℓ hℓ ℓ' _ h
  -- At the outlier location of `ℓ` the secular function of `ℓ` is `0`, so that of `ℓ'` is negative.
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  have h0 := (one_add_mul_marchenkoPasturCompanion_eq_zero_iff hψ).2 ⟨hℓ, rfl⟩
  refine ((one_add_mul_marchenkoPasturCompanion_neg_iff hψ).1 ?_).2
  linarith [mul_lt_mul_of_neg_right h (marchenkoPasturCompanion_neg hψ)]

/-! ### The limit of the sample eigenvalue of a spike -/

/-- The limit of the sample eigenvalue of a population spike `ℓ`: the outlier location
`ℓ (1 + y / (ℓ - 1))` if `ℓ > 1 + √y`, and the upper edge `(1 + √y)²` of `MP_y` otherwise. -/
def _root_.NNReal.marchenkoPasturSpikeLimit (y : ℝ≥0) (ℓ : ℝ) : ℝ :=
  if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2

/-- The defining formula of `NNReal.marchenkoPasturSpikeLimit`. -/
theorem _root_.NNReal.marchenkoPasturSpikeLimit_def (y : ℝ≥0) (ℓ : ℝ) :
    y.marchenkoPasturSpikeLimit ℓ =
      if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2 := (rfl)

/-- Above the threshold, the limit of the sample eigenvalue is the outlier location. -/
theorem _root_.NNReal.marchenkoPasturSpikeLimit_of_lt {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) :
    y.marchenkoPasturSpikeLimit ℓ = ℓ * (1 + y / (ℓ - 1)) := ite_eq_left hℓ

/-- At or below the threshold, the limit of the sample eigenvalue is the upper edge of `MP_y`. -/
@[simp]
theorem _root_.NNReal.marchenkoPasturSpikeLimit_of_le {ℓ : ℝ} (hℓ : ℓ ≤ 1 + √(y : ℝ)) :
    y.marchenkoPasturSpikeLimit ℓ = (1 + √(y : ℝ)) ^ 2 := ite_eq_right hℓ.not_gt

/-- A negative spike has the same limit as the spike `0`. -/
@[simp]
theorem _root_.NNReal.marchenkoPasturSpikeLimit_max_zero (y : ℝ≥0) (ℓ : ℝ) :
    y.marchenkoPasturSpikeLimit (max ℓ 0) = y.marchenkoPasturSpikeLimit ℓ := by
  rcases le_total 0 ℓ with h | h
  · rw [max_eq_left h]
  · have h0 : 0 ≤ 1 + √(y : ℝ) := by positivity
    rw [max_eq_right h, NNReal.marchenkoPasturSpikeLimit_of_le h0,
      NNReal.marchenkoPasturSpikeLimit_of_le (h.trans h0)]

/-- The limit of the sample eigenvalue of a spike is at least the upper edge of `MP_y`. -/
theorem _root_.NNReal.one_add_sqrt_sq_le_marchenkoPasturSpikeLimit (y : ℝ≥0) (ℓ : ℝ) :
    (1 + √(y : ℝ)) ^ 2 ≤ y.marchenkoPasturSpikeLimit ℓ := by
  rcases lt_or_ge (1 + √(y : ℝ)) ℓ with h | h
  · exact (one_add_sqrt_sq_lt_mul_one_add_div_sub_one h).le.trans_eq
      (NNReal.marchenkoPasturSpikeLimit_of_lt h).symm
  · exact (NNReal.marchenkoPasturSpikeLimit_of_le h).ge

/-- The limit for the spike `ℓ` lies above the upper edge of `MP_y` exactly when `ℓ > 1 + √y`. -/
@[simp]
theorem _root_.NNReal.one_add_sqrt_sq_lt_marchenkoPasturSpikeLimit_iff {ℓ : ℝ} :
    (1 + √(y : ℝ)) ^ 2 < y.marchenkoPasturSpikeLimit ℓ ↔ 1 + √(y : ℝ) < ℓ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hℓ
    exact h.ne' (NNReal.marchenkoPasturSpikeLimit_of_le hℓ)
  · exact (one_add_sqrt_sq_lt_mul_one_add_div_sub_one h).trans_eq
      (NNReal.marchenkoPasturSpikeLimit_of_lt h).symm

/-- The limit of the sample eigenvalue is monotone in the spike. -/
theorem _root_.NNReal.monotone_marchenkoPasturSpikeLimit (y : ℝ≥0) :
    Monotone y.marchenkoPasturSpikeLimit := by
  intro ℓ ℓ' h
  rcases lt_or_ge (1 + √(y : ℝ)) ℓ with hℓ | hℓ
  · rw [NNReal.marchenkoPasturSpikeLimit_of_lt hℓ,
      NNReal.marchenkoPasturSpikeLimit_of_lt (hℓ.trans_le h)]
    exact y.strictMonoOn_mul_one_add_div_sub_one.monotoneOn hℓ (hℓ.trans_le h) h
  · exact (NNReal.marchenkoPasturSpikeLimit_of_le hℓ).trans_le
      (y.one_add_sqrt_sq_le_marchenkoPasturSpikeLimit ℓ')

/-- Above the threshold, the limit of the sample eigenvalue determines the spike. -/
theorem _root_.NNReal.marchenkoPasturSpikeLimit_inj {ℓ ℓ' : ℝ} (hℓ' : 1 + √(y : ℝ) < ℓ') :
    y.marchenkoPasturSpikeLimit ℓ = y.marchenkoPasturSpikeLimit ℓ' ↔ ℓ = ℓ' := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have hℓ : 1 + √(y : ℝ) < ℓ := NNReal.one_add_sqrt_sq_lt_marchenkoPasturSpikeLimit_iff.1
    ((NNReal.one_add_sqrt_sq_lt_marchenkoPasturSpikeLimit_iff.2 hℓ').trans_eq h.symm)
  rw [NNReal.marchenkoPasturSpikeLimit_of_lt hℓ, NNReal.marchenkoPasturSpikeLimit_of_lt hℓ'] at h
  exact y.strictMonoOn_mul_one_add_div_sub_one.injOn hℓ hℓ' h

/-- Above the upper edge of `MP_y`, `1 + ℓ s(x) > 0` for the companion transform `s` exactly when
`x` lies above the limit of the sample eigenvalue of the spike `ℓ`. -/
theorem one_add_mul_marchenkoPasturCompanion_pos_iff_marchenkoPasturSpikeLimit_lt {ℓ : ℝ}
    (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    0 < 1 + ℓ * marchenkoPasturCompanion y x ↔ y.marchenkoPasturSpikeLimit ℓ < x := by
  rw [one_add_mul_marchenkoPasturCompanion_pos_iff hx]
  rcases lt_or_ge (1 + √(y : ℝ)) ℓ with h | h
  · simp only [NNReal.marchenkoPasturSpikeLimit_of_lt h, h.not_ge, false_or]
  · simp only [NNReal.marchenkoPasturSpikeLimit_of_le h, h, hx, true_or]

/-- Above the upper edge of `MP_y`, `1 + ℓ s(x) < 0` for the companion transform `s` exactly when
`x` lies below the limit of the sample eigenvalue of the spike `ℓ`. -/
theorem one_add_mul_marchenkoPasturCompanion_neg_iff_lt_marchenkoPasturSpikeLimit {ℓ : ℝ}
    (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    1 + ℓ * marchenkoPasturCompanion y x < 0 ↔ x < y.marchenkoPasturSpikeLimit ℓ := by
  rw [one_add_mul_marchenkoPasturCompanion_neg_iff hx]
  rcases lt_or_ge (1 + √(y : ℝ)) ℓ with h | h
  · simp only [NNReal.marchenkoPasturSpikeLimit_of_lt h, h, true_and]
  · simp only [NNReal.marchenkoPasturSpikeLimit_of_le h, h.not_gt, hx.not_gt, false_and]

/-- The sign of the limiting secular function at the population variance `max ℓ 0` of a spike `ℓ`:
above the upper edge of `MP_y` it is positive exactly when `x` lies above the limit of the sample
eigenvalue of `ℓ`. -/
theorem one_add_max_zero_mul_marchenkoPasturCompanion_pos_iff {ℓ : ℝ}
    (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    0 < 1 + max ℓ 0 * marchenkoPasturCompanion y x ↔ y.marchenkoPasturSpikeLimit ℓ < x := by
  rw [one_add_mul_marchenkoPasturCompanion_pos_iff_marchenkoPasturSpikeLimit_lt hx,
    y.marchenkoPasturSpikeLimit_max_zero]

/-- The sign of the limiting secular function at the population variance `max ℓ 0` of a spike `ℓ`:
above the upper edge of `MP_y` it is negative exactly when `x` lies below the limit of the sample
eigenvalue of `ℓ`. -/
theorem one_add_max_zero_mul_marchenkoPasturCompanion_neg_iff {ℓ : ℝ}
    (hx : (1 + √(y : ℝ)) ^ 2 < x) :
    1 + max ℓ 0 * marchenkoPasturCompanion y x < 0 ↔ x < y.marchenkoPasturSpikeLimit ℓ := by
  rw [one_add_mul_marchenkoPasturCompanion_neg_iff_lt_marchenkoPasturSpikeLimit hx,
    y.marchenkoPasturSpikeLimit_max_zero]

/-- **A comparison criterion for a vanishing overlap.** Let `y > 0` and `ℓ ≤ 1 + √y`, let the
numbers `μ k` tend to the upper edge of `MP_y` and let `t k ≥ 0`. Suppose that for spikes `ℓ'`
arbitrarily close to `1 + √y` from above there are numbers `Λ k` that tend to the outlier location
of `ℓ'` and satisfy `ℓ' μ ≤ Λ (ℓ' - (ℓ' - ℓ) t)`. Then `t k` tends to `0`. By
`Matrix.mul_re_star_dotProduct_sampleCovariance_spikedData_mulVec_le`, the inequality holds if `μ`
and `Λ` are the largest eigenvalues of the sample covariances with the spikes `ℓ` and `ℓ'`, and `t`
is the squared overlap of a top unit eigenvector for `ℓ` with the spike. -/
theorem tendsto_zero_of_frequently_nhdsGT_one_add_sqrt {κ : Type*} {l : Filter κ} {ℓ : ℝ}
    (hy : 0 < y) (hℓ : ℓ ≤ 1 + √(y : ℝ)) {t μ : κ → ℝ} (ht : ∀ᶠ k in l, 0 ≤ t k)
    (hμ : Tendsto μ l (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (h : ∃ᶠ ℓ' in 𝓝[>] (1 + √(y : ℝ)), ∃ Λ : κ → ℝ, Tendsto Λ l (𝓝 (ℓ' * (1 + y / (ℓ' - 1)))) ∧
      ∀ᶠ k in l, ℓ' * μ k ≤ Λ k * (ℓ' - (ℓ' - ℓ) * t k)) : Tendsto t l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h ↦ ht.mono fun k hk ↦ h.trans_le hk, fun ε hε ↦ ?_⟩
  have hs : 0 < √(y : ℝ) := Real.sqrt_pos.2 hy
  obtain ⟨ℓ', ⟨Λ, hΛ, h⟩, hℓ', hε'⟩ := (h.and_eventually (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hε hs)))))).exists
  rw [Set.mem_Ioi] at hℓ'
  have h0 : 0 < ℓ' := by linarith
  have h1 : 0 < ℓ' - 1 := by linarith
  have hψ : 1 ≤ 1 + (y : ℝ) / (ℓ' - 1) := le_add_of_nonneg_right (by positivity)
  -- In the limit, the inequality for the spike `ℓ'` bounds `t k` by a number less than `ε`.
  have hlt : ℓ' * (ℓ' * (1 + y / (ℓ' - 1)) - (1 + √(y : ℝ)) ^ 2) <
      ε * (ℓ' - ℓ) * (ℓ' * (1 + y / (ℓ' - 1))) := by
    have h : (ℓ' - 1 - √(y : ℝ)) ^ 2 / (ℓ' - 1) < ε * (ℓ' - ℓ) := by
      rw [div_lt_iff₀ h1, sq, mul_assoc, mul_left_comm]
      exact mul_lt_mul' (by linarith) (by nlinarith) (by linarith) (by linarith)
    rw [Real.mul_one_add_div_sub_one_sub_one_add_sqrt_sq y.coe_nonneg (by linarith), mul_left_comm]
    exact mul_lt_mul_of_pos_left (h.trans_le (le_mul_of_one_le_right (by nlinarith) hψ)) h0
  filter_upwards [h, ((hΛ.sub hμ).const_mul ℓ').eventually_lt (hΛ.const_mul (ε * (ℓ' - ℓ))) hlt,
    hΛ.eventually (lt_mem_nhds (mul_pos h0 (one_pos.trans_le hψ)))] with k hk h₁ h₂
  by_contra! hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg h₂.le (by linarith : 0 ≤ ℓ' - ℓ))]

/-! ### Values at the outlier location -/

/-- For `ℓ > 1 + √y`, the companion transform of `MP_y` takes the value `-ℓ⁻¹` at the outlier
location `ℓ (1 + y / (ℓ - 1))`. -/
theorem marchenkoPasturCompanion_mul_one_add_div_sub_one {ℓ : ℝ} (hℓ : 1 + √(y : ℝ) < ℓ) :
    marchenkoPasturCompanion y (ℓ * (1 + y / (ℓ - 1))) = -ℓ⁻¹ := by
  have h := (one_add_mul_marchenkoPasturCompanion_eq_zero_iff
    (one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ)).2 ⟨hℓ, rfl⟩
  have hℓ0 : ℓ ≠ 0 := by linarith [Real.sqrt_nonneg (y : ℝ)]
  field_simp
  linear_combination h

/-- For `ℓ > 1 + √y`, the derivative of the companion transform of `MP_y` at the outlier location
`ψ = ℓ (1 + y / (ℓ - 1))` is `(ℓ - 1)² / (ℓ² ((ℓ - 1)² - y))`. -/
theorem deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one {ℓ : ℝ}
    (hℓ : 1 + √(y : ℝ) < ℓ) :
    deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))) =
      (ℓ - 1) ^ 2 / (ℓ ^ 2 * ((ℓ - 1) ^ 2 - y)) := by
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  have hd := deriv_marchenkoPasturCompanion_mul_two_mul_mul_marchenkoPasturCompanion_add
    (notMem_support_marchenkoPastur_of_lt hψ) (pos_of_one_add_sqrt_sq_lt hψ).ne'
  have hℓ1 := sub_one_pos_of_one_add_sqrt_lt hℓ
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hD := sub_one_sq_sub_pos hℓ
  rw [marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ, two_mul_mul_neg_inv_add hℓ0 hℓ1.ne']
    at hd
  set d := deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1)))
  rw [eq_div_iff (by positivity)]
  field_simp at hd
  linear_combination hd

/-- For `ℓ > 1 + √y` and the outlier location `ψ = ℓ (1 + y / (ℓ - 1))`, the companion transform
`s` of `MP_y` satisfies `(ℓ ψ s'(ψ))⁻¹ = (1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))`; this is the
limiting squared overlap of the leading sample eigenvector of a spiked sample covariance with the
spike. -/
theorem inv_mul_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one {ℓ : ℝ}
    (hℓ : 1 + √(y : ℝ) < ℓ) :
    (ℓ * (ℓ * (1 + y / (ℓ - 1))) *
        deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))))⁻¹ =
      (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) := by
  have hℓ1 := sub_one_pos_of_one_add_sqrt_lt hℓ
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hD := sub_one_sq_sub_pos hℓ
  rw [deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ]
  field_simp

/-- For `ℓ > 1 + √y` and the outlier location `ψ = ℓ (1 + y / (ℓ - 1))`, the companion transform
`s` of `MP_y` satisfies `(ℓ² s'(ψ))⁻¹ = 1 - y / (ℓ - 1)²`; this is the limiting squared overlap of
the leading eigenvector of a spiked companion matrix with the spiked row. -/
theorem inv_sq_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one {ℓ : ℝ}
    (hℓ : 1 + √(y : ℝ) < ℓ) :
    (ℓ ^ 2 * deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))))⁻¹ =
      1 - y / (ℓ - 1) ^ 2 := by
  have hℓ1 := sub_one_pos_of_one_add_sqrt_lt hℓ
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hD := sub_one_sq_sub_pos hℓ
  rw [deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ]
  field_simp

/-- For `ℓ > 1 + √y` and the outlier location `ψ = ℓ (1 + y / (ℓ - 1))`, the limiting squared
overlap of the leading sample eigenvector with the spike is `ℓ` times `ψ⁻¹ / (ℓ² s'(ψ))`. The
second factor is the value at `ψ` of the function `x ↦ x⁻¹` over the derivative of the secular
function, as it appears in the limits of spectral projectors. -/
theorem mul_inv_div_sq_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one {ℓ : ℝ}
    (hℓ : 1 + √(y : ℝ) < ℓ) :
    ℓ * ((ℓ * (1 + y / (ℓ - 1)))⁻¹ /
        (ℓ ^ 2 * deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))))) =
      (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) := by
  have hℓ0 : ℓ ≠ 0 := by linarith [Real.sqrt_nonneg (y : ℝ)]
  rw [div_eq_mul_inv, inv_sq_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ, mul_inv,
    mul_assoc, mul_inv_cancel_left₀ hℓ0, mul_comm, ← div_eq_mul_inv]

/-! ### Rank-one perturbations with a Marchenko–Pastur isotropic resolvent

Let `H k` be Hermitian matrices whose largest eigenvalue tends to the upper edge `(1 + √y)²` of
`MP_y`, and whose isotropic resolvent `uᴴ (H k - x)⁻¹ u` in vectors `u = u k` tends to the companion
transform `s(x)` of `MP_y` at every real `x` above the edge. The largest eigenvalue of
`H k + ℓ u uᴴ`, `ℓ ≥ 0`, then tends to `ℓ (1 + y / (ℓ - 1))` if `ℓ > 1 + √y` and to the edge
otherwise. The squared overlap of its top unit eigenvectors with `u` tends to `1 - y / (ℓ - 1)²` if
`ℓ > 1 + √y`, and to `0` if `y > 0` and `0 < ℓ ≤ 1 + √y`. These are the Marchenko–Pastur cases of
the theorems of `TauCeti.Analysis.Matrix.Resolvent.Outlier`. -/

section Sequences

open Matrix Set

variable {𝕜 κ : Type*} [RCLike 𝕜] {l : Filter κ} {ι : κ → Type*} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)] {H : ∀ k, Matrix (ι k) (ι k) 𝕜} (hH : ∀ k, (H k).IsHermitian)
  {u : ∀ k, ι k → 𝕜} {ℓ : ℝ}

include hH in
/-- **The largest eigenvalue of a rank-one perturbation with a Marchenko–Pastur isotropic
resolvent.** Let `H k` be Hermitian matrices whose largest eigenvalue tends to the edge `(1 + √y)²`
of `MP_y`, and `u k` vectors such that `uᴴ (H k - x)⁻¹ u` tends to the companion transform `s(x)` of
`MP_y` at every real `x` above the edge. For `ℓ ≥ 0` the largest eigenvalue of `H k + ℓ u uᴴ` tends
to `ℓ (1 + y / (ℓ - 1))` if `ℓ > 1 + √y` and to the edge otherwise. -/
theorem tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur
    (hb : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) l (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hiso : ∀ x : ℝ, (1 + √(y : ℝ)) ^ 2 < x →
      Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
        (𝓝 ((marchenkoPasturCompanion y x : ℝ) : 𝕜)))
    (hℓ : 0 ≤ ℓ) (hB : ∀ k, (H k + (ℓ : 𝕜) • vecMulVec (u k) (star (u k))).IsHermitian) :
    Tendsto (fun k ↦ ⨆ j, (hB k).eigenvalues j) l
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) := by
  have hρ := y.one_add_sqrt_sq_le_marchenkoPasturSpikeLimit ℓ
  rw [← NNReal.marchenkoPasturSpikeLimit_def]
  exact tendsto_iSup_eigenvalues_add_smul_vecMulVec_of_tendsto_resolvent hH hb hiso hℓ hρ
    (fun x hx ↦ (one_add_mul_marchenkoPasturCompanion_neg_iff_lt_marchenkoPasturSpikeLimit hx).2)
    (fun x hx ↦ (one_add_mul_marchenkoPasturCompanion_pos_iff_marchenkoPasturSpikeLimit_lt
      (hρ.trans_lt hx)).2 hx)
    hB

include hH in
/-- **The overlap of an outlier eigenvector with a Marchenko–Pastur isotropic resolvent.** Under the
hypotheses of `TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur`, for
`ℓ > 1 + √y` and unit eigenvectors `e k` of `H k + ℓ u uᴴ` for its largest eigenvalue, the squared
overlap `‖uᴴ e k‖ ^ 2` tends to `1 - y / (ℓ - 1) ^ 2`. -/
theorem tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_lt
    (hb : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) l (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hiso : ∀ x : ℝ, (1 + √(y : ℝ)) ^ 2 < x →
      Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
        (𝓝 ((marchenkoPasturCompanion y x : ℝ) : 𝕜)))
    (hℓ : 1 + √(y : ℝ) < ℓ)
    (hB : ∀ k, (H k + (ℓ : 𝕜) • vecMulVec (u k) (star (u k))).IsHermitian) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l, (H k + (ℓ : 𝕜) • vecMulVec (u k) (star (u k))) *ᵥ e k =
      ((⨆ j, (hB k).eigenvalues j : ℝ) : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 (1 - y / (ℓ - 1) ^ 2)) := by
  have hℓ1 := sub_one_pos_of_one_add_sqrt_lt hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hD := sub_one_sq_sub_pos hℓ
  have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one hℓ
  have hd : deriv (marchenkoPasturCompanion y) (ℓ * (1 + y / (ℓ - 1))) ≠ 0 := by
    rw [deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ]
    positivity
  have hlim := tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur hH hb hiso hℓ0.le hB
  simp only [hℓ, ↓reduceIte] at hlim
  rw [← inv_sq_mul_deriv_marchenkoPasturCompanion_mul_one_add_div_sub_one hℓ]
  exact tendsto_norm_star_dotProduct_sq_of_tendsto_resolvent hH
    (μ := fun k ↦ ⨆ j, (hB k).eigenvalues j) (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup hb)
    ((eventually_gt_nhds hψ).mono hiso) hψ (differentiableAt_of_deriv_ne_zero hd).hasDerivAt hd
    hlim he he₁

include hH in
/-- **The overlap of a top eigenvector without outlier, with a Marchenko–Pastur isotropic
resolvent.** Under the hypotheses of
`TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur`, for `y > 0`,
`0 < ℓ ≤ 1 + √y` and unit eigenvectors `e k` of `H k + ℓ u uᴴ` for its largest eigenvalue, the
squared overlap `‖uᴴ e k‖ ^ 2` tends to `0`. -/
theorem tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_le (hy : 0 < y)
    (hb : Tendsto (fun k ↦ ⨆ j, (hH k).eigenvalues j) l (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hiso : ∀ x : ℝ, (1 + √(y : ℝ)) ^ 2 < x →
      Tendsto (fun k ↦ star (u k) ⬝ᵥ (H k - (x : 𝕜) • 1)⁻¹ *ᵥ u k) l
        (𝓝 ((marchenkoPasturCompanion y x : ℝ) : 𝕜)))
    (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 + √(y : ℝ))
    (hB : ∀ k, (H k + (ℓ : 𝕜) • vecMulVec (u k) (star (u k))).IsHermitian) {e : ∀ k, ι k → 𝕜}
    (he : ∀ᶠ k in l, (H k + (ℓ : 𝕜) • vecMulVec (u k) (star (u k))) *ᵥ e k =
      ((⨆ j, (hB k).eigenvalues j : ℝ) : 𝕜) • e k)
    (he₁ : ∀ᶠ k in l, star (e k) ⬝ᵥ e k = 1) :
    Tendsto (fun k ↦ ‖star (u k) ⬝ᵥ e k‖ ^ 2) l (𝓝 0) := by
  have hlim := tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur hH hb hiso hℓ0.le hB
  simp only [hℓ.not_gt, ↓reduceIte] at hlim
  exact tendsto_norm_star_dotProduct_sq_zero_of_tendsto_resolvent hH
    (μ := fun k ↦ ⨆ j, (hB k).eigenvalues j) hiso hℓ0.ne'
    (tendsto_deriv_marchenkoPasturCompanion_nhdsGT hy) hlim
    -- The top eigenvalue of the perturbed matrix is at least every eigenvalue of `H k`.
    (.of_forall fun k j ↦ ((hH k).eigenvalues_le_eigenvalues_add_smul_vecMulVec hℓ0.le (u k)
      (hB k) j).trans (le_ciSup (Finite.bddAbove_range _) j)) he he₁

end Sequences

end TauCeti.Probability
