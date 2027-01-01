/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.MeanSquare
import TauCeti.Analysis.Matrix.Cosecant
import TauCeti.Analysis.Matrix.Eigenvalues.WeightedSkewAdjoint
import TauCeti.Analysis.Normed.Group.AddCircle.Cosecant.Weighted
import TauCeti.Analysis.Normed.Group.AddCircle.Hilbert
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds

/-!
# The weighted cosecant and Hilbert inequalities, and the mean value theorem

For points `xᵢ` of the circle with positive spacings `δᵢ`, each at most the distance from `xᵢ`
to the other points, Montgomery and Vaughan's weighted cosecant inequality bounds the cosecant
form by `(3 / 2) ∑ |uᵢ|² / δᵢ`. Scaling the points into a short arc gives the weighted Hilbert
inequality on the real line with constant `3π / 2`. The weighted forms keep the individual
spacings, which is what the weighted large sieve needs at the unevenly spaced Farey fractions.
Applied to the two boundary forms in the mean-square expansion of a finite exponential sum, the
Hilbert inequality gives the Montgomery–Vaughan mean value theorem: over an interval of any
length, the integrated square differs from its diagonal by at most `3π ∑ |cᵢ|² / δᵢ`.

To bound the quadratic cosecant sum by a weighted coefficient norm, it suffices to
control the squared row norms at normalized solutions of the weighted imaginary
eigenvector equations; this is the extremal-vector step. At such a vector the squared row
norm has a diagonal part and a single mixed sum. Cauchy–Schwarz on the mixed sum, followed by
the fourth-power and mixed row estimates, gives a quadratic inequality for it; together with
the diagonal row estimate the squared rows sum to at most `9 / 4`.

## Main results

* `TauCeti.norm_sum_div_sin_le_of_weighted_row_bound`: the spectral reduction.
* `TauCeti.norm_sum_div_sin_le`: the weighted cosecant inequality with constant `3 / 2`, and
  `Finset.norm_sum_sum_div_sin_le`, its form for points indexed by a finite set.
* `TauCeti.norm_sum_div_sub_le`: the weighted Hilbert inequality with constant `3π / 2`.
* `TauCeti.abs_intervalIntegral_norm_sum_mul_exp_sq_sub_le`: the mean value theorem for finite
  exponential sums with arbitrary real frequencies.

## References

* H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) **8**
  (1974), 73–82, §3 and §4, and Corollary 2.
* E. Preissmann, *Sur une inégalité de Montgomery-Vaughan*, Enseign. Math. (2) **30** (1984),
  95–113, for the arrangement of the Cauchy–Schwarz step; see also W. Yangjit, *On the
  Montgomery–Vaughan weighted generalization of Hilbert's inequality*, arXiv:2203.14950,
  Proposition 3.1 and the proof of Theorem 1.2.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace TauCeti

/-- A bound for the weighted squared row sums on normalized, weighted imaginary eigenvectors
bounds the cosecant form on all vectors. The diagonal is zero by totalized division. No
separation assumption is needed for this reduction; one is used to prove the row bound. -/
theorem norm_sum_div_sin_le_of_weighted_row_bound {ι : Type*} [Fintype ι]
    {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) {B : ℝ}
    (hrow : ∀ (t : ℝ) (v : ι → ℂ), (∑ i, ‖v i‖ ^ 2 / δ i) = 1 →
      (∀ i, ∑ j, ((Real.sin (x i - x j))⁻¹ : ℝ) * v j = I * (↑(t / δ i) : ℂ) * v i) →
      ∑ i, δ i * ‖∑ j, ((Real.sin (x i - x j))⁻¹ : ℝ) * v j‖ ^ 2 ≤ B) (u : ι → ℂ) :
    ‖∑ i, ∑ j, u i * star (u j) / (Real.sin (x i - x j) : ℂ)‖ ≤
      Real.sqrt B * ∑ i, ‖u i‖ ^ 2 / δ i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  let A : Matrix ι ι ℂ := Matrix.of fun i j ↦ ((Real.sin (x i - x j))⁻¹ : ℝ)
  have hA : Aᴴ = -A := by
    ext i j
    rw [conjTranspose_apply, Matrix.neg_apply]
    simp only [A, of_apply, star_def, ← neg_sub (x i) (x j), Real.sin_neg,
      inv_neg, map_neg, ofReal_neg, conj_ofReal]
  obtain ⟨t, v, hv, heig, hbound⟩ :=
    A.exists_weighted_mulVec_extremizer_of_conjTranspose_eq_neg hA hδ
  have ht2 : t ^ 2 ≤ B := by
    have hrow' : ∑ i, δ i * ‖(A *ᵥ v) i‖ ^ 2 ≤ B := by
      simp only [A, mulVec, dotProduct, of_apply] at heig ⊢
      exact hrow t v hv heig
    calc
      t ^ 2 = t ^ 2 * ∑ i, ‖v i‖ ^ 2 / δ i := by rw [hv, mul_one]
      _ = ∑ i, δ i * ‖(A *ᵥ v) i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [heig, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [(hδ i).ne']
      _ ≤ B := hrow'
  have ht := Real.sqrt_le_sqrt ht2
  rw [Real.sqrt_sq_eq_abs] at ht
  calc
    _ = ‖star (star u) ⬝ᵥ (A *ᵥ star u)‖ := by
      rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
      simp only [Pi.star_apply, star_star, A, of_apply, ofReal_inv, div_eq_mul_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ ≤ |t| * ∑ i, ‖(star u) i‖ ^ 2 / δ i := hbound (star u)
    _ ≤ Real.sqrt B * ∑ i, ‖u i‖ ^ 2 / δ i := by
      simpa only [Pi.star_apply, norm_star] using
        mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg fun i _ ↦
          div_nonneg (sq_nonneg _) (hδ i).le : 0 ≤ ∑ i, ‖star u i‖ ^ 2 / δ i)

section WeightedCosecant

open scoped Real

variable {ι : Type*}

/-- Separated points have pairwise nonzero sines of their scaled differences. -/
private theorem sin_pi_mul_sub_ne_zero {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) {i j : ι} (hij : i ≠ j) :
    Real.sin (π * x i - π * x j) ≠ 0 := by
  rw [← mul_sub]
  refine sin_pi_mul_ne_zero_of_forall_ne_intCast fun n hx ↦ ?_
  have h0 : ‖((x i - x j : ℝ) : UnitAddCircle)‖ = 0 := by
    rw [hx, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero]
  linarith [hδ i, hsep i j hij]

/-- The polynomial core of `diag_add_two_mul_fourth_le`, in terms of `q = a cot a`: if
`q ≤ 1 - a² / 3` then `4 π² q + 32 a² q + (32 / 3) q³ ≤ (7 / 4) π⁴ - 8 π² - 32`. For `q ≥ 0`,
bound `q³` by `q` and then `q` by `1 - a² / 3`; the result is a quadratic in `a²`. -/
private theorem poly_diag_add_two_mul_fourth_le {a q : ℝ} (hq₁ : q ≤ 1 - a ^ 2 / 3) :
    4 * π ^ 2 * q + 32 * a ^ 2 * q + 32 / 3 * q ^ 3 ≤ 7 / 4 * (π ^ 2) ^ 2 - 8 * π ^ 2 - 32 := by
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  set P := π ^ 2
  have hP₁ : 9.869 < P := by nlinarith
  rcases lt_or_ge q 0 with hq₀ | hq₀
  · nlinarith [mul_nonneg (sq_nonneg a) (neg_nonneg.mpr hq₀.le), pow_two_nonneg q,
      mul_pos (neg_pos.mpr hq₀) (neg_pos.mpr hq₀)]
  have hq3 : q ^ 3 ≤ q := by
    have : q ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hq₀ hq₀]
  have h1 : 4 * P * q + 32 * a ^ 2 * q + 32 / 3 * q ^ 3 ≤
      (1 - a ^ 2 / 3) * (4 * P + 32 * a ^ 2 + 32 / 3) := by
    nlinarith [mul_le_mul_of_nonneg_left hq₁
      (by positivity : (0 : ℝ) ≤ 4 * P + 32 * a ^ 2 + 32 / 3)]
  nlinarith [sq_nonneg (a ^ 2 - 18 / 25)]

/-- The numerical inequality behind the constant `3 / 2`: with the cut radius `a = π δ / 2`,
the diagonal contribution `δ (2 / π) cot a` and twice the fourth-power contribution
`δ³ (2 / π) (cot a + cot³ a / 3)` leave room for the mixed term. -/
private theorem diag_add_two_mul_fourth_le {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) :
    δ * (2 / π * Real.cot (π * δ / 2)) +
        2 * δ ^ 3 * (2 / π * (Real.cot (π * δ / 2) + Real.cot (π * δ / 2) ^ 3 / 3)) ≤
      9 / 4 - 2 * ((1 + 8 / π ^ 2) / 2) ^ 2 := by
  set a := π * δ / 2 with ha_def
  have hπ := Real.pi_pos
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have ha : 0 < a := by positivity
  have ha₄ : a ≤ π / 4 := by nlinarith
  have hδa : δ = 2 * a / π := by field_simp; linarith
  set q := a * Real.cot a with hq_def
  have hq₁ : q ≤ 1 - a ^ 2 / 3 := Real.mul_cot_le_one_sub_sq_div_three
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hlhs : δ * (2 / π * Real.cot a) +
      2 * δ ^ 3 * (2 / π * (Real.cot a + Real.cot a ^ 3 / 3)) =
      (4 * π ^ 2 * q + 32 * a ^ 2 * q + 32 / 3 * q ^ 3) / π ^ 4 := by
    rw [hδa, hq_def]
    field_simp
    ring
  have hrhs : 9 / 4 - 2 * ((1 + 8 / π ^ 2) / 2) ^ 2 =
      (7 / 4 * π ^ 4 - 8 * π ^ 2 - 32) / π ^ 4 := by
    field_simp
    ring
  rw [hlhs, hrhs, div_le_div_iff_of_pos_right (by positivity),
    show π ^ 4 = (π ^ 2) ^ 2 by ring]
  exact poly_diag_add_two_mul_fourth_le hq₁

/-- The diagonal term of the weighted row sum, bounded by the sharp diagonal estimate
`sum_erase_div_sin_sq_le_cot` at each point. -/
private theorem sum_mul_sum_inv_sin_sq_mul_le [Fintype ι] {x δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i) (hδ₂ : ∀ i, δ i ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) (w : ι → ℝ) :
    ∑ r, δ r * ∑ i, (Real.sin (π * x r - π * x i))⁻¹ ^ 2 * w i ^ 2 ≤
      ∑ i, w i ^ 2 * (2 / π * Real.cot (π * δ i / 2)) := by
  classical
  have hrow (i : ι) : ∑ r, δ r * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * w i ^ 2) =
      w i ^ 2 * ∑ r ∈ Finset.univ.erase i, δ r / Real.sin (π * (x r - x i)) ^ 2 := by
    rw [Finset.sum_erase _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_sub, inv_pow, div_eq_mul_inv]
    ring
  calc
    _ = ∑ i, ∑ r, δ r * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * w i ^ 2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      simp only [hrow]
      gcongr with i
      exact sum_erase_div_sin_sq_le_cot (Finset.mem_univ i) (hδ i) (by linarith [hδ₂ i])
        fun j _ k _ hjk ↦ hsep j k hjk

private theorem inv_sin_pi_mul_sub_sq_eq (x : ι → ℝ) (a b : ι) :
    (Real.sin (π * x a - π * x b))⁻¹ ^ 2 = (Real.sin (π * (x b - x a)) ^ 2)⁻¹ := by
  rw [mul_sub, ← inv_pow, Real.inv_sin_sub_eq_neg_inv_sin_sub (π * x a), neg_sq]

/-- The diagonal terms of the expanded square: the fourth-power row sum. -/
private theorem sum_mul_inv_sin_sq_mul_self_le [Fintype ι] {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hδ₂ : ∀ i, δ i ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) (r : ι) :
    ∑ i, δ i * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * (Real.sin (π * x r - π * x i))⁻¹ ^ 2) ≤
      2 / π * (Real.cot (π * δ r / 2) + Real.cot (π * δ r / 2) ^ 3 / 3) := by
  classical
  have h4 := sum_erase_div_sin_pow_four_le (Finset.mem_univ r) (hδ r) (by linarith [hδ₂ r])
    fun j _ k _ hjk ↦ hsep j k hjk
  rw [Finset.sum_erase _ (by simp)] at h4
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) h4
  rw [inv_sin_pi_mul_sub_sq_eq, div_eq_mul_inv, ← mul_inv, ← pow_add]

/-- The off-diagonal terms of the expanded square: the mixed row sum, with the cotangents of
the cut radii bounded by their reciprocals. -/
private theorem sum_mul_inv_sin_sq_mul_inv_sin_sq_le [Fintype ι] {x δ : ι → ℝ}
    (hδ : ∀ i, 0 < δ i)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) {r m : ι} (hrm : r ≠ m) :
    ∑ i, δ i * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * (Real.sin (π * x m - π * x i))⁻¹ ^ 2) ≤
      4 / π ^ 2 * ((δ r)⁻¹ + (δ m)⁻¹) * (Real.sin (π * x r - π * x m))⁻¹ ^ 2 := by
  classical
  have hmix := sum_erase_erase_div_sin_sq_mul_sin_sq_le (Finset.mem_univ r) (Finset.mem_univ m)
    hrm (hδ r) (hδ m) fun j _ k _ hjk ↦ hsep j k hjk
  rw [Finset.sum_erase _ (by simp), Finset.sum_erase _ (by simp)] at hmix
  have hcot (j k : ι) (hjk : j ≠ k) :
      2 / π * Real.cot (π * δ j / 2) ≤ 4 / π ^ 2 * (δ j)⁻¹ := by
    have hd := le_half_of_forall_le_norm_unitAddCircle (Finset.mem_univ j)
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) fun j _ k _ h ↦ hsep j k h
    simpa only [mul_inv, div_eq_mul_inv, mul_assoc] using
      Real.two_div_pi_mul_cot_le (hδ j) (by linarith)
  rw [← mul_sub, inv_pow]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) (hmix.trans ?_)
  · rw [inv_sin_pi_mul_sub_sq_eq, inv_sin_pi_mul_sub_sq_eq, div_eq_mul_inv, mul_inv]
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [hcot r m hrm, hcot m r (Ne.symm hrm)]

/-- One term of the expanded square in the Cauchy–Schwarz step. On the diagonal it is bounded
by the fourth-power estimate and off the diagonal by the mixed estimate. -/
private theorem mul_sum_mul_inv_sin_sq_mul_inv_sin_sq_le [Fintype ι] [DecidableEq ι]
    {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hδ₂ : ∀ i, δ i ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (r m : ι) :
    δ r * w r * (δ m * w m) * ∑ i, δ i * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 *
        (Real.sin (π * x m - π * x i))⁻¹ ^ 2) ≤
      (if r = m then δ r ^ 2 * w r ^ 2 *
          (2 / π * (Real.cot (π * δ r / 2) + Real.cot (π * δ r / 2) ^ 3 / 3)) else 0) +
        4 / π ^ 2 * ((δ m + δ r) * ((Real.sin (π * x r - π * x m))⁻¹ ^ 2 * (w m * w r))) := by
  have hwr := hw r
  have hwm := hw m
  have hr := hδ r
  have hm := hδ m
  by_cases hrm : r = m
  · subst hrm
    simp only [↓reduceIte, sub_self, mul_zero, Real.sin_zero, _root_.inv_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    calc
      _ = δ r ^ 2 * w r ^ 2 * ∑ i, δ i * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 *
          (Real.sin (π * x r - π * x i))⁻¹ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact sum_mul_inv_sin_sq_mul_self_le hδ hδ₂ hsep r
  · simp only [hrm, ↓reduceIte, zero_add]
    calc
      _ ≤ δ r * w r * (δ m * w m) *
          (4 / π ^ 2 * ((δ r)⁻¹ + (δ m)⁻¹) * (Real.sin (π * x r - π * x m))⁻¹ ^ 2) := by
        gcongr
        exact sum_mul_inv_sin_sq_mul_inv_sin_sq_le hδ hsep hrm
      _ = _ := by field_simp

/-- The quadratic inequality for the mixed sum `U = ∑ᵣ ∑ᵢ δᵣ cᵣᵢ wᵢ wᵣ` with `∑ wᵢ² / δᵢ = 1`:
Cauchy–Schwarz on `U = ∑ᵢ wᵢ ∑ᵣ δᵣ cᵣᵢ wᵣ`, then the square expanded and bounded term by term,
gives `U² ≤ W + (8 / π²) U` with `W` the fourth-power diagonal. -/
private theorem sq_sum_sum_le [Fintype ι] {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hδ₂ : ∀ i, δ i ≤ 1 / 2)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∑ i, w i ^ 2 / δ i = 1) :
    (∑ r, ∑ i, δ r * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * (w i * w r))) ^ 2 ≤
      ∑ r, δ r ^ 2 * w r ^ 2 *
          (2 / π * (Real.cot (π * δ r / 2) + Real.cot (π * δ r / 2) ^ 3 / 3)) +
        8 / π ^ 2 * ∑ r, ∑ i, δ r * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * (w i * w r)) := by
  classical
  have hE := sum_sum_add_mul_inv_sin_sq_mul_eq (fun i ↦ π * x i) δ w
  set c : ι → ι → ℝ := fun r i ↦ (Real.sin (π * x r - π * x i))⁻¹ ^ 2
  set U := ∑ r, ∑ i, δ r * (c r i * (w i * w r))
  set F : ι → ℝ := fun r ↦ 2 / π * (Real.cot (π * δ r / 2) + Real.cot (π * δ r / 2) ^ 3 / 3)
  have hU : U = ∑ i, w i * ∑ r, δ r * c r i * w r := by
    calc
      U = ∑ i, ∑ r, δ r * (c r i * (w i * w r)) := Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hexp : ∑ i, δ i * (∑ r, δ r * c r i * w r) ^ 2 =
      ∑ r, ∑ m, δ r * w r * (δ m * w m) * ∑ i, δ i * (c r i * c m i) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hmix : ∑ r, ∑ m, 4 / π ^ 2 * ((δ m + δ r) * (c r m * (w m * w r))) =
      4 / π ^ 2 * (2 * U) := by
    rw [← hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  calc
    U ^ 2 ≤ ∑ i, δ i * (∑ r, δ r * c r i * w r) ^ 2 := by
      -- Cauchy–Schwarz with the weights `wᵢ² / δᵢ`, which sum to `1`.
      rw [hU]
      simpa only [hv, one_mul] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ ↦ div_nonneg (sq_nonneg (w i)) (hδ i).le)
        (fun i _ ↦ mul_nonneg (hδ i).le (sq_nonneg (∑ r, δ r * c r i * w r)))
        fun i _ ↦ le_of_eq (by field_simp [(hδ i).ne'])
    _ = ∑ r, ∑ m, δ r * w r * (δ m * w m) * ∑ i, δ i * (c r i * c m i) := hexp
    _ ≤ ∑ r, ∑ m, ((if r = m then δ r ^ 2 * w r ^ 2 * F r else 0) +
        4 / π ^ 2 * ((δ m + δ r) * (c r m * (w m * w r)))) :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun m _ ↦
        mul_sum_mul_inv_sin_sq_mul_inv_sin_sq_le hδ hδ₂ hsep hw r m
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hmix]
      ring

/-- The row bound for the weighted cosecant matrix at a normalized weighted imaginary
eigenvector: `∑ δᵣ |∑ᵢ csc (π (xᵣ - xᵢ)) vᵢ|² ≤ 9 / 4`. -/
private theorem sum_mul_norm_sum_inv_sin_mul_sq_le_nine_div_four [Fintype ι]
    {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) {t : ℝ} {v : ι → ℂ}
    (hv : ∑ i, ‖v i‖ ^ 2 / δ i = 1)
    (heig : ∀ i, ∑ j, ((Real.sin (π * x i - π * x j))⁻¹ : ℝ) * v j =
      I * (↑(t / δ i) : ℂ) * v i) :
    ∑ i, δ i * ‖∑ j, ((Real.sin (π * x i - π * x j))⁻¹ : ℝ) * v j‖ ^ 2 ≤ 9 / 4 := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have h0 (i : ι) : ∑ j, ((Real.sin (π * x i - π * x j))⁻¹ : ℝ) * v j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [Subsingleton.elim i j]
    simp only [h0, norm_zero]
    norm_num
  classical
  have hδ₂ (i : ι) : δ i ≤ 1 / 2 := by
    obtain ⟨k, hk⟩ := exists_ne i
    exact le_half_of_forall_le_norm_unitAddCircle (Finset.mem_univ i)
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) fun j _ k _ h ↦ hsep j k h
  have h₁ := sum_mul_norm_sum_inv_sin_mul_sq_le (x := fun i ↦ π * x i)
    (fun i j hij ↦ sin_pi_mul_sub_ne_zero hδ hsep hij) heig (fun r ↦ (hδ r).le)
  beta_reduce at h₁
  set w : ι → ℝ := fun i ↦ ‖v i‖
  rw [sum_sum_add_mul_inv_sin_sq_mul_eq (fun i ↦ π * x i) δ w] at h₁
  set U := ∑ r, ∑ i, δ r * ((Real.sin (π * x r - π * x i))⁻¹ ^ 2 * (w i * w r))
  set F : ι → ℝ := fun r ↦ 2 / π * (Real.cot (π * δ r / 2) + Real.cot (π * δ r / 2) ^ 3 / 3)
  set W := ∑ r, δ r ^ 2 * w r ^ 2 * F r
  have hU : U ≤ W + ((1 + 8 / π ^ 2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (U - (1 + 8 / π ^ 2) / 2),
      sq_sum_sum_le hδ hδ₂ hsep (fun i ↦ norm_nonneg (v i)) hv]
  have hD := sum_mul_sum_inv_sin_sq_mul_le hδ hδ₂ hsep w
  -- Collect the diagonal and fourth-power terms point by point.
  have hpt : ∑ i, w i ^ 2 * (2 / π * Real.cot (π * δ i / 2)) + 2 * W ≤
      9 / 4 - 2 * ((1 + 8 / π ^ 2) / 2) ^ 2 := by
    calc
      _ = ∑ i, w i ^ 2 / δ i * (δ i * (2 / π * Real.cot (π * δ i / 2)) + 2 * δ i ^ 3 * F i) := by
        simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [(hδ i).ne']
      _ ≤ ∑ i, w i ^ 2 / δ i * (9 / 4 - 2 * ((1 + 8 / π ^ 2) / 2) ^ 2) := by
        gcongr with i
        · exact div_nonneg (sq_nonneg _) (hδ i).le
        · exact diag_add_two_mul_fourth_le (hδ i) (hδ₂ i)
      _ = _ := by rw [← Finset.sum_mul, hv, one_mul]
  linarith

/-- **The weighted cosecant inequality** of Montgomery and Vaughan. Let `δ i > 0` be at most
the circular distance from `x i` to every other point. Then the cosecant form satisfies
`|∑ᵢ ∑ⱼ uᵢ conj(uⱼ) / sin (π (xᵢ - xⱼ))| ≤ (3 / 2) ∑ᵢ |uᵢ|² / δᵢ`. The diagonal terms are zero
by totalized division.

This is (1.3) of H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math.
Soc. (2) **8** (1974), 73–82. -/
theorem norm_sum_div_sin_le [Fintype ι] {x δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hsep : ∀ i j, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) (u : ι → ℂ) :
    ‖∑ i, ∑ j, u i * star (u j) / (Real.sin (π * (x i - x j)) : ℂ)‖ ≤
      3 / 2 * ∑ i, ‖u i‖ ^ 2 / δ i := by
  have h := norm_sum_div_sin_le_of_weighted_row_bound (x := fun i ↦ π * x i) hδ
    (fun t v hv heig ↦ sum_mul_norm_sum_inv_sin_mul_sq_le_nine_div_four hδ hsep hv heig) u
  have hsqrt : Real.sqrt (9 / 4) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simpa only [mul_sub, hsqrt] using h

/-- **The weighted Hilbert inequality** of Montgomery and Vaughan. Let `δ i > 0` be at most the
distance from `freq i` to every other frequency. Then
`|∑ᵢ ∑ⱼ uᵢ conj(uⱼ) / (freqᵢ - freqⱼ)| ≤ (3π / 2) ∑ᵢ |uᵢ|² / δᵢ`. Terms with equal frequencies,
in particular the diagonal terms, are zero by totalized division.

This is (1.7) of H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math.
Soc. (2) **8** (1974), 73–82, obtained from the cosecant form by scaling. -/
theorem norm_sum_div_sub_le [Fintype ι] {freq δ : ι → ℝ} (hδ : ∀ i, 0 < δ i)
    (hsep : ∀ i j, i ≠ j → δ i ≤ |freq i - freq j|) (u : ι → ℂ) :
    ‖∑ i, ∑ j, u i * star (u j) / (↑(freq i - freq j) : ℂ)‖ ≤
      3 * π / 2 * ∑ i, ‖u i‖ ^ 2 / δ i := by
  have h := norm_sum_div_sub_le_of_cosecant Finset.univ (C := 3 / 2) u
    (fun x δ _ hδ hsep ↦ norm_sum_div_sin_le (fun i ↦ hδ i (Finset.mem_univ i))
      (fun i j hij ↦ hsep i (Finset.mem_univ i) j (Finset.mem_univ j) hij) u)
    (fun i _ ↦ hδ i) (fun i _ j _ hij ↦ hsep i j hij)
  rwa [show π * (3 / 2) = 3 * π / 2 by ring] at h

/-- The weighted Hilbert inequality for coefficients and frequencies indexed by a finite set `s`,
with the diagonal terms omitted. -/
private theorem norm_sum_sum_erase_div_sub_le [DecidableEq ι] (s : Finset ι) {freq δ : ι → ℝ}
    (hδ : ∀ i ∈ s, 0 < δ i) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ |freq i - freq j|)
    (u : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s.erase i, u i * conj (u j) / ((freq i : ℂ) - (freq j : ℂ))‖ ≤
      3 * π / 2 * ∑ i ∈ s, ‖u i‖ ^ 2 / δ i := by
  have h := norm_sum_div_sub_le (ι := s) (freq := fun i ↦ freq i) (δ := fun i ↦ δ i)
    (fun i ↦ hδ i i.property)
    (fun i j hij ↦ hsep i i.property j j.property (Subtype.coe_ne_coe.mpr hij)) (fun i ↦ u i)
  rw [Finset.sum_coe_sort s (fun i ↦ ‖u i‖ ^ 2 / δ i)] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_erase _ (by simp), ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starRingEnd_apply, ofReal_sub]

/-- **The Montgomery–Vaughan mean value theorem** for finite exponential sums. Let `δ i > 0` be at
most the distance from `ν i` to every other frequency of `s`. Over any interval, the integrated
square of `∑ cᵢ exp (i νᵢ t)` differs from `(b - a) ∑ ‖cᵢ‖²` by at most `3π ∑ ‖cᵢ‖² / δᵢ`, a
bound independent of the length of the interval. The integral is oriented, so `b < a` is
allowed.

This is Corollary 2 of H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London
Math. Soc. (2) **8** (1974), 73–82, in the weighted form (1.9). -/
theorem abs_intervalIntegral_norm_sum_mul_exp_sq_sub_le (s : Finset ι) (c : ι → ℂ)
    {ν δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ |ν i - ν j|) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ i ∈ s, c i * exp (↑(ν i) * t * I)‖ ^ 2) -
        (b - a) * ∑ i ∈ s, ‖c i‖ ^ 2| ≤
      3 * π * ∑ i ∈ s, ‖c i‖ ^ 2 / δ i := by
  classical
  have hinj : Set.InjOn ν s := fun i hi j hj h ↦ by_contra fun hij ↦
    (hδ i hi).not_ge (by simpa [h] using hsep i hi j hj hij)
  -- The off-diagonal part of the square is the difference of two Hilbert forms, at `b` and at
  -- `a`, with unimodular phases on the coefficients; each is bounded by the Hilbert inequality.
  have hform (t : ℝ) : ‖∑ i ∈ s, ∑ j ∈ s.erase i,
      (c i * exp (↑(ν i) * t * I)) * conj (c j * exp (↑(ν j) * t * I)) /
        ((ν i : ℂ) - (ν j : ℂ))‖ ≤ 3 * π / 2 * ∑ i ∈ s, ‖c i‖ ^ 2 / δ i := by
    have hu (i : ι) : ‖c i * exp (↑(ν i) * t * I)‖ = ‖c i‖ := by
      rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one]
    simpa only [hu] using
      norm_sum_sum_erase_div_sub_le s hδ hsep fun i ↦ c i * exp (↑(ν i) * t * I)
  have h := ofReal_intervalIntegral_norm_sum_mul_exp_sq s c ν hinj a b
  dsimp only at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h]
  push_cast
  rw [add_sub_cancel_left, norm_div, norm_I, div_one]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hform b) (hform a)
    _ = _ := by ring

end WeightedCosecant

end TauCeti

namespace Finset

open scoped Real

variable {ι : Type*}

/-- **The weighted cosecant inequality** `TauCeti.norm_sum_div_sin_le` for points indexed by a
finite set `s`: if `δ i > 0` is at most the circular distance from `x i` to every other point of
`s`, then `|∑_{i, j ∈ s} uᵢ conj(uⱼ) / sin (π (xᵢ - xⱼ))| ≤ (3 / 2) ∑_{i ∈ s} |uᵢ|² / δᵢ`. -/
theorem norm_sum_sum_div_sin_le (s : Finset ι) {x δ : ι → ℝ} (hδ : ∀ i ∈ s, 0 < δ i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) (u : ι → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ s, u i * conj (u j) / (Real.sin (π * (x i - x j)) : ℂ)‖ ≤
      3 / 2 * ∑ i ∈ s, ‖u i‖ ^ 2 / δ i := by
  have h := TauCeti.norm_sum_div_sin_le (ι := s) (x := fun i ↦ x i) (δ := fun i ↦ δ i)
    (fun i ↦ hδ i i.property)
    (fun i j hij ↦ hsep i i.property j j.property (Subtype.coe_ne_coe.mpr hij)) (fun i ↦ u i)
  rw [sum_coe_sort s (fun i ↦ ‖u i‖ ^ 2 / δ i)] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [starRingEnd_apply]

end Finset
