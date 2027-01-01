/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Bounds and partial sums of formal multilinear series

Taking partial sums of a formal multilinear series commutes with continuous linear maps.
This allows coefficientwise linear operations to pass through finite approximations.
The empty partial sum vanishes, each partial sum extends the previous one by a single term, and
every partial sum of positive length evaluated at `0` equals the constant term `p 0 fun _ ↦ 0`.
An asymptotic geometric bound `‖q n‖ = O(c ^ n * ‖p n‖)` on coefficient norms yields the direct
convergence-radius comparison `p.radius / c ≤ q.radius`, even when the two series are defined
over different normed fields.

Bounds of binomial form `‖p n‖ * t ^ n ≤ B * C(n + m, m)` for every smaller nonnegative
radius `t < r` give convergence radius at least `r`
(`FormalMultilinearSeries.le_radius_of_forall_mul_choose_bound`). The constants may depend on
`t`, and the criterion applies to general normed source and target spaces.

For a series `∑ zⁿ • aₙ` in one variable, convergence at a point `z` bounds the radius below by
`‖z‖` (`TauCeti.le_radius_mkPiRingSeries_of_summable_at`). Convergence of the terms already
suffices (`TauCeti.le_radius_mkPiRingSeries_of_tendsto`). Over a densely normed field,
convergence on a punctured disc about `0` bounds it below by the radius of the disc
(`TauCeti.le_radius_mkPiRingSeries_of_summable`).
-/

public section

section PartialSum

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousConstSMul 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]

namespace FormalMultilinearSeries

/-- The partial sum of length `0` is `0`. -/
@[simp]
theorem partialSum_zero (p : FormalMultilinearSeries 𝕜 E F) (x : E) :
    p.partialSum 0 x = 0 :=
  Finset.sum_range_zero _

/-- The partial sum of length `n + 1` is the partial sum of length `n` plus the `n`-th term. -/
theorem partialSum_succ (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) (x : E) :
    p.partialSum (n + 1) x = p.partialSum n x + p n fun _ ↦ x :=
  Finset.sum_range_succ _ _

/-- Every partial sum of positive length evaluated at `0` equals the constant term
`p 0 fun _ ↦ 0`. -/
@[simp]
theorem partialSum_apply_zero_of_pos (p : FormalMultilinearSeries 𝕜 E F)
    {n : ℕ} (hn : 0 < n) : p.partialSum n 0 = p 0 fun _ ↦ 0 := by
  rw [partialSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hn)]
  exact fun k _ hk ↦ (p k).map_coord_zero ⟨0, Nat.pos_of_ne_zero hk⟩ rfl

end FormalMultilinearSeries

/-- A partial sum of the composed series is the image of the original partial sum. -/
@[simp]
theorem ContinuousLinearMap.compFormalMultilinearSeries_partialSum {G : Type*} [AddCommMonoid G]
    [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul 𝕜 G]
    (f : F →L[𝕜] G) (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) (x : E) :
    (f.compFormalMultilinearSeries p).partialSum n x = f (p.partialSum n x) := by
  simp [FormalMultilinearSeries.partialSum]

end PartialSum

namespace FormalMultilinearSeries

open Filter
open scoped NNReal ENNReal

variable {𝕜 𝕜' E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜' F']

/-- If for every nonnegative `t < r` there are constants `B` and `m` such that
`‖p n‖ * t ^ n ≤ B * C(n + m, m)` for all `n`, then the formal multilinear series `p` has
convergence radius at least `r`. The constants may depend on `t`. -/
theorem le_radius_of_forall_mul_choose_bound
    (p : FormalMultilinearSeries 𝕜 E F) {r : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < r →
      ∃ B : ℝ, ∃ m : ℕ, ∀ n, ‖p n‖ * (t : ℝ) ^ n ≤ B * ((n + m).choose m : ℝ)) :
    r ≤ p.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun R hRr ↦ ?_
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  obtain ⟨t, hRt_coe, htr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hRr
  have hRt : (R : ℝ) < t := ENNReal.coe_lt_coe.mp hRt_coe
  have hR : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)
  have ht : (0 : ℝ) < t := hR.trans hRt
  obtain ⟨B, m, hbound⟩ := h t htr
  set q : ℝ := R / t
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one ht).mpr hRt
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one m hq1).mul_left B)
  rw [show (R : ℝ) = t * q from (mul_div_cancel₀ _ ht.ne').symm, mul_pow,
    ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

/-- If `‖q n‖ = O(c ^ n * ‖p n‖)` as `n → ∞`, then the convergence radius of `q` is at least
`p.radius / c`. The series may have different scalar fields and different source and target
spaces. -/
theorem div_le_radius_of_isBigO {p : FormalMultilinearSeries 𝕜 E F}
    {q : FormalMultilinearSeries 𝕜' E' F'} {c : ℝ≥0}
    (h : (fun n ↦ ‖q n‖) =O[atTop] fun n ↦ (c : ℝ) ^ n * ‖p n‖) :
    p.radius / c ≤ q.radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hcr : ((c * r : ℝ≥0) : ℝ≥0∞) < p.radius := by
    rw [ENNReal.coe_mul]
    exact ENNReal.mul_lt_of_lt_div' hr
  refine q.le_radius_of_isBigO ?_
  refine (h.mul (Asymptotics.isBigO_refl (fun n ↦ (r : ℝ) ^ n) atTop)).trans ?_
  refine (p.isLittleO_one_of_lt_radius hcr).isBigO.congr_left fun n ↦ ?_
  simp only [NNReal.coe_mul, mul_pow]
  ac_rfl

end FormalMultilinearSeries

namespace TauCeti

open scoped ENNReal

/-- A bound on the weighted coefficient norms at a nonnegative real radius gives a lower
bound on the convergence radius of the associated one-variable series. -/
theorem le_radius_mkPiRingSeries_of_bound {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] (c : ℕ → A) {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ n : ℕ, ‖c n‖ * r ^ n ≤ M) :
    ENNReal.ofReal r ≤ (mkPiRingSeries 𝕜 c).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr]
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  simpa only [NNReal.coe_mk, norm_mkPiRingSeries] using h

open Filter in
open scoped Topology in
/-- If the terms of a one-variable series with vector coefficients converge at `z`, then
`‖z‖ₑ` is at most its radius of convergence. -/
theorem le_radius_mkPiRingSeries_of_tendsto {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] {a : ℕ → A} {z : 𝕜} {l : A}
    (h : Tendsto (fun n ↦ z ^ n • a n) atTop (𝓝 l)) : ‖z‖ₑ ≤ (mkPiRingSeries 𝕜 a).radius := by
  apply (mkPiRingSeries 𝕜 a).le_radius_of_tendsto (l := ‖l‖)
  simpa only [norm_mkPiRingSeries, coe_nnNorm, norm_smul, norm_pow, mul_comm] using h.norm

/-- **Convergence at a point bounds the radius below.** If the one-variable series `∑ zⁿ • aₙ`
converges at `z`, then `‖z‖₊` is at most its radius of convergence. -/
theorem le_radius_mkPiRingSeries_of_summable_at {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] {a : ℕ → A} {z : 𝕜}
    (h : Summable fun n ↦ z ^ n • a n) : (‖z‖₊ : ℝ≥0∞) ≤ (mkPiRingSeries 𝕜 a).radius :=
  le_radius_mkPiRingSeries_of_tendsto h.tendsto_atTop_zero

/-- **Convergence on a punctured disc bounds the radius.** Over a densely normed field, a
one-variable series `∑ zⁿ • aₙ` that converges at every nonzero point of a disc about the origin has
radius of convergence at least the radius of that disc. -/
theorem le_radius_mkPiRingSeries_of_summable {𝕜 A : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] (a : ℕ → A) {r : ℝ≥0∞}
    (h : ∀ z : 𝕜, z ≠ 0 → ‖z‖ₑ < r → Summable fun n ↦ z ^ n • a n) :
    r ≤ (mkPiRingSeries 𝕜 a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  obtain ⟨u, htu, hur⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  obtain ⟨z, htz, hzu⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 (ENNReal.coe_lt_coe.mp htu)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at htz
  exact (ENNReal.coe_le_coe.mpr htz.le).trans
    (le_radius_mkPiRingSeries_of_summable_at (h z hz0 ((eNorm_lt_coe.mpr hzu).trans hur)))

end TauCeti
