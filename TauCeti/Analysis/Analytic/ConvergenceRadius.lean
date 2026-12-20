/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries

/-! # Bounds and partial sums of formal multilinear series

Taking partial sums of a formal multilinear series commutes with continuous linear maps.
This allows coefficientwise linear operations to pass through finite approximations.
The empty partial sum vanishes, each partial sum extends the previous one by a single term, and
every partial sum of positive length evaluated at `0` equals the constant term `p 0 fun _ ↦ 0`.
An asymptotic geometric bound `‖q n‖ = O(c ^ n * ‖p n‖)` on coefficient norms yields the direct
convergence-radius comparison `p.radius / c ≤ q.radius`, even when the two series are defined
over different normed fields.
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

/-- Over a densely normed field, convergence of a vector-valued power series throughout
a punctured ball about zero bounds its radius of convergence from below. -/
theorem le_radius_mkPiRingSeries_of_summable {𝕜 E : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) {r : ℝ≥0∞}
    (h : ∀ z : 𝕜, z ≠ 0 → ‖z‖ₑ < r → Summable fun n : ℕ ↦ z ^ n • a n) :
    r ≤ (mkPiRingSeries 𝕜 a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  obtain ⟨u, htu, hur⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  obtain ⟨z, htz, hzu⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 (ENNReal.coe_lt_coe.mp htu)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at htz
  have hsum := h z hz0 ((eNorm_lt_coe.mpr hzu).trans hur)
  refine (ENNReal.coe_le_coe.mpr htz.le).trans
    ((mkPiRingSeries 𝕜 a).le_radius_of_tendsto (l := 0) ?_)
  simpa only [norm_mkPiRingSeries, coe_nnNorm, norm_smul, norm_pow, mul_comm, norm_zero] using
    hsum.tendsto_atTop_zero.norm

end TauCeti
