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
A geometric bound on coefficient norms also gives a comparison of convergence radii, even when
the two series are defined over different normed fields.
-/

public section

section PartialSum

variable {𝕜 E F G : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousConstSMul 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousConstSMul 𝕜 F] [AddCommMonoid G] [Module 𝕜 G]
  [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul 𝕜 G]

/-- A partial sum of the composed series is the image of the original partial sum. -/
@[simp]
theorem ContinuousLinearMap.compFormalMultilinearSeries_partialSum (f : F →L[𝕜] G)
    (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) (x : E) :
    (f.compFormalMultilinearSeries p).partialSum n x = f (p.partialSum n x) := by
  simp [FormalMultilinearSeries.partialSum]

/-- The partial sum of length `0` is `0`. -/
@[simp]
theorem FormalMultilinearSeries.partialSum_zero (p : FormalMultilinearSeries 𝕜 E F) (x : E) :
    p.partialSum 0 x = 0 :=
  Finset.sum_range_zero _

/-- The partial sum of length `n + 1` is the partial sum of length `n` plus the `n`-th term. -/
theorem FormalMultilinearSeries.partialSum_succ (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ)
    (x : E) : p.partialSum (n + 1) x = p.partialSum n x + p n fun _ ↦ x :=
  Finset.sum_range_succ _ _

/-- Every partial sum of positive length evaluated at `0` equals the constant term
`p 0 fun _ ↦ 0`. -/
@[simp]
theorem FormalMultilinearSeries.partialSum_apply_zero_of_pos (p : FormalMultilinearSeries 𝕜 E F)
    {n : ℕ} (hn : 0 < n) : p.partialSum n 0 = p 0 fun _ ↦ 0 := by
  rw [FormalMultilinearSeries.partialSum, Finset.sum_eq_single 0]
  · exact fun k _ hk ↦ (p k).map_coord_zero ⟨0, Nat.pos_of_ne_zero hk⟩ rfl
  · exact fun h0 ↦ absurd (Finset.mem_range.2 hn) h0

end PartialSum

namespace FormalMultilinearSeries

open scoped NNReal ENNReal

variable {𝕜 𝕜' E E' F F' : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜' F']

/-- If the coefficient norms of `q` are bounded by those of `p` times `c ^ n`, every radius
whose product with `c` lies below the radius of `p` is a lower bound for the radius of `q`.
The series may have different scalar fields and different source and target spaces. -/
theorem le_radius_of_norm_le_mul_pow {p : FormalMultilinearSeries 𝕜 E F}
    {q : FormalMultilinearSeries 𝕜' E' F'} {c r : ℝ≥0}
    (h : ∀ n, ‖q n‖ ≤ (c : ℝ) ^ n * ‖p n‖)
    (hr : ((c * r : ℝ≥0) : ℝ≥0∞) < p.radius) : (r : ℝ≥0∞) ≤ q.radius := by
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  refine le_radius_of_bound _ C fun n ↦ ?_
  calc
    ‖q n‖ * (r : ℝ) ^ n ≤ (c : ℝ) ^ n * ‖p n‖ * (r : ℝ) ^ n := by gcongr; exact h n
    _ = ‖p n‖ * ((c * r : ℝ≥0) : ℝ) ^ n := by push_cast; ring
    _ ≤ C := hC n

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

end TauCeti
