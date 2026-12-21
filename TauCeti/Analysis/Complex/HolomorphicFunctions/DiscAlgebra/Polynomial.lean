/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.PowerSeries.Approximation

/-!
# Polynomial density in the disc algebra

Complex polynomials map into the disc algebra `TauCeti.discAlgebra c R` via
`Polynomial.aeval (R := ℂ) (TauCeti.DiscAlgebra.coord c R)`, sending `p : ℂ[X]` to the
restriction of `p.eval` to `Metric.closedBall c R` (an embedding when `0 < R`, and
non-injective for `R ≤ 0`).

We prove that the range of this map is dense in `TauCeti.discAlgebra c R` for every centre
`c : ℂ` and radius `R : ℝ`: for `0 < R`, dilating a disc-algebra element slightly inward by
`0 < r < 1` yields a function holomorphic on an open disc strictly containing
`Metric.closedBall c R`, which is uniformly approximated by polynomials on
`Metric.closedBall c R` via `DifferentiableOn.exists_polynomial_norm_sub_lt`.

## Main statements

* `TauCeti.DiscAlgebra.extend_aeval_coord`: the zero extension of `Polynomial.aeval (coord c R) p`
  agrees with `p.eval` on `Metric.closedBall c R`.
* `TauCeti.DiscAlgebra.denseRange_aeval_coord`: polynomials are dense in `TauCeti.discAlgebra c R`.
-/

public section

namespace TauCeti.DiscAlgebra

open Complex Filter Metric Polynomial Set Topology

variable {c : ℂ} {R : ℝ}

/-- On `closedBall c R`, the zero extension of `Polynomial.aeval (coord c R) p` is `p.eval`. -/
@[simp]
theorem extend_aeval_coord (p : ℂ[X]) {z : ℂ} (hz : z ∈ closedBall c R) :
    extend (Polynomial.aeval (coord c R) p) z = p.eval z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, extend_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, extend_mul, extend_algebraMap, extend_pow, hz,
      Polynomial.eval_monomial]

/-- Evaluating `Polynomial.aeval (coord c R) p` at a point of `closedBall c R` gives `p.eval`. -/
@[simp]
theorem aeval_coord_apply (p : ℂ[X]) (z : closedBall c R) :
    (Polynomial.aeval (coord c R) p : C(closedBall c R, ℂ)) z = p.eval (z : ℂ) := by
  rw [← extend_apply, extend_aeval_coord p z.property]

/-- Pointwise bound `‖p.eval z‖ ≤ ‖Polynomial.aeval (coord c R) p‖` on `closedBall c R`. -/
theorem norm_eval_le_norm_aeval_coord (p : ℂ[X]) {z : ℂ} (hz : z ∈ closedBall c R) :
    ‖p.eval z‖ ≤ ‖Polynomial.aeval (coord c R) p‖ := by
  rw [← extend_aeval_coord p hz]
  exact norm_extend_apply_le _ z

/-- The disc-algebra norm of `Polynomial.aeval (coord c R) p` is the supremum of `‖p.eval z‖`
over `closedBall c R`. -/
theorem norm_aeval_coord_eq_sSup (p : ℂ[X]) :
    ‖Polynomial.aeval (coord c R) p‖ = sSup ((fun z => ‖p.eval z‖) '' closedBall c R) := by
  by_cases hR : 0 ≤ R
  · have hne : (closedBall c R).Nonempty := nonempty_closedBall.mpr hR
    have hbdd : BddAbove ((fun z => ‖p.eval z‖) '' closedBall c R) :=
      ((isCompact_closedBall c R).image p.continuous.norm).bddAbove
    have hnonneg : 0 ≤ sSup ((fun z => ‖p.eval z‖) '' closedBall c R) :=
      le_csSup_of_le hbdd ⟨c, mem_closedBall_self hR, rfl⟩ (norm_nonneg _)
    refine le_antisymm ?_ ?_
    · rw [AddSubgroupClass.coe_norm, ContinuousMap.norm_le _ hnonneg]
      intro z
      rw [aeval_coord_apply]
      exact le_csSup hbdd ⟨z, z.property, rfl⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact norm_eval_le_norm_aeval_coord p hz
  · have hempty : closedBall c R = ∅ := closedBall_eq_empty.mpr (not_le.mp hR)
    have h0 : Polynomial.aeval (R := ℂ) (coord c R) p = 0 :=
      DiscAlgebra.ext fun z hz => absurd (hempty ▸ hz) (Set.notMem_empty z)
    simp [h0, hempty]

/-- For `0 < R`, any `f : discAlgebra c R` admits an inward radial dilation `g` holomorphic on
an open disc strictly containing `closedBall c R` and uniformly within `ε / 2` of `extend f`
on `closedBall c R`. -/
private theorem exists_radial_approx {c : ℂ} {R : ℝ} (hR : 0 < R) (f : discAlgebra c R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R₁ : ℝ) (g : ℂ → ℂ), R < R₁ ∧ DifferentiableOn ℂ g (ball c R₁) ∧
      ∀ z ∈ closedBall c R, dist (g z) (extend f z) < ε / 2 := by
  have huc : UniformContinuousOn (extend f) (closedBall c R) :=
    (isCompact_closedBall c R).uniformContinuousOn_of_continuous (continuousOn_extend f)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  set t : ℝ := min (1 / 2) (δ / (2 * R))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_δ : t ≤ δ / (2 * R) := min_le_right _ _
  set r : ℝ := 1 - t
  have hr_pos : 0 < r := by linarith
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have ht_norm : ‖1 - (r : ℂ)‖ = t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    ring
  refine ⟨R / r, fun z => extend f (AffineMap.homothety c (r : ℂ) z),
    (lt_div_iff₀ hr_pos).mpr (by nlinarith), ?_, ?_⟩
  · -- Show the inward dilation is differentiable on `ball c (R / r)`.
    refine (differentiableOn_extend f).comp
      (by simp only [AffineMap.coe_homothety, vsub_eq_sub, vadd_eq_add]; fun_prop :
        DifferentiableOn ℂ (AffineMap.homothety c (r : ℂ)) (ball c (R / r)))
      fun z hz => ?_
    rw [mem_ball, dist_homothety_center, hr_norm, dist_comm]
    have hmul : r * dist z c < r * (R / r) := mul_lt_mul_of_pos_left (mem_ball.mp hz) hr_pos
    rwa [mul_div_cancel₀ R hr_pos.ne'] at hmul
  · -- Uniform closeness on `closedBall c R` from uniform continuity of `extend f`.
    intro z hz
    have hz_dist : dist z c ≤ R := mem_closedBall.mp hz
    have hrz_mem : AffineMap.homothety c (r : ℂ) z ∈ closedBall c R := by
      rw [mem_closedBall, dist_homothety_center, hr_norm, dist_comm]
      nlinarith [dist_nonneg (x := z) (y := c)]
    have hdist_lt : dist (AffineMap.homothety c (r : ℂ) z) z < δ := by
      rw [dist_homothety_self, ht_norm, dist_comm]
      have h1 : t * dist z c ≤ (δ / (2 * R)) * R := by gcongr
      have h2 : (δ / (2 * R)) * R = δ / 2 := by field_simp
      linarith
    exact hδ_bound _ hrz_mem z hz hdist_lt

/-- Complex polynomials are dense in the disc algebra `TauCeti.discAlgebra c R` for every centre
`c : ℂ` and radius `R : ℝ`. -/
theorem denseRange_aeval_coord (c : ℂ) (R : ℝ) :
    DenseRange (Polynomial.aeval (R := ℂ) (coord c R)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · refine ⟨0, ?_⟩
    have hEq : Polynomial.aeval (R := ℂ) (coord c R) 0 = f :=
      DiscAlgebra.ext fun z hz => absurd hz (by simp [hR])
    simpa [hEq] using hε
  · refine ⟨Polynomial.C (extend f c), ?_⟩
    have hEq : Polynomial.aeval (coord c 0) (Polynomial.C (extend f c)) = f := by
      refine DiscAlgebra.ext fun z hz => ?_
      have hzc : z = c := by simpa [closedBall_zero] using hz
      subst hzc; simp
    simpa [hEq] using hε
  · -- Combine inward radial dilation with uniform polynomial approximation on `closedBall c R`.
    obtain ⟨R₁, g, hR_lt_R₁, hg_diff, hg_close⟩ := exists_radial_approx hR f hε
    obtain ⟨P, hP⟩ := hg_diff.exists_polynomial_norm_sub_lt hR_lt_R₁ (half_pos hε)
    refine ⟨P, ?_⟩
    rw [dist_eq_norm, AddSubgroupClass.coe_norm, ContinuousMap.norm_lt_iff _ hε]
    intro z
    have h1 : dist (g (z : ℂ)) (P.eval (z : ℂ)) < ε / 2 := by
      rw [dist_eq_norm]
      exact hP (z : ℂ) z.property
    have h2 : dist (g (z : ℂ)) (extend f (z : ℂ)) < ε / 2 := hg_close (z : ℂ) z.property
    have h3 : ‖((f - Polynomial.aeval (R := ℂ) (coord c R) P : discAlgebra c R) :
        C(closedBall c R, ℂ)) z‖ = dist (extend f (z : ℂ)) (P.eval (z : ℂ)) := by
      simp [dist_eq_norm, extend_apply]
    rw [h3]
    calc dist (extend f (z : ℂ)) (P.eval (z : ℂ))
        ≤ dist (extend f (z : ℂ)) (g (z : ℂ)) + dist (g (z : ℂ)) (P.eval (z : ℂ)) :=
          dist_triangle _ _ _
      _ = dist (g (z : ℂ)) (extend f (z : ℂ)) + dist (g (z : ℂ)) (P.eval (z : ℂ)) := by
          rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

end TauCeti.DiscAlgebra
