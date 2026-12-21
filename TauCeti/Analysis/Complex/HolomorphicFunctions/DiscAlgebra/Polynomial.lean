/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial density in the disc algebra

Complex polynomials embed into the disc algebra `TauCeti.discAlgebra c R` via
`Polynomial.aeval (R := ℂ) (TauCeti.DiscAlgebra.coord c R)`, sending `p : ℂ[X]` to the
restriction of `p.eval` to `Metric.closedBall c R`.

We prove that the range of this embedding is dense in `TauCeti.discAlgebra c R` for every centre
`c : ℂ` and radius `R : ℝ`: dilating a disc-algebra element slightly inward by `0 < r < 1` yields
a function holomorphic on an open disc strictly containing `Metric.closedBall c R`, whose Taylor
partial sums around `c` converge uniformly on `Metric.closedBall c R`.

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

/-- A formal power series partial sum evaluated at `z - c` is the evaluation of a complex
polynomial. -/
private theorem exists_polynomial_eval_eq_partialSum (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (c : ℂ) (n : ℕ) :
    ∃ P : ℂ[X], ∀ z : ℂ, P.eval z = p.partialSum n (z - c) := by
  refine ⟨∑ k ∈ Finset.range n,
      Polynomial.C (p k fun _ => 1) * (Polynomial.X - Polynomial.C c) ^ k, fun z => ?_⟩
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, FormalMultilinearSeries.partialSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsmul : (fun _ : Fin k => z - c) = fun _ : Fin k => (z - c) • (1 : ℂ) := by
    ext; simp
  rw [hsmul, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Distance from `c` after radially scaling `z - c` by `0 ≤ r`. -/
private theorem dist_radialScale_center {r : ℝ} (hr : 0 ≤ r) (c z : ℂ) :
    dist (c + (r : ℂ) * (z - c)) c = r * ‖z - c‖ := by
  rw [dist_eq_norm]
  have hsub : c + (r : ℂ) * (z - c) - c = (r : ℂ) * (z - c) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

/-- For `0 < R`, any `f : discAlgebra c R` admits an inward radial dilation `g` holomorphic on
an open disc strictly containing `closedBall c R` and uniformly within `ε / 2` of `extend f`
on `closedBall c R`. -/
private theorem exists_radial_approx {c : ℂ} {R : ℝ} (hR : 0 < R) (f : discAlgebra c R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R₁ : NNReal) (g : ℂ → ℂ), 0 < R₁ ∧ R < (R₁ : ℝ) ∧ DiffContOnCl ℂ g (ball c R₁) ∧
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
  set R₁ : NNReal := ⟨R / r, div_nonneg hR.le hr_pos.le⟩
  have hR₁_coe : (R₁ : ℝ) = R / r := rfl
  refine ⟨R₁, fun z => extend f (c + (r : ℂ) * (z - c)),
    by exact_mod_cast div_pos hR hr_pos,
    by rw [hR₁_coe]; exact (lt_div_iff₀ hr_pos).mpr (by nlinarith), ?_, ?_⟩
  · -- Show the inward dilation is differentiable on `ball c R₁` and continuous on its closure.
    refine ⟨(differentiableOn_extend f).comp
      (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => c + (r : ℂ) * (z - c)) (ball c R₁))
      fun z hz => ?_,
      ((continuousOn_extend f).comp
        (by fun_prop : ContinuousOn (fun z : ℂ => c + (r : ℂ) * (z - c)) (closedBall c R₁))
        fun z hz => ?_).mono closure_ball_subset_closedBall⟩
    · rw [mem_ball, dist_radialScale_center hr_pos.le]
      have hmul : r * ‖z - c‖ < r * (R / r) :=
        mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_eq_norm, hR₁_coe] using hz) hr_pos
      rwa [mul_div_cancel₀ R hr_pos.ne'] at hmul
    · rw [mem_closedBall, dist_radialScale_center hr_pos.le]
      have hmul : r * ‖z - c‖ ≤ r * (R / r) :=
        mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm, hR₁_coe] using hz)
          hr_pos.le
      rwa [mul_div_cancel₀ R hr_pos.ne'] at hmul
  · -- Uniform closeness on `closedBall c R` from uniform continuity of `extend f`.
    intro z hz
    have hz_norm : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hrz_mem : c + (r : ℂ) * (z - c) ∈ closedBall c R := by
      rw [mem_closedBall, dist_radialScale_center hr_pos.le]
      nlinarith [norm_nonneg (z - c)]
    have hdist_lt : dist (c + (r : ℂ) * (z - c)) z < δ := by
      rw [dist_eq_norm]
      have hsub : c + (r : ℂ) * (z - c) - z = -((t : ℂ) * (z - c)) := by
        simp only [r, Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : t * ‖z - c‖ ≤ (δ / (2 * R)) * R := by gcongr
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
  · -- Combine inward radial dilation with uniform Taylor convergence on `closedBall c R`.
    obtain ⟨R₁, g, hR₁_pos, hR_lt_R₁, hg_diffCont, hg_close⟩ := exists_radial_approx hR f hε
    have hfps : HasFPowerSeriesOnBall g (cauchyPowerSeries g c R₁) c R₁ :=
      hg_diffCont.hasFPowerSeriesOnBall hR₁_pos
    set R' : NNReal := ⟨(R + (R₁ : ℝ)) / 2, by positivity⟩
    have hR'_coe : (R' : ℝ) = (R + (R₁ : ℝ)) / 2 := rfl
    have hR_lt_R' : R < (R' : ℝ) := by rw [hR'_coe]; linarith
    have hR'_lt_R₁ : (R' : ENNReal) < (R₁ : ENNReal) := by
      have hlt : (R' : ℝ) < (R₁ : ℝ) := by rw [hR'_coe]; linarith
      exact_mod_cast hlt
    obtain ⟨n, hn⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp (hfps.tendstoUniformlyOn' hR'_lt_R₁)
        (ε / 2) (half_pos hε)).exists
    obtain ⟨P, hP⟩ := exists_polynomial_eval_eq_partialSum (cauchyPowerSeries g c R₁) c n
    refine ⟨P, ?_⟩
    rw [dist_eq_norm, AddSubgroupClass.coe_norm, ContinuousMap.norm_lt_iff _ hε]
    intro z
    have h1 : dist (g (z : ℂ)) (P.eval (z : ℂ)) < ε / 2 := by
      rw [hP]
      exact hn (z : ℂ) (closedBall_subset_ball hR_lt_R' z.property)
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
