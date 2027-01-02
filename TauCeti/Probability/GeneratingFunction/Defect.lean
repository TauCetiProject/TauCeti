/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GeneratingFunction
/-!
# The generating-function defect
For `D u = f (1 - u) - (1 - u)` with `f = pgf id ν`, this module gives its defining equation,
endpoints, continuity and convexity, and for a probability offspring law the monotonicity of
`D u / u` on `(0, 1]`. It also records the algebraic recurrence
`s (j + 1) = s j - D (s j)` for `s j = 1 - f^[j] 0`, which for a probability offspring law is the
recurrence of the survival probabilities `1 - f^[j] 0`. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
/-- The defect `D u = f (1 - u) - (1 - u)` of the offspring generating function `f = pgf id ν`. -/
def pgfDefect (ν : Measure ℕ) (u : ℝ) : ℝ := pgf id ν (1 - u) - (1 - u)
/-- The defining equation of the generating-function defect. -/
theorem pgfDefect_def (ν : Measure ℕ) (u : ℝ) : pgfDefect ν u = pgf id ν (1 - u) - (1 - u) := (rfl)
/-- The defect at the reflected argument `1 - s` is `f s - s`. -/
@[simp]
theorem pgfDefect_one_sub (ν : Measure ℕ) (s : ℝ) : pgfDefect ν (1 - s) = pgf id ν s - s := by
  simp [pgfDefect_def]
/-- The defect of a probability offspring law vanishes at `u = 0`. -/
@[simp]
theorem pgfDefect_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] : pgfDefect ν 0 = 0 := by
  simp [pgfDefect]
/-- The defect of any measure `ν` on `ℕ` at `u = 1` is its real mass `ν.real {0}` at `0`. -/
@[simp]
theorem pgfDefect_one (ν : Measure ℕ) : pgfDefect ν 1 = ν.real {0} := by simp [pgfDefect, pgf_zero]
/-- The defect vanishes identically for a probability measure with `ν {1} = 1`. -/
theorem pgfDefect_eq_zero_of_measure_singleton_eq_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h1 : ν {1} = 1) (u : ℝ) : pgfDefect ν u = 0 := by
  rw [pgfDefect_def, pgf_apply_eq_self_of_measure_singleton_eq_one h1]; simp
/-- The defect is continuous on `[0, 1]` for a finite offspring measure. -/
theorem continuousOn_pgfDefect (ν : Measure ℕ) [IsFiniteMeasure ν] :
    ContinuousOn (pgfDefect ν) (Icc (0 : ℝ) 1) := by
  have hcomp : ContinuousOn (fun u : ℝ => 1 - u) (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro u hu; constructor <;> linarith [hu.1, hu.2]
  exact ((continuousOn_pgf ν).comp hcomp hmaps).sub hcomp
/-- The defect is convex on `[0, 1]` for a finite offspring measure. -/
theorem convexOn_pgfDefect (ν : Measure ℕ) [IsFiniteMeasure ν] :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (pgfDefect ν) := by
  let g : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ
  have hg : ∀ u : ℝ, g u = 1 - u := by
    intro u; simp [g, AffineMap.const_apply, AffineMap.id_apply]
  have hpre : g ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext u
    simp only [mem_preimage, hg, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hcomp : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun u : ℝ => pgf id ν (1 - u)) := by
    have h := (convexOn_pgf ν).comp_affineMap (g := g)
    have hfun : (pgf id ν) ∘ g = fun u : ℝ => pgf id ν (1 - u) := by
      funext u; rw [Function.comp_apply, hg]
    rw [hfun] at h; rw [hpre] at h; exact h
  have hlin : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u : ℝ => 1 - u) :=
    ConcaveOn.sub (concaveOn_const (c := (1 : ℝ)) (convex_Icc 0 1)) (convexOn_id (convex_Icc 0 1))
  have h := hcomp.sub hlin
  have hfun : ((fun u : ℝ => pgf id ν (1 - u)) - fun u : ℝ => 1 - u) = ν.pgfDefect := by
    funext u
    rw [Pi.sub_apply, pgfDefect_def]
  rwa [hfun] at h
/-- For a probability offspring law, `D u / u` is nondecreasing on `(0, 1]`. -/
theorem monotoneOn_pgfDefect_div (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MonotoneOn (fun u : ℝ => ν.pgfDefect u / u) (Ioc (0 : ℝ) 1) := by
  intro u hu v hv huv; have hu0 : 0 < u := hu.1
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv; rcases eq_or_lt_of_le huv with hEq | hlt
  · subst hEq; exact le_rfl
  · have hsec := (ν.convexOn_pgfDefect).secant_mono
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ⟨hu0.le, hu.2⟩ ⟨hv0.le, hv.2⟩ hu0.ne' hv0.ne'
      hlt.le
    simpa only [MeasureTheory.Measure.pgfDefect_zero, sub_zero] using hsec
/-- For a probability offspring law, `1 ≤ c` and `0 < u` with `c * u ≤ 1`, the defect is
superhomogeneous: `c * D u ≤ D (c * u)`. -/
theorem mul_pgfDefect_le (ν : Measure ℕ) [IsProbabilityMeasure ν] {c u : ℝ}
    (hc : 1 ≤ c) (hu : 0 < u) (hcu : c * u ≤ 1) : c * ν.pgfDefect u ≤ ν.pgfDefect (c * u) := by
  have hcu_pos : 0 < c * u := mul_pos (lt_of_lt_of_le one_pos hc) hu
  have huc : u ≤ c * u := by simpa using mul_le_mul_of_nonneg_right hc hu.le
  have hmono := ν.monotoneOn_pgfDefect_div ⟨hu, huc.trans hcu⟩ ⟨hcu_pos, hcu⟩ huc
  have hcross := (div_le_div_iff₀ hu hcu_pos).1 hmono
  have h' : (c * ν.pgfDefect u) * u ≤ ν.pgfDefect (c * u) * u := by
    calc (c * ν.pgfDefect u) * u = ν.pgfDefect u * (c * u) := by ring
      _ ≤ ν.pgfDefect (c * u) * u := hcross
  exact le_of_mul_le_mul_right h' hu
/-- For any measure `ν` on `ℕ`, with `f = pgf id ν`, `D = ν.pgfDefect` and
`s j = 1 - f^[j] 0`, the algebraic recurrence `s (j + 1) = s j - D (s j)` holds. For a probability
offspring law, `s j` is the survival probability at generation `j`. -/
theorem one_sub_iterate_pgf_zero_succ (ν : Measure ℕ) (j : ℕ) : 1 - (pgf id ν)^[j + 1] 0 =
      (1 - (pgf id ν)^[j] 0) - ν.pgfDefect (1 - (pgf id ν)^[j] 0) := by
  rw [Function.iterate_succ_apply', pgfDefect_one_sub]; ring
end MeasureTheory.Measure
