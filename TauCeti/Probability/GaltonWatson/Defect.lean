/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.CriticalPGF
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Analysis.SpecialFunctions.Exp.LaplaceKernel
public import TauCeti.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-!
# The generating-function defect

For a measure `ν` on `ℕ` with generating function `f = pgf id ν`, the generating-function defect
at `1 - u` is `D u = f (1 - u) - (1 - u)`. This module establishes the elementary defect API:
continuity, convexity, monotonicity under `ν.offspringMean ≤ 1`, strict positivity away from the
point mass at `1`, the exact Laplace representation, the monotonicity of `D u / u`, and the
recurrence satisfied by the iterates of `f` at `0`.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace MeasureTheory.Measure
/-- The defect `D u = f (1 - u) - (1 - u)` of the offspring generating function `f = pgf id ν`
at `1 - u`. -/
def pgfDefect (ν : Measure ℕ) (u : ℝ) : ℝ :=
  pgf id ν (1 - u) - (1 - u)
/-- The defining equation of the generating-function defect. -/
theorem pgfDefect_def (ν : Measure ℕ) (u : ℝ) :
    pgfDefect ν u = pgf id ν (1 - u) - (1 - u) := (rfl)
/-- The defect of a probability offspring law vanishes at `u = 0`. -/
@[simp]
theorem pgfDefect_zero (ν : Measure ℕ) [IsProbabilityMeasure ν] : pgfDefect ν 0 = 0 := by
  simp [pgfDefect]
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
    intro u
    simp [g, AffineMap.const, AffineMap.id]
  have hpre : g ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext u
    simp only [mem_preimage, hg, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hcomp : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun u : ℝ => pgf id ν (1 - u)) := by
    have h := (convexOn_pgf ν).comp_affineMap (g := g)
    have hfun : (pgf id ν) ∘ g = fun u : ℝ => pgf id ν (1 - u) := by
      funext u; rw [Function.comp_apply, hg]
    rw [hfun] at h
    rw [hpre] at h
    exact h
  have hlin : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u : ℝ => 1 - u) :=
    ConcaveOn.sub (concaveOn_const (c := (1 : ℝ)) (convex_Icc 0 1))
      (convexOn_id (convex_Icc 0 1))
  have h := hcomp.sub hlin
  have hfun : ((fun u : ℝ => pgf id ν (1 - u)) - fun u : ℝ => 1 - u) = ν.pgfDefect := by
    funext u
    rw [Pi.sub_apply, pgfDefect_def]
  rwa [hfun] at h
/-- For an offspring law of mean at most one, the generating function lies above the identity on
`[-1, 1]`. -/
private theorem self_le_pgf_of_offspringMean_le_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : s ≤ pgf id ν s := by
  have hlt : ν.offspringMean < ∞ := lt_of_le_of_lt hmean ENNReal.one_lt_top
  have hk : Integrable (fun k : ℕ => (k : ℝ)) ν := Measure.offspringMean_lt_top_iff.1 hlt
  have hint : (∫ k : ℕ, (k : ℝ) ∂ν) ≤ 1 := by
    rw [Measure.integral_natCast_eq_toReal_lintegral, ← Measure.offspringMean_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmean)
  have htan := tangent_one_le_pgf (ν := ν) hk hs
  have htan' : 1 + (∫ k : ℕ, (k : ℝ) ∂ν) * (s - 1) ≤ pgf id ν s := by simpa using htan
  have hprod : 0 ≤ (1 - s) * (1 - ∫ k : ℕ, (k : ℝ) ∂ν) :=
    mul_nonneg (by linarith [hs.2]) (by linarith [hint])
  linarith [hprod, htan']
/-- For an offspring law of mean at most one, the defect is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_pgfDefect (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) : MonotoneOn (pgfDefect ν) (Icc (0 : ℝ) 1) := by
  have hDnonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ pgfDefect ν x := by
    have hle := self_le_pgf_of_offspringMean_le_one hmean (s := 1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [pgfDefect]; linarith
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with hEq | hlt
  · subst hEq; exact le_rfl
  · rcases eq_or_lt_of_le hu.1 with hu0 | hu0
    · subst u; simpa only [pgfDefect_zero] using hDnonneg hv
    · exact (convexOn_pgfDefect ν).le_right_of_left_le'' (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
        hv hu0 hlt.le (by simpa only [pgfDefect_zero] using hDnonneg hu)
/-- For an offspring law of mean at most one other than the point mass at `1`, the defect is
positive on `(0, 1]`. -/
theorem pgfDefect_pos (ν : Measure ℕ) [IsProbabilityMeasure ν] (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < pgfDefect ν u := by
  have hs0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hs1 : 1 - u < 1 := sub_lt_self 1 hu.1
  have hle : 1 - u ≤ pgf id ν (1 - u) :=
    self_le_pgf_of_offspringMean_le_one hmean ⟨by linarith, hs1.le⟩
  rcases hle.lt_or_eq with hlt | heq
  · simpa only [pgfDefect] using sub_pos.mpr hlt
  · have hfix := Measure.eq_extinctionProb_of_pgf_eq_self (ν := ν) h1 hs0 hs1 heq.symm
    have hext : ν.extinctionProb = 1 :=
      Measure.extinctionProb_eq_one_iff.2 ⟨hmean, h1⟩
    rw [hext] at hfix; linarith
/-- Exact Laplace representation of the defect in terms of the Laplace kernel. -/
theorem pgfDefect_eq_mul_integral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    pgfDefect ν u = (1 - u) * ∫ k : ℕ, phiKernel (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
  set t : ℝ := -Real.log (1 - u) with ht_def
  have h1u : 0 < 1 - u := by linarith
  have htu : Real.exp (-t) = 1 - u := by rw [ht_def, neg_neg, Real.exp_log h1u]
  have hintk : Integrable (fun k : ℕ => (k : ℝ)) ν :=
    MeasureTheory.Measure.integrable_natCast_of_offspringMean_eq_one hcrit
  have hint_lin : Integrable (fun k : ℕ => (k : ℝ) - 1) ν :=
    hintk.sub (integrable_const (1 : ℝ))
  have hlin0 : ∫ k : ℕ, t * ((k : ℝ) - 1) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hintk (integrable_const (1 : ℝ))]
    rw [MeasureTheory.Measure.integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
    rw [integral_const, probReal_univ, one_smul]; norm_num
  have htpos : 0 < t := by
    rw [ht_def]; exact neg_pos.mpr (Real.log_neg h1u (by linarith))
  have hXmeas : AEMeasurable (fun k : ℕ => (k : ℝ) - 1) ν := by
    have hc : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
    exact (hc.sub measurable_const).aemeasurable
  have hint_exp : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1))) ν :=
    TauCeti.integrable_exp_mul_of_ge (-t) (-1) (by linarith) hXmeas
      (ae_of_all _ fun k => by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hmgf_exp : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν =
      Real.exp t * pgf id ν (1 - u) := by
    have hsub := ProbabilityTheory.mgf_sub_const (μ := ν) (X := fun k : ℕ => (k : ℝ))
      (t := -t) 1
    calc ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν
        = mgf (fun k : ℕ => (k : ℝ) - 1) ν (-t) := by simp [mgf]
      _ = Real.exp t * mgf (fun k : ℕ => (k : ℝ)) ν (-t) := by
            rw [hsub]; simp [mul_one]
      _ = Real.exp t * pgf id ν (1 - u) := by
            rw [← htu]
            congr 1
            simpa only [id_eq] using (pgf_exp id ν (-t)).symm
  have hdef : pgfDefect ν u = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by
    unfold pgfDefect
    calc pgf id ν (1 - u) - (1 - u)
        = Real.exp (-t) * (Real.exp t * pgf id ν (1 - u)) - (1 - u) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = Real.exp (-t) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν) - Real.exp (-t) := by
            rw [hmgf_exp, ← htu]
      _ = (1 - u) * (∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1) := by
            rw [← htu]; ring
  have hint_exp1 : Integrable (fun k : ℕ => Real.exp ((-t) * ((k : ℝ) - 1)) - 1) ν :=
    hint_exp.sub (integrable_const (1 : ℝ))
  have hint_tlin : Integrable (fun k : ℕ => t * ((k : ℝ) - 1)) ν := hint_lin.const_mul t
  have hleft : ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) ∂ν - 1 =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_sub hint_exp (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  have hright : ∫ k : ℕ, (Real.exp ((-t) * ((k : ℝ) - 1)) - 1 + t * ((k : ℝ) - 1)) ∂ν =
      ∫ k : ℕ, Real.exp ((-t) * ((k : ℝ) - 1)) - 1 ∂ν := by
    rw [integral_add hint_exp1 hint_tlin, hlin0, add_zero]
  rw [hdef]
  congr 1
  simp only [phiKernel_def]
  rw [hleft, hright]
/-- For an offspring law of mean at most one, the quotient `D u / u` is nondecreasing on
`[0, 1]`. -/
theorem monotoneOn_pgfDefect_div (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : ν.offspringMean ≤ 1) :
    MonotoneOn (fun u : ℝ => ν.pgfDefect u / u) (Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  by_cases hu0 : u = 0
  · subst hu0
    have hDv : 0 ≤ ν.pgfDefect v := by
      have h0 := ν.monotoneOn_pgfDefect hmean
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hv huv
      simpa only [MeasureTheory.Measure.pgfDefect_zero] using h0
    simp only [MeasureTheory.Measure.pgfDefect_zero, zero_div]; exact div_nonneg hDv hv.1
  · have hv0 : v ≠ 0 := by
      rintro rfl
      exact hu0 (le_antisymm huv hu.1)
    have hsec := (ν.convexOn_pgfDefect).secant_mono
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) hu hv hu0 hv0 huv
    simpa only [MeasureTheory.Measure.pgfDefect_zero, sub_zero] using hsec
end MeasureTheory.Measure
namespace TauCeti.Probability
/-- The recurrence satisfied by the iterates of an offspring generating function at `0`. -/
theorem one_sub_pgf_iterate_succ (ν : Measure ℕ) (j : ℕ) :
    1 - (pgf id ν)^[j + 1] 0 =
      (1 - (pgf id ν)^[j] 0) - ν.pgfDefect (1 - (pgf id ν)^[j] 0) := by
  rw [Function.iterate_succ_apply', MeasureTheory.Measure.pgfDefect_def]
  ring_nf
end TauCeti.Probability
