/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Pi
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# Zonotopes: mean width and inscribed balls

Let `E` be a real inner product space of finite dimension `d`, and let
`m_d = TauCeti.Probability.sphereAbsMean d` be the average of `|⟪e, u⟫|` over the unit sphere for
a unit vector `e`. The width of the segment `[x, y]` in the direction `u` is `|⟪x - y, u⟫|`
(`Set.widthFunction_segment`), so its mean width is `m_d ‖x - y‖` (`Set.meanWidth_segment`).
A Minkowski sum `∑ i ∈ s, [x i, y i]` of segments over a finite index set `s` is a Minkowski sum
of nonempty bounded sets, so its mean width is the sum `m_d ∑ i ∈ s, ‖x i - y i‖` of the mean
widths of its segments (`Set.meanWidth_sum_segment`). For the zonotope `∑ i ∈ s, [-w i, w i]`
this is `2 m_d ∑ i ∈ s, ‖w i‖` (`Set.meanWidth_sum_segment_neg`).

For example, the cube `[-1, 1]^d`, the zonotope of an orthonormal basis, has mean width `2 d m_d`.

In any real normed space, the support function of the zonotope `∑ i, [-w i, w i]` in the direction
of a functional `f` is `∑ i, |f (w i)|`. If it is at least `r ‖f‖` for every `f`, the zonotope
contains the closed ball of radius `r`, by the Hahn–Banach separation theorem
(`TauCeti.exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs`).

## Main statements

* `Set.meanWidth_segment`: `meanWidth [x, y] = m_d ‖x - y‖`.
* `Set.meanWidth_sum_segment`: `meanWidth (∑ i ∈ s, [x i, y i]) = m_d ∑ i ∈ s, ‖x i - y i‖`.
* `Set.meanWidth_sum_segment_neg`: `meanWidth (∑ i ∈ s, [-w i, w i]) = 2 m_d ∑ i ∈ s, ‖w i‖`.
* `TauCeti.exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs`: a zonotope whose support function
  dominates `r ‖f‖` contains the closed ball of radius `r`.
* `TauCeti.mul_norm_le_sum_abs_apply_exp_mul_I`: the support function of the regular planar zonotope
  is at least `(n / π) (2 - π² / n) ‖f‖` for every real functional `f` on `ℂ`.

-/

public section

noncomputable section

open Bornology Module TauCeti.Probability
open scoped Pointwise Real NNReal ComplexConjugate

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean width of the segment `[x, y]` is `m_d ‖x - y‖`, where `d = finrank ℝ E` and
`m_d = sphereAbsMean d`. -/
@[simp] theorem meanWidth_segment (x y : E) :
    meanWidth (segment ℝ x y) = sphereAbsMean (finrank ℝ E) * ‖x - y‖ := by
  simp only [meanWidth_def, widthFunction_segment, integral_abs_inner_uniformSphereMeasure]

/-- **Mean width of a Minkowski sum of segments.** The Minkowski sum of the segments
`[x i, y i]` over a finite index set `s` has mean width `m_d ∑ i ∈ s, ‖x i - y i‖`, where
`d = finrank ℝ E` and `m_d = sphereAbsMean d`. -/
theorem meanWidth_sum_segment {ι : Type*} (s : Finset ι) (x y : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (x i) (y i)) =
      sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖x i - y i‖ := by
  have hb (i : ι) : IsBounded (segment ℝ (x i) (y i)) :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)
  rw [meanWidth_sum s (fun i _ ↦ ⟨x i, left_mem_segment ℝ _ _⟩) (fun i _ ↦ hb i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ meanWidth_segment _ _

/-- **Mean width of a zonotope.** The Minkowski sum of the segments `[-w i, w i]` over a finite
index set `s` has mean width `2 m_d ∑ i ∈ s, ‖w i‖`, where `d = finrank ℝ E` and
`m_d = sphereAbsMean d`. -/
theorem meanWidth_sum_segment_neg {ι : Type*} (s : Finset ι) (w : ι → E) :
    meanWidth (∑ i ∈ s, segment ℝ (-w i) (w i)) =
      2 * sphereAbsMean (finrank ℝ E) * ∑ i ∈ s, ‖w i‖ := by
  have hnorm (i : ι) : ‖-w i - w i‖ = 2 * ‖w i‖ := by
    rw [show -w i - w i = -((2 : ℝ) • w i) by module, norm_neg, norm_smul, Real.norm_two]
  rw [meanWidth_sum_segment, Finset.sum_congr rfl fun i _ ↦ hnorm i, ← Finset.mul_sum]
  ring

end Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Balls inside zonotopes.** Let `w` be a finite family in a real normed space whose zonotope
`∑ i, [-w i, w i]` has support function `f ↦ ∑ i, |f (w i)|` at least `r * ‖f‖` in every
direction `f`. Then every vector `v` with `‖v‖ ≤ r` lies in the zonotope: it is a combination
`∑ i, c i • w i` with all `|c i| ≤ 1`. -/
theorem exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs {ι : Type*} [Fintype ι] (w : ι → E)
    {r : ℝ} (hw : ∀ f : StrongDual ℝ E, r * ‖f‖ ≤ ∑ i, |f (w i)|) {v : E} (hv : ‖v‖ ≤ r) :
    ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧ ∑ i, c i • w i = v := by
  classical
  by_cases hr : 0 < r
  · let S := (Fintype.linearCombination ℝ w).toContinuousLinearMap
    let K : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
    -- The sup-norm dual formula turns the support bound into a bound below for the adjoint.
    have hK (g : StrongDual ℝ E) : ‖g‖ ≤ K * ‖g.comp S‖ := by
      have hnorm : ‖g.comp S‖ = ∑ i, |g (w i)| := by
        rw [StrongDual.norm_eq_sum_norm_apply_single]
        simp [S, Fintype.linearCombination_apply_single, Real.norm_eq_abs]
      rw [hnorm]
      exact (le_inv_mul_iff₀ hr).2 (hw g)
    have hKv : (K : ℝ) * ‖v‖ ≤ 1 := by
      calc r⁻¹ * ‖v‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hv (inv_pos.mpr hr).le
        _ = 1 := inv_mul_cancel₀ hr.ne'
    -- Compactness removes the closure in the general ball-in-image theorem.
    have hcomp := (isCompact_closedBall (0 : ι → ℝ) (1 : ℝ)).image S.continuous
    have hvS : v ∈ S '' Metric.closedBall 0 1 := by
      rw [← hcomp.isClosed.closure_eq]
      exact closure_mono (Set.image_mono (Metric.closedBall_subset_closedBall hKv))
        (S.mem_closure_image_closedBall_of_norm_le_norm_comp hK v)
    obtain ⟨c, hc, hcv⟩ := hvS
    refine ⟨c, fun i ↦ ?_, ?_⟩
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hc) i
    · exact (Fintype.linearCombination_apply ℝ w c).symm.trans hcv
  · have hv0 : v = 0 := norm_eq_zero.mp (le_antisymm (hv.trans (le_of_not_gt hr)) (norm_nonneg v))
    exact ⟨0, by simp, by simp [hv0]⟩

open Complex

/-- For every real functional `f` on `ℂ`, the support function `∑ j, |f (e^{ijπ/n})|` of the
regular planar zonotope is at least `(n / π) (2 - π² / n) ‖f‖`. Disc containment follows via
`exists_sum_smul_eq_of_forall_mul_norm_le_sum_abs`. -/
theorem mul_norm_le_sum_abs_apply_exp_mul_I (n : ℕ) (f : StrongDual ℝ ℂ) :
    n / π * (2 - π ^ 2 / n) * ‖f‖ ≤ ∑ j : Fin n, |f (exp (((j : ℕ) * (π / n) : ℝ) * I))| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let a := (InnerProductSpace.toDual ℝ ℂ).symm f
  have hfn : ‖a‖ = ‖f‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map f
  have hfe (j : Fin n) : f (exp (((j : ℕ) * (π / n) : ℝ) * I)) =
      ‖f‖ * Real.sin (π / 2 + arg (conj a) + (j : ℕ) * (π / n)) := by
    rw [← InnerProductSpace.toDual_symm_apply, Complex.inner, mul_comm,
      Complex.re_mul_exp_ofReal_mul_I_eq_norm_mul_cos, Complex.norm_conj, hfn]
    congr 1
    rw [show π / 2 + arg (conj a) + (j : ℕ) * (π / n) =
      (arg (conj a) + (j : ℕ) * (π / n)) + π / 2 by ring, Real.sin_add_pi_div_two]
  have hsum := two_sub_pi_sq_div_le_mul_sum_abs_sin_add hn (π / 2 + arg (conj a))
  have hsum' : n / π * (2 - π ^ 2 / n) ≤ ∑ j ∈ Finset.range n,
      |Real.sin (π / 2 + arg (conj a) + j * (π / n))| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    calc n * (2 - π ^ 2 / n) ≤ n * (π / n * ∑ j ∈ Finset.range n,
          |Real.sin (π / 2 + arg (conj a) + j * (π / n))|) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
      _ = _ := by field_simp
  simp_rw [hfe, abs_mul, abs_norm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ |Real.sin (π / 2 + arg (conj a) + j * (π / n))|) n]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hsum' (norm_nonneg f)

end TauCeti
