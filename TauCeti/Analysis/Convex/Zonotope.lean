/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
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

-/

public section

noncomputable section

open Bornology Module TauCeti.Probability
open scoped Pointwise Real ComplexConjugate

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
  set Z := Fintype.linearCombination ℝ w '' Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  suffices hvZ : v ∈ Z by
    obtain ⟨c, hc, rfl⟩ := hvZ
    exact ⟨c, fun i ↦ abs_le.2 (hc i (Set.mem_univ i)),
      (Fintype.linearCombination_apply ℝ w c).symm⟩
  have hconv : Convex ℝ Z :=
    (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_image (Fintype.linearCombination ℝ w)
  have hcomp : IsCompact Z :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (LinearMap.continuous_of_finiteDimensional (Fintype.linearCombination ℝ w))
  rw [← iInter_halfSpaces_eq hconv hcomp.isClosed, Set.mem_iInter]
  intro f
  let c : ι → ℝ := fun i ↦ SignType.sign (f (w i))
  refine ⟨Fintype.linearCombination ℝ w c, ⟨c, fun i _ ↦ ?_, rfl⟩, ?_⟩
  · rcases lt_trichotomy (f (w i)) 0 with h | h | h <;> simp [c, h]
  · calc f v ≤ ‖f‖ * ‖v‖ := (le_abs_self _).trans (f.le_opNorm v)
      _ ≤ ‖f‖ * r := mul_le_mul_of_nonneg_left hv (norm_nonneg f)
      _ ≤ ∑ i, |f (w i)| := by simpa [mul_comm] using hw f
      _ = f (Fintype.linearCombination ℝ w c) := by
        simp [Fintype.linearCombination_apply, c, sign_mul_self]

open Complex

/-- The zonotope of the `n` equally spaced unit vectors `e^{ijπ/n}` has support function at least
`(n / π) (2 - π² / n)` in every unit direction: it contains the disc of that radius. -/
theorem mul_norm_le_sum_abs_halfCircle (n : ℕ) (f : StrongDual ℝ ℂ) :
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
