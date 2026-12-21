/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.PlanckLocalization.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Counting Planck balls

The Planck balls with nonzero cutoff cover frequency space. For almost orthogonality one
needs to count even the balls meeting a given ball away from the supports of the cutoffs.
`TauCeti.encard_planckBall_inter_nonempty_le` bounds this count independently of the
semiclassical parameter. `TauCeti.encard_planckCenter_mem_closedBall_le` bounds the number
of centres in an arbitrary ball polynomially in its radius and the reciprocal scale.

Both counts are by index, so coincidences of centres in different shells count with
multiplicity. We retain only indices whose cutoff is not identically zero. Without this
restriction every shell would contribute a centre at the origin. To distinguish shells,
we pack the pairs consisting of the centre and the lattice spacing in one extra dimension.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), §7, Lemmas 7.10–7.12.
-/

public section

open Metric Module Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {δ h : ℝ} {p q : ℕ × (Fin (finrank ℝ E) → ℤ)}

/-- Every frequency belongs to a Planck ball whose cutoff is nonzero there. -/
theorem exists_mem_planckBall (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1) (x : E) :
    ∃ p, planckCutoff δ p h x ≠ 0 ∧ x ∈ planckBall δ p h := by
  by_contra! hnone
  have hz : ∀ p, planckCutoff δ p h x = 0 := by
    intro p
    by_contra hp
    exact hnone p hp (tsupport_planckCutoff_subset_planckBall hpos hδ p (subset_tsupport _ hp))
  simpa [hz] using (hasSum_planckCutoff δ h x).tsum_eq

/-- On an occupied shell, the weight of the centre is bounded by four times the dyadic
size. Together with `two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter` this compares
the lattice spacing with the ball radius. -/
theorem sqrt_one_add_norm_sq_planckCenter_le_four_mul_two_pow (hpos : 0 < h ^ δ)
    (hδ : h ^ δ ≤ 1) {ξ : E} (hp : planckCutoff δ p h ξ ≠ 0) :
    √(1 + ‖planckCenter δ p h‖ ^ 2) ≤ 4 * 2 ^ p.1 := by
  have hd := norm_sub_planckCenter_le hpos hp
  rw [planckCutoff_def, mul_ne_zero_iff] at hp
  have hx := mem_closedBall_zero_iff.1
    (planckBump.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall p.1
      (subset_tsupport _ hp.1))
  rw [planckBump_rOut] at hx
  have hpow : (1 : ℝ) ≤ 2 ^ p.1 := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 1 + ‖planckCenter δ p h‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (planckCenter δ p h)]⟩
    _ ≤ _ := by
      linarith [norm_le_norm_add_norm_sub ξ (planckCenter δ p h),
        mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ p.1) hδ]

omit [FiniteDimensional ℝ E] in
private theorem planckScale_double_le (hpos : 0 ≤ h ^ δ) {k l : ℕ} (hkl : k < l) :
    2 * planckScale E δ h k ≤ planckScale E δ h l := by
  rw [planckScale_def, planckScale_def, ← mul_div_assoc, mul_comm 2, mul_assoc, ← pow_succ]
  gcongr
  · norm_num
  · exact hkl

-- Within one shell the lattice separates the centres. Across shells the extra coordinate
-- separates even coincident centres.
private theorem planckScale_le_dist (hpos : 0 < h ^ δ) (hpq : p ≠ q) :
    min (planckScale E δ h p.1) (planckScale E δ h q.1) ≤
      dist (planckCenter δ p h, planckScale E δ h p.1)
        (planckCenter δ q h, planckScale E δ h q.1) := by
  rw [Prod.dist_eq, Real.dist_eq]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact (min_le_left _ _).trans (le_max_of_le_right
      ((by linarith [planckScale_double_le (E := E) hpos.le hlt] :
        planckScale E δ h p.1 ≤ -(planckScale E δ h p.1 - planckScale E δ h q.1)).trans
        (neg_le_abs _)))
  · have hj : p.2 ≠ q.2 := fun e ↦ hpq (Prod.ext heq e)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    have hone : 1 ≤ ‖latticePoint p.2 - latticePoint q.2‖ := by
      refine le_trans ?_ (PiLp.norm_apply_le _ i)
      rw [PiLp.sub_apply, latticePoint_apply, latticePoint_apply, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    refine (min_le_right _ _).trans (le_max_of_le_left ?_)
    rw [planckCenter_def, planckCenter_def, heq, dist_eq_norm, ← map_sub,
      LinearIsometryEquiv.norm_map, ← smul_sub]
    rw [norm_smul, Real.norm_of_nonneg (planckScale_pos hpos _).le]
    exact le_mul_of_one_le_right (planckScale_pos hpos _).le hone
  · exact (min_le_right _ _).trans (le_max_of_le_right
      ((by linarith [planckScale_double_le (E := E) hpos.le hgt] :
        planckScale E δ h q.1 ≤ planckScale E δ h p.1 - planckScale E δ h q.1).trans
        (le_abs_self _)))

-- Compare the height in the packing space with the natural frequency scale.
private theorem planckScale_bounds (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1)
    (hp : planckCutoff δ p h ≠ (0 : E → ℝ)) :
    planckScale E δ h p.1 ≤ h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) ∧
    h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) ≤
      32 * (√(finrank ℝ E) + 1) * planckScale E δ h p.1 := by
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.mp hp
  rw [Pi.zero_apply] at hξ
  rw [planckScale_def]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hu := two_pow_le_four_mul_sqrt_one_add_norm_sq_planckCenter hpos hδ hξ
    calc
      _ ≤ h ^ δ * (4 * √(1 + ‖planckCenter δ p h‖ ^ 2)) := by gcongr
      _ = h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) * 4 := by ring
      _ ≤ _ := by gcongr; linarith [Real.sqrt_nonneg (finrank ℝ E : ℝ)]
  · calc
      _ ≤ h ^ δ * (4 * 2 ^ p.1) :=
        mul_le_mul_of_nonneg_left
          (sqrt_one_add_norm_sq_planckCenter_le_four_mul_two_pow hpos hδ hξ) hpos.le
      _ = _ := by field_simp; norm_num

-- B bounds the lifted radius, and C bounds its ratio to each natural frequency scale.
private theorem encard_planck_le (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1)
    {S : Set (ℕ × (Fin (finrank ℝ E) → ℤ))} {x : E} {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hs : ∀ p ∈ S, planckCutoff δ p h ≠ (0 : E → ℝ) ∧ dist (planckCenter δ p h) x ≤ B ∧
      h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2) ≤ B ∧
      B ≤ C * (h ^ δ * √(1 + ‖planckCenter δ p h‖ ^ 2))) :
    S.encard ≤ ENNReal.ofReal
      ((1 + 2 * (C * (32 * (√(finrank ℝ E) + 1)))) ^ (finrank ℝ E + 1)) := by
  let D := C * (32 * (√(finrank ℝ E) + 1))
  have hD : 0 < D := by unfold D; positivity
  let f : ℕ × (Fin (finrank ℝ E) → ℤ) → E × ℝ :=
    fun p ↦ (planckCenter δ p h, planckScale E δ h p.1)
  have hlo : ∀ p ∈ S, B / D ≤ planckScale E δ h p.1 := by
    intro p hp
    obtain ⟨ha, -, -, hb⟩ := hs p hp
    unfold D
    rw [div_le_iff₀ hD, mul_comm, mul_assoc C]
    exact hb.trans (mul_le_mul_of_nonneg_left (planckScale_bounds hpos hδ ha).2 hC.le)
  have hsep : S.Pairwise fun p q ↦ B / D ≤ dist (f p) (f q) :=
    fun p hp q hq hpq ↦ (le_min (hlo p hp) (hlo q hq)).trans (planckScale_le_dist hpos hpq)
  have hball : ∀ p ∈ S, f p ∈ closedBall (x, (0 : ℝ)) B := by
    intro p hp
    obtain ⟨ha, hd, hu, -⟩ := hs p hp
    simp only [f, mem_closedBall, Prod.dist_eq, dist_zero_right, max_le_iff,
      Real.norm_of_nonneg (planckScale_pos (E := E) hpos p.1).le]
    exact ⟨hd, (planckScale_bounds hpos hδ ha).1.trans hu⟩
  have H := encard_le_of_le_dist_of_subset_closedBall (by positivity) hsep hball
  rw [finrank_prod, finrank_self, show 2 * B / (B / D) = 2 * D by field_simp] at H
  exact H

/-- The number of active centres in any ball of radius `R` grows at most polynomially in
`R` and `(h ^ δ)⁻¹`, uniformly in the location of the ball. Indices with equal centres
are counted separately. -/
theorem encard_planckCenter_mem_closedBall_le (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1)
    (x : E) (R : ℝ) :
    {p | planckCutoff δ p h ≠ (0 : E → ℝ) ∧ planckCenter δ p h ∈ closedBall x R}.encard ≤
      ENNReal.ofReal ((1 + 2 * ((2 + 2 * R) / h ^ δ * (32 * (√(finrank ℝ E) + 1)))) ^
        (finrank ℝ E + 1)) := by
  by_cases hR : R < 0
  · simp [closedBall_eq_empty.mpr hR]
  have hR := le_of_not_gt hR
  apply encard_planck_le hpos hδ (x := x) (B := 1 + ‖x‖ + R) (by positivity) (by positivity)
  rintro p ⟨hp, hx⟩
  have hd := mem_closedBall_iff_norm.1 hx
  refine ⟨hp, by rw [dist_eq_norm]; linarith [norm_nonneg x], ?_, ?_⟩
  · refine (mul_le_of_le_one_left (by positivity) hδ).trans ?_
    have hw := norm_sub_norm_le (planckCenter δ p h) x
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg x, norm_nonneg (planckCenter δ p h)]
  · rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    have hw : ‖planckCenter δ p h‖ ≤ √(1 + ‖planckCenter δ p h‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h1 : 1 ≤ √(1 + ‖planckCenter δ p h‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    have ht := norm_sub_norm_le x (planckCenter δ p h)
    rw [norm_sub_rev] at ht
    nlinarith

/-- **Uniform neighbour bound.** Only a dimension-dependent number of Planck balls with
nonzero cutoff intersect any given Planck ball. This controls the number of nearby terms
in a row of the almost-orthogonality estimate. -/
theorem encard_planckBall_inter_nonempty_le (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1)
    (q : ℕ × (Fin (finrank ℝ E) → ℤ)) :
    {p | planckCutoff δ p h ≠ (0 : E → ℝ) ∧
      (planckBall δ p h ∩ planckBall δ q h : Set E).Nonempty}.encard ≤
      ENNReal.ofReal ((1 + 2 * (16 * (32 * (√(finrank ℝ E) + 1)))) ^ (finrank ℝ E + 1)) := by
  let W := fun p ↦ √(1 + ‖planckCenter (E := E) δ p h‖ ^ 2)
  have hw : 0 < W q := by unfold W; positivity
  apply encard_planck_le hpos hδ (x := planckCenter δ q h) (B := 4 * (h ^ δ * W q))
    (by positivity) (by norm_num)
  rintro p ⟨hp, ξ, hξp, hξq⟩
  have hcomp {i j} (hi : ξ ∈ planckBall δ i h) (hj : ξ ∈ planckBall δ j h) :
      h ^ δ * W i ≤ 4 * (h ^ δ * W j) := by
    have hc := one_add_norm_sq_planckCenter_le_of_mem_planckBall hδ hi hj
    have hij : W i ≤ 4 * W j := by
      unfold W
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hij hpos.le]
  have hu := hcomp hξp hξq
  refine ⟨hp, ?_, hu, by linarith [hcomp hξq hξp]⟩
  refine (dist_triangle _ ξ _).trans ?_
  rw [dist_comm _ ξ, dist_eq_norm, dist_eq_norm]
  unfold W at *
  linarith [mem_planckBall_iff.1 hξp, mem_planckBall_iff.1 hξq,
    mul_pos hpos hw]

/-- **Bounded overlap.** The number of active Planck balls containing any frequency
is bounded uniformly in the parameter and type. -/
theorem encard_mem_planckBall_le (hpos : 0 < h ^ δ) (hδ : h ^ δ ≤ 1) (x : E) :
    {p | planckCutoff δ p h ≠ (0 : E → ℝ) ∧ x ∈ planckBall δ p h}.encard ≤
      ENNReal.ofReal ((1 + 2 * (16 * (32 * (√(finrank ℝ E) + 1)))) ^ (finrank ℝ E + 1)) := by
  obtain ⟨q, -, hq⟩ := exists_mem_planckBall hpos hδ x
  refine le_trans ?_ (encard_planckBall_inter_nonempty_le (E := E) hpos hδ q)
  exact ENat.toENNReal_mono (encard_mono fun p hp ↦ ⟨hp.1, x, hp.2, hq⟩)

end TauCeti
