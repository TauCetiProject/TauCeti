/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.Bochner.BoundedOverlap
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Chaining pairwise almost-everywhere comparisons

Harnack inequalities for functions defined only almost everywhere are stated pairwise: for sets
`A` and `B`, almost every `x ∈ A` and almost every `y ∈ B` satisfy `f y ≤ c * f x`. This avoids
the junk values of a real essential supremum or infimum. This file shows that such comparisons
compose through a set of positive measure, and so propagate along a chain of sets in which
consecutive sets overlap in positive measure. This is how a Harnack inequality on small balls
gives one on a larger ball, with a constant controlled by the length of the chain.

## Main declarations

* `TauCeti.ae_ae_le_mul_trans`: comparisons between `A` and `B` and between `B` and `D` give one
  between `A` and `D`, when `B` has positive measure.
* `TauCeti.ae_ae_le_pow_mul_of_chain`: along a chain `S 0, …, S m` of sets with overlapping
  neighbours, comparisons within each set give a comparison between `S 0` and `S m`, in both
  directions, with constant `C ^ (m + 1)`.
* `TauCeti.ae_ae_le_pow_mul_of_forall_mem_closedBall`: in a proper real normed space, a
  comparison on every ball `B(z, ρ)` with `z ∈ closedBall x₀ r` gives one on `B(x₀, r)`, with
  constant `C ^ (2 * m + 2)` whenever `r < m ρ`.
* `TauCeti.le_pow_mul_of_forall_mem_closedBall`: the same for a function compared at points of
  `closedBall x₀ r` at distance at most `2 r / m`, with constant `C ^ m`.
* `TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`: a weak Harnack
  inequality `(⨍_B v^s)^{1/s} ≤ C₁ (v(x) + K)` on every ball `B` of radius `2R/N` centred in
  `closedBall x₀ R` gives one on `B(x₀, R)`.

## Weak Harnack inequalities

A weak Harnack inequality bounds a mean of `v` over a ball by the values of `v` at almost every
point of the ball, an average-to-infimum bound, and the composition above does not apply to it
directly. On the balls `B(w, 2ρ)`, `ρ = R / N`, it still chains: if `w` and `w'` are at most `ρ`
apart, then `B(w', ρ)` lies in `B(w, 2ρ)`, the lower bound for `v` on it bounds its mean there from
below, and that mean is at most `2^{n/s}` times the mean over `B(w', 2ρ)`. So the means over two
such balls are comparable, up to the additive term `K`, and `2N` steps join any two centres in
`closedBall x₀ R`. Finally `B(x₀, R)` is covered by at most `(1 + 2N)ⁿ` of these balls
(`TauCeti.exists_finset_isCover_of_subset_closedBall`), which bounds its mean by theirs.
-/

public section

open Filter MeasureTheory Metric

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {A B D : Set X} {c d C : ℝ}

/-- **Composition of pairwise comparisons.** If almost every `x ∈ A` and `y ∈ B` satisfy
`f y ≤ c * f x`, and almost every `y ∈ B` and `z ∈ D` satisfy `f z ≤ d * f y`, with `d ≥ 0` and
`B` of positive measure, then almost every `x ∈ A` and `z ∈ D` satisfy `f z ≤ d * c * f x`. -/
theorem ae_ae_le_mul_trans (hd : 0 ≤ d) (hB : μ B ≠ 0)
    (h₁ : ∀ᵐ x ∂μ.restrict A, ∀ᵐ y ∂μ.restrict B, f y ≤ c * f x)
    (h₂ : ∀ᵐ y ∂μ.restrict B, ∀ᵐ z ∂μ.restrict D, f z ≤ d * f y) :
    ∀ᵐ x ∂μ.restrict A, ∀ᵐ z ∂μ.restrict D, f z ≤ d * c * f x := by
  have : (ae (μ.restrict B)).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  filter_upwards [h₁] with x hx
  obtain ⟨y, hxy, hy⟩ := (hx.and h₂).exists
  filter_upwards [hy] with z hz
  calc f z ≤ d * f y := hz
    _ ≤ d * (c * f x) := mul_le_mul_of_nonneg_left hxy hd
    _ = d * c * f x := (mul_assoc _ _ _).symm

/-- **Harnack chains.** Let `S 0, …, S m` be sets such that consecutive sets `S j` and `S (j + 1)`
meet in a set of positive measure, and such that almost every `x, y ∈ S j` satisfy
`f y ≤ C * f x`, with `C ≥ 0`. Then almost every `x ∈ S 0` and `y ∈ S m` satisfy
`f y ≤ C ^ (m + 1) * f x`, and so do almost every `x ∈ S m` and `y ∈ S 0`. -/
theorem ae_ae_le_pow_mul_of_chain (S : ℕ → Set X) (hC : 0 ≤ C) {m : ℕ}
    (hS : ∀ j ≤ m, ∀ᵐ x ∂μ.restrict (S j), ∀ᵐ y ∂μ.restrict (S j), f y ≤ C * f x)
    (hI : ∀ j < m, μ (S j ∩ S (j + 1)) ≠ 0) :
    (∀ᵐ x ∂μ.restrict (S 0), ∀ᵐ y ∂μ.restrict (S m), f y ≤ C ^ (m + 1) * f x) ∧
      ∀ᵐ x ∂μ.restrict (S m), ∀ᵐ y ∂μ.restrict (S 0), f y ≤ C ^ (m + 1) * f x := by
  induction m with
  | zero => simpa using hS 0 le_rfl
  | succ m ih =>
    obtain ⟨h₀, h₁⟩ := ih (fun j hj => hS j (hj.trans m.le_succ))
      (fun j hj => hI j (hj.trans m.lt_succ_self))
    have hm := hS (m + 1) le_rfl
    have hI' := hI m m.lt_succ_self
    -- Both directions pass through the overlap `S m ∩ S (m + 1)` of the last two sets.
    have hl : S m ∩ S (m + 1) ⊆ S m := Set.inter_subset_left
    have hr : S m ∩ S (m + 1) ⊆ S (m + 1) := Set.inter_subset_right
    constructor
    · have := ae_ae_le_mul_trans hC hI'
        (h₀.mono fun x hx => ae_restrict_of_ae_restrict_of_subset hl hx)
        (ae_restrict_of_ae_restrict_of_subset hr hm)
      simpa only [pow_succ', mul_assoc] using this
    · have := ae_ae_le_mul_trans (pow_nonneg hC _) hI'
        (hm.mono fun x hx => ae_restrict_of_ae_restrict_of_subset hr hx)
        (ae_restrict_of_ae_restrict_of_subset hl h₁)
      simpa only [pow_succ] using this

/-- **Harnack chains of balls.** Let `μ` be positive on nonempty open subsets of a proper real
normed space, and let `0 < ρ` and `r < m ρ`. If for every `z ∈ closedBall x₀ r` almost every
`x, y ∈ B(z, ρ)` satisfy `f y ≤ C * f x`, with `C ≥ 0`, then almost every `x, y ∈ B(x₀, r)`
satisfy `f y ≤ C ^ (2 * m + 2) * f x`. -/
theorem ae_ae_le_pow_mul_of_forall_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → ℝ} {x₀ : E} {r ρ : ℝ} {m : ℕ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hmρ : r < m * ρ)
    (h : ∀ z ∈ closedBall x₀ r, ∀ᵐ x ∂μ.restrict (ball z ρ), ∀ᵐ y ∂μ.restrict (ball z ρ),
      f y ≤ C * f x) :
    ∀ᵐ x ∂μ.restrict (ball x₀ r), ∀ᵐ y ∂μ.restrict (ball x₀ r), f y ≤ C ^ (2 * m + 2) * f x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left (hr.trans hmρ) hρ.le
  have hmρ' : 1 / m * r < ρ := by rwa [one_div_mul_eq_div, div_lt_iff₀' hm]
  -- Each `y ∈ closedBall x₀ r` is joined to `x₀` by the chain of the `m + 1` balls of radius `ρ`
  -- centred at `x₀ + (j / m) (y - x₀)`, whose consecutive centres are less than `ρ` apart.
  have hchain : ∀ y ∈ closedBall x₀ r,
      (∀ᵐ x ∂μ.restrict (ball x₀ ρ), ∀ᵐ z ∂μ.restrict (ball y ρ), f z ≤ C ^ (m + 1) * f x) ∧
        ∀ᵐ x ∂μ.restrict (ball y ρ), ∀ᵐ z ∂μ.restrict (ball x₀ ρ), f z ≤ C ^ (m + 1) * f x := by
    intro y hy
    rw [mem_closedBall, dist_comm] at hy
    have := ae_ae_le_pow_mul_of_chain
      (fun j : ℕ => ball (AffineMap.lineMap x₀ y ((j : ℝ) / m)) ρ) hC (m := m)
      (fun j hj => h _ ?_) (fun j _ => ?_)
    · simpa [div_self hm.ne'] using this
    · -- The centres lie on the segment from `x₀` to `y`.
      rw [mem_closedBall, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (j : ℝ) / m * dist x₀ y ≤ 1 * r := by
            gcongr
            exact div_le_one_of_le₀ (by exact_mod_cast hj) hm.le
        _ = r := one_mul r
    · -- Consecutive centres are less than `ρ` apart, so consecutive balls overlap.
      refine (isOpen_ball.inter isOpen_ball).measure_ne_zero μ
        ⟨AffineMap.lineMap x₀ y (((j + 1 : ℕ) : ℝ) / m), ?_, mem_ball_self hρ⟩
      rw [mem_ball, dist_lineMap_lineMap, Real.dist_eq]
      calc |((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m| * dist x₀ y ≤ 1 / m * r := by
            gcongr
            push_cast
            rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
        _ < ρ := hmρ'
  -- Any two balls of a finite cover are compared through `B(x₀, ρ)`.
  obtain ⟨t, hts, htf, hcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall x₀ r) hρ
  have hU : ∀ᵐ x ∂μ.restrict (⋃ y ∈ t, ball y ρ), ∀ᵐ z ∂μ.restrict (⋃ y ∈ t, ball y ρ),
      f z ≤ C ^ (2 * m + 2) * f x := by
    rw [ae_restrict_biUnion_iff _ htf.countable]
    intro y hy
    filter_upwards [(Filter.eventually_all_finite htf).2 fun y' hy' =>
      ae_ae_le_mul_trans (by positivity) (measure_ball_pos μ x₀ hρ).ne'
        (hchain y (hts hy)).2 (hchain y' (hts hy')).1] with x hx
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by ring, pow_add]
    exact (ae_restrict_biUnion_iff _ htf.countable _).2 hx
  have hsub : ball x₀ r ⊆ ⋃ y ∈ t, ball y ρ := ball_subset_closedBall.trans hcover
  exact (ae_restrict_of_ae_restrict_of_subset hsub hU).mono fun x hx =>
    ae_restrict_of_ae_restrict_of_subset hsub hx

/-- **Chains of points in a ball.** In a real normed space, let `C ≥ 0` and `m > 0`, and suppose
that `φ w ≤ C * φ w'` for all `w, w' ∈ closedBall x₀ r` at distance at most `2 r / m`. Then
`φ z ≤ C ^ m * φ z'` for all `z, z' ∈ closedBall x₀ r`: the segment from `z` to `z'` is a chain of
`m` steps of length at most `2 r / m`. -/
theorem le_pow_mul_of_forall_mem_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x₀ : E} {r : ℝ} {m : ℕ} (hC : 0 ≤ C) (hm : 0 < m)
    (h : ∀ w ∈ closedBall x₀ r, ∀ w' ∈ closedBall x₀ r, dist w w' ≤ 2 * r / m → φ w ≤ C * φ w')
    {z z' : E} (hz : z ∈ closedBall x₀ r) (hz' : z' ∈ closedBall x₀ r) :
    φ z ≤ C ^ m * φ z' := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmem : ∀ j : ℕ, j ≤ m → AffineMap.lineMap z z' ((j : ℝ) / m) ∈ closedBall x₀ r :=
    fun j hj => (convex_closedBall x₀ r).lineMap_mem hz hz'
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm'.le⟩
  have hzz : dist z z' ≤ 2 * r := (dist_triangle_right z z' x₀).trans
    (by linarith [mem_closedBall.1 hz, mem_closedBall.1 hz'])
  -- Along the segment, `φ z ≤ C ^ j * φ (lineMap z z' (j / m))` for `j ≤ m`.
  have key : ∀ j : ℕ, j ≤ m → φ z ≤ C ^ j * φ (AffineMap.lineMap z z' ((j : ℝ) / m)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hdist : dist (AffineMap.lineMap z z' ((j : ℝ) / m))
          (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m)) ≤ 2 * r / m := by
        rw [dist_lineMap_lineMap, Real.dist_eq, Nat.cast_succ,
          show (j : ℝ) / m - (j + 1) / m = -(1 / m) by field_simp; ring, abs_neg,
          abs_of_pos (by positivity)]
        calc 1 / m * dist z z' ≤ 1 / m * (2 * r) := by gcongr
          _ = 2 * r / m := by ring
      calc φ z ≤ C ^ j * φ (AffineMap.lineMap z z' ((j : ℝ) / m)) := ih (by omega)
        _ ≤ C ^ j * (C * φ (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m))) :=
            mul_le_mul_of_nonneg_left (h _ (hmem j (by omega)) _ (hmem (j + 1) hj) hdist)
              (pow_nonneg hC j)
        _ = C ^ (j + 1) * φ (AffineMap.lineMap z z' (((j + 1 : ℕ) : ℝ) / m)) := by ring
  have := key m le_rfl
  rwa [div_self hm'.ne', AffineMap.lineMap_apply_one] at this

section WeakHarnack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- One link of the chain of
`TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`: if
`a ≤ C₁ (v + K)` almost everywhere on `B(w, ρ)`, with `v ≥ 0` almost everywhere on `B(w, 2ρ)`,
then `a + K ≤ (C₁ 2^{n/s} + C₁ + 1) ((⨍_{B(w, 2ρ)} v^s)^{1/s} + K)` in dimension `n`. -/
private theorem add_le_mul_rpow_setAverage_add_of_ae_le {v : E → ℝ} {w : E} {ρ s a K C₁ : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) (hC₁ : 0 < C₁) (hK : 0 ≤ K)
    (hv0 : ∀ᵐ y ∂μ.restrict (ball w (2 * ρ)), 0 ≤ v y)
    (hint : IntegrableOn (fun y => v y ^ s) (ball w (2 * ρ)) μ)
    (ha : ∀ᵐ x ∂μ.restrict (ball w ρ), a ≤ C₁ * (v x + K)) :
    a + K ≤ (C₁ * ((2 : ℝ) ^ Module.finrank ℝ E) ^ s⁻¹ + C₁ + 1) *
      ((⨍ y in ball w (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ + K) := by
  have hsub : ball w ρ ⊆ ball w (2 * ρ) := ball_subset_ball (by linarith)
  have hg0 : ∀ᵐ y ∂μ.restrict (ball w (2 * ρ)), 0 ≤ v y ^ s :=
    hv0.mono fun y hy => Real.rpow_nonneg hy s
  have hA0 : 0 ≤ (⨍ y in ball w (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ :=
    Real.rpow_nonneg (average_nonneg_of_ae hg0) _
  -- `a / C₁ - K ≤ v` almost everywhere on `B(w, ρ)`, so it is at most the mean there.
  have hlow : a / C₁ - K ≤ (⨍ y in ball w ρ, v y ^ s ∂μ) ^ s⁻¹ := by
    rcases le_or_gt (a / C₁ - K) 0 with hneg | hpos
    · exact hneg.trans (Real.rpow_nonneg (average_nonneg_of_ae
        (ae_restrict_of_ae_restrict_of_subset hsub hg0)) _)
    refine le_setAverage_rpow_rpow_inv_of_ae_le hs (measure_ball_pos μ w hρ).ne'
      measure_ball_lt_top.ne (hint.mono_set hsub) hpos.le (ha.mono fun x hx => ?_)
    rw [sub_le_iff_le_add, div_le_iff₀ hC₁]
    linarith
  -- The mean over `B(w, ρ)` is at most `2^{n/s}` times that over `B(w, 2ρ)`.
  have hdouble := μ.rpow_setAverage_ball_le_div_pow_rpow_mul hg0 hρ.le hsub hint
    (inv_nonneg.2 hs.le)
  rw [mul_div_cancel_right₀ 2 hρ.ne'] at hdouble
  have hκ : 0 ≤ ((2 : ℝ) ^ Module.finrank ℝ E) ^ s⁻¹ := by positivity
  have ha' : a ≤ C₁ * (((2 : ℝ) ^ Module.finrank ℝ E) ^ s⁻¹ *
      (⨍ y in ball w (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ + K) := by
    rw [← div_le_iff₀' hC₁]
    linarith
  nlinarith [mul_nonneg hC₁.le (mul_nonneg hκ hA0), mul_nonneg (mul_nonneg hC₁.le hκ) hK]

/-- The mean in `TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`:
if `B(x₀, R)` is covered by the balls `B(z, ρ)`, `z ∈ Z`, on which `v ≥ 0` almost everywhere,
`v^s` is integrable and `(⨍_{B(z, ρ)} v^s)^{1/s} ≤ T`, then
`(⨍_{B(x₀, R)} v^s)^{1/s} ≤ (#Z (ρ / R)ⁿ)^{1/s} T` in dimension `n`. -/
private theorem rpow_setAverage_rpow_le_of_subset_biUnion {v : E → ℝ} {x₀ : E} {R ρ s T : ℝ}
    {Z : Finset E} (hs : 0 < s) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 ≤ T)
    (hcov : ball x₀ R ⊆ ⋃ z ∈ Z, ball z ρ) (hv0 : ∀ z ∈ Z, ∀ᵐ y ∂μ.restrict (ball z ρ), 0 ≤ v y)
    (hint : ∀ z ∈ Z, IntegrableOn (fun y => v y ^ s) (ball z ρ) μ)
    (hle : ∀ z ∈ Z, (⨍ y in ball z ρ, v y ^ s ∂μ) ^ s⁻¹ ≤ T) :
    (⨍ y in ball x₀ R, v y ^ s ∂μ) ^ s⁻¹ ≤
      (Z.card * (ρ / R) ^ Module.finrank ℝ E) ^ s⁻¹ * T := by
  have hg0 : ∀ z ∈ Z, ∀ᵐ y ∂μ.restrict (ball z ρ), 0 ≤ v y ^ s := fun z hz =>
    (hv0 z hz).mono fun y hy => Real.rpow_nonneg hy s
  have hU0 := (ae_restrict_biUnion_finset_iff _ _ _).2 hg0
  have hmean : ⨍ y in ball x₀ R, v y ^ s ∂μ ≤ Z.card * (ρ / R) ^ Module.finrank ℝ E * T ^ s := by
    refine (setAverage_le_sum_div_mul_setAverage_of_subset_biUnion hcov
      (fun z _ => measure_ball_lt_top.ne) hint hU0).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z hz => ?_
    have hA := average_nonneg_of_ae (hg0 z hz)
    rw [μ.addHaar_real_ball_div_addHaar_real_ball x₀ z hR hρ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ⨍ y in ball z ρ, v y ^ s ∂μ = ((⨍ y in ball z ρ, v y ^ s ∂μ) ^ s⁻¹) ^ s :=
          (Real.rpow_inv_rpow hA hs.ne').symm
      _ ≤ T ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hA _) (hle z hz) hs.le
  calc (⨍ y in ball x₀ R, v y ^ s ∂μ) ^ s⁻¹
      ≤ (Z.card * (ρ / R) ^ Module.finrank ℝ E * T ^ s) ^ s⁻¹ :=
        Real.rpow_le_rpow (average_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hcov hU0))
          hmean (inv_nonneg.2 hs.le)
    _ = (Z.card * (ρ / R) ^ Module.finrank ℝ E) ^ s⁻¹ * T := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT s), Real.rpow_rpow_inv hT hs.ne']

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cover in `TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`:
for `R > 0` and `N > 0`, the ball `B(x₀, R)` is covered by the balls `B(z, 2R/N)` about at most
`(1 + 2N)ⁿ` points `z` of `closedBall x₀ R`, in dimension `n`. -/
private theorem exists_finset_subset_closedBall_forall_mem_ball {x₀ : E} {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 0 < N) :
    ∃ Z : Finset E, (Z : Set E) ⊆ closedBall x₀ R ∧
      (Z.card : ℝ) ≤ (1 + 2 * N) ^ Module.finrank ℝ E ∧
      ∀ x ∈ ball x₀ R, ∃ z ∈ Z, x ∈ ball z (2 * (R / N)) := by
  have hρ : 0 < R / N := div_pos hR (by exact_mod_cast hN)
  obtain ⟨Z, hZsub, hZcov, hZcard⟩ := exists_finset_isCover_of_subset_closedBall
    (A := closedBall x₀ R) (x := x₀) (r := R.toNNReal) (ε := (R / N).toNNReal)
    (Real.toNNReal_pos.2 hρ).ne' (closedBall_subset_closedBall (Real.le_coe_toNNReal R))
  rw [Real.coe_toNNReal _ hR.le, Real.coe_toNNReal _ hρ.le,
    show 2 * R / (R / N) = 2 * N by field_simp] at hZcard
  refine ⟨Z, hZsub, hZcard, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := hZcov (ball_subset_closedBall hx)
  refine ⟨z, hz, mem_ball.2 (lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff hρ.le).1 ?_)
    (by linarith))⟩
  rw [← edist_dist]
  exact hxz

/-- **Weak Harnack inequalities on small balls give one on a large ball.** Let `s > 0`, `C₁ > 0`
and `N > 0`. There is `C > 0`, depending only on `s`, `C₁`, `N` and the dimension, with the
following property. Let `v` be a function and `K ≥ 0`, and put `ρ = R / N`. Suppose that for
every `w ∈ closedBall x₀ R`, `v ≥ 0` almost everywhere on `B(w, 2ρ)`, `v^s` is integrable there, and

`(⨍_{B(w, 2ρ)} v^s)^{1/s} ≤ C₁ (v(x) + K)` for almost every `x ∈ B(w, 2ρ)`.

Then `v^s` is integrable on `B(x₀, R)` and

`(⨍_{B(x₀, R)} v^s)^{1/s} ≤ C (v(x) + K)` for almost every `x ∈ B(x₀, R)`.

This is how a weak Harnack inequality proved on balls small enough for a smallness condition
gives one on balls of every size. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall {s C₁ : ℝ}
    (hs : 0 < s) (hC₁ : 0 < C₁) {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ} {x₀ : E} {R K : ℝ}, 0 ≤ K →
      (∀ w ∈ closedBall x₀ R, ∀ᵐ y ∂μ.restrict (ball w (2 * (R / N))), 0 ≤ v y) →
      (∀ w ∈ closedBall x₀ R, IntegrableOn (fun y => v y ^ s) (ball w (2 * (R / N))) μ ∧
        ∀ᵐ x ∂μ.restrict (ball w (2 * (R / N))),
          (⨍ y in ball w (2 * (R / N)), v y ^ s ∂μ) ^ s⁻¹ ≤ C₁ * (v x + K)) →
      IntegrableOn (fun y => v y ^ s) (ball x₀ R) μ ∧ ∀ᵐ x ∂μ.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, v y ^ s ∂μ) ^ s⁻¹ ≤ C * (v x + K) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set C₅ : ℝ := C₁ * ((2 : ℝ) ^ Module.finrank ℝ E) ^ s⁻¹ + C₁ + 1
  have hC₅0 : 0 < C₅ := by positivity
  set M : ℝ := (1 + 2 * N) ^ Module.finrank ℝ E * (2 / N) ^ Module.finrank ℝ E with hM
  refine ⟨M ^ s⁻¹ * (C₅ ^ (2 * N) * (C₁ + 1)), by positivity, fun {v x₀ R K} hK hv0 hloc => ?_⟩
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  set ρ := R / N with hρ
  -- **The chain.** With `A w = (⨍_{B(w, 2ρ)} v^s)^{1/s}`, centres `ρ` apart give
  -- `A w + K ≤ C₅ (A w' + K)`, and `2N` such steps join any two centres.
  have hchain : ∀ z ∈ closedBall x₀ R, ∀ z' ∈ closedBall x₀ R,
      (⨍ y in ball z (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ + K ≤
        C₅ ^ (2 * N) * ((⨍ y in ball z' (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ + K) := fun z hz z' hz' =>
    le_pow_mul_of_forall_mem_closedBall hC₅0.le (by omega) (fun w hw w' hw' hww' =>
      add_le_mul_rpow_setAverage_add_of_ae_le hs (div_pos hR hN0) hC₁ hK (hv0 w' hw')
        (hloc w' hw').1 (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero, ← hρ] at hww'
          rw [dist_comm]
          linarith)) (hloc w hw).2))
      hz hz'
  -- **The cover.** At most `(1 + 2N)ⁿ` of the balls `B(z, 2ρ)` cover `B(x₀, R)`.
  obtain ⟨Z, hZsub, hZcard, hcov⟩ :=
    exists_finset_subset_closedBall_forall_mem_ball (x₀ := x₀) hR hN
  have hcovU : ball x₀ R ⊆ ⋃ z ∈ Z, ball z (2 * ρ) := fun x hx => by
    obtain ⟨z, hz, hxz⟩ := hcov x hx
    exact Set.mem_iUnion₂.2 ⟨z, hz, hxz⟩
  refine ⟨(integrableOn_finset_iUnion.2 fun z hz => (hloc z (hZsub hz)).1).mono_set hcovU, ?_⟩
  have h1 : ∀ z ∈ Z, ∀ᵐ x ∂μ.restrict (ball x₀ R), x ∈ ball z (2 * ρ) →
      0 ≤ v x ∧ (⨍ y in ball z (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ ≤ C₁ * (v x + K) := fun z hz =>
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).1
      ((hv0 z (hZsub hz)).and (hloc z (hZsub hz)).2))
  filter_upwards [(Filter.eventually_all_finset Z).2 h1, ae_restrict_mem measurableSet_ball]
    with x hx hxB
  obtain ⟨z', hz', hxz'⟩ := hcov x hxB
  obtain ⟨hx0, hA'⟩ := hx z' hz' hxz'
  -- Every net ball is joined by the chain to `B(z', 2ρ)`, which contains `x`.
  have hAz : ∀ z ∈ Z, (⨍ y in ball z (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ ≤
      C₅ ^ (2 * N) * (C₁ + 1) * (v x + K) := fun z hz =>
    calc (⨍ y in ball z (2 * ρ), v y ^ s ∂μ) ^ s⁻¹
        ≤ C₅ ^ (2 * N) * ((⨍ y in ball z' (2 * ρ), v y ^ s ∂μ) ^ s⁻¹ + K) :=
          (le_add_of_nonneg_right hK).trans (hchain z (hZsub hz) z' (hZsub hz'))
      _ ≤ C₅ ^ (2 * N) * (C₁ + 1) * (v x + K) := by
          rw [mul_assoc]
          gcongr
          nlinarith
  refine (rpow_setAverage_rpow_le_of_subset_biUnion hs hR (by positivity) (by positivity) hcovU
    (fun z hz => hv0 z (hZsub hz)) (fun z hz => (hloc z (hZsub hz)).1) hAz).trans ?_
  rw [show 2 * ρ / R = 2 / N by rw [hρ]; field_simp, ← mul_assoc, hM]
  gcongr

end WeakHarnack

end TauCeti
