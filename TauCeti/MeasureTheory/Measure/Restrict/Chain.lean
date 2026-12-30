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
import TauCeti.Analysis.Normed.Module.Convex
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
* `IsPreconnected.exists_ae_ae_le_mul_of_locally`: comparisons on a neighbourhood of every point
  of a preconnected set `U`, uniform over a family of functions nonnegative on a compact
  `K ⊆ U`, give one comparison on `K`, with a constant uniform over the family.
* `IsPreconnected.exists_ae_setIntegral_le_mul_of_locally`: average-to-infimum bounds
  `∫_V f ≤ C f(x)` on a neighbourhood `V` of every point of a preconnected set `U`, uniform over a
  family of nonnegative functions, give one on every compact `K ⊆ U`.
* `IsPreconnected.exists_ae_ae_le_mul_add_of_locally` and
  `IsPreconnected.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_locally`: the same for Harnack
  inequalities `f(y) ≤ C (f(x) + N)` and weak Harnack inequalities
  `(⨍_V f^s)^{1/s} ≤ C (f(x) + N)` with an additive term `N ≥ 0`, as produced by a right-hand side.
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
(`TauCeti.exists_finset_subset_closedBall_forall_dist_le`), which bounds its mean by theirs.

Without explicit constants the same argument runs over any preconnected set: overlapping
neighbourhoods have comparable integrals, since each is bounded by the values of the function on
the overlap, and a compact set is covered by finitely many of them. An additive term `N`
is absorbed by applying this to `(v + N)^s`.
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
normed space, and let `r < m ρ`. If for every `z ∈ closedBall x₀ r` almost every
`x, y ∈ B(z, ρ)` satisfy `f y ≤ C * f x`, with `C ≥ 0`, then almost every `x, y ∈ B(x₀, r)`
satisfy `f y ≤ C ^ (2 * m + 2) * f x`. -/
theorem ae_ae_le_pow_mul_of_forall_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → ℝ} {x₀ : E} {r ρ : ℝ} {m : ℕ} (hC : 0 ≤ C) (hmρ : r < m * ρ)
    (h : ∀ z ∈ closedBall x₀ r, ∀ᵐ x ∂μ.restrict (ball z ρ), ∀ᵐ y ∂μ.restrict (ball z ρ),
      f y ≤ C * f x) :
    ∀ᵐ x ∂μ.restrict (ball x₀ r), ∀ᵐ y ∂μ.restrict (ball x₀ r), f y ≤ C ^ (2 * m + 2) * f x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hρ : 0 < ρ := pos_of_mul_pos_right (hr.trans hmρ) m.cast_nonneg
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

/-- One link of the chain of `IsPreconnected.exists_ae_setIntegral_le_mul_of_locally`: if the
integral of `f` over `A` is at most `C f(x)` for almost every `x ∈ A`, and `S ⊆ A ∩ B` has finite
positive measure, then `∫_A f ≤ (C / μ(S)) ∫_B f`. -/
private theorem setIntegral_le_div_mul_setIntegral_of_ae_le {S : Set X} (hC : 0 ≤ C)
    (hSA : S ⊆ A) (hSB : S ⊆ B) (hS₀ : μ S ≠ 0) (hS : μ S ≠ ⊤) (hB : IntegrableOn f B μ)
    (hf₀ : ∀ᵐ x ∂μ.restrict B, 0 ≤ f x) (h : ∀ᵐ x ∂μ.restrict A, ∫ y in A, f y ∂μ ≤ C * f x) :
    ∫ y in A, f y ∂μ ≤ C / μ.real S * ∫ y in B, f y ∂μ := by
  have hS' : 0 < μ.real S := ENNReal.toReal_pos hS₀ hS
  rw [div_mul_eq_mul_div, le_div_iff₀ hS']
  calc (∫ y in A, f y ∂μ) * μ.real S = ∫ _ in S, (∫ y in A, f y ∂μ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in S, C * f x ∂μ := integral_mono_ae (integrableOn_const hS)
        ((hB.mono_set hSB).const_mul C) (ae_restrict_of_ae_restrict_of_subset hSA h)
    _ = C * ∫ x in S, f x ∂μ := integral_const_mul _ _
    _ ≤ C * ∫ x in B, f x ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hB hf₀ (.of_forall hSB)) hC

/-- For `s, x, y ≥ 0`, `(x + y)^s ≤ 2^s (x^s + y^s)`. -/
private theorem add_rpow_le_two_rpow_mul {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (x + y) ^ s ≤ 2 ^ s * (x ^ s + y ^ s) := by
  have hmax : 0 ≤ max x y := le_max_of_le_left hx
  calc (x + y) ^ s ≤ (2 * max x y) ^ s :=
        Real.rpow_le_rpow (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y]) hs
    _ = 2 ^ s * max x y ^ s := Real.mul_rpow zero_le_two hmax
    _ ≤ 2 ^ s * (x ^ s + y ^ s) := by
        gcongr
        rcases max_choice x y with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg hy s)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg hx s)

/-- If `v, N ≥ 0` and `v^s` is integrable on a set `B` of finite measure, then so is
`(v + N)^s`. -/
private theorem integrableOn_add_rpow {v : X → ℝ} {B : Set X} {s N : ℝ} (hs : 0 < s) (hN : 0 ≤ N)
    (hB : μ B ≠ ⊤) (hv₀ : ∀ᵐ x ∂μ.restrict B, 0 ≤ v x)
    (hint : IntegrableOn (fun x => v x ^ s) B μ) :
    IntegrableOn (fun x => (v x + N) ^ s) B μ := by
  -- `v = (v^s)^{1/s}` is measurable.
  have hv : AEMeasurable v (μ.restrict B) :=
    (hint.aestronglyMeasurable.aemeasurable.pow_const s⁻¹).congr
      (hv₀.mono fun x hx => Real.rpow_rpow_inv hx hs.ne')
  refine Integrable.mono' ((hint.add (integrableOn_const (C := N ^ s) hB)).const_mul (2 ^ s))
    ((hv.add_const N).pow_const s).aestronglyMeasurable ?_
  filter_upwards [hv₀] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg hx hN) s)]
  exact add_rpow_le_two_rpow_mul hx hN hs.le

/-- The shift by `N` in a weak Harnack inequality. Let `v ≥ 0` on a set `B` of finite positive
measure, let `0 ≤ N ≤ t` and suppose that `(⨍_B v^s)^{1/s} ≤ P t`. Then
`∫_B (v + N)^s ≤ 2^s μ(B) (P^s + 1) t^s`. -/
private theorem setIntegral_add_rpow_le {v : X → ℝ} {B : Set X} {s N P t : ℝ} (hs : 0 < s)
    (hN : 0 ≤ N) (hNt : N ≤ t) (hP : 0 ≤ P) (hB₀ : μ B ≠ 0) (hB : μ B ≠ ⊤)
    (hv₀ : ∀ᵐ x ∂μ.restrict B, 0 ≤ v x) (hint : IntegrableOn (fun x => v x ^ s) B μ)
    (h : (⨍ x in B, v x ^ s ∂μ) ^ s⁻¹ ≤ P * t) :
    ∫ x in B, (v x + N) ^ s ∂μ ≤ 2 ^ s * μ.real B * (P ^ s + 1) * t ^ s := by
  have ht : 0 ≤ t := hN.trans hNt
  have hB' : 0 < μ.real B := ENNReal.toReal_pos hB₀ hB
  -- The integral of `v^s` is `μ(B)` times its mean, which is at most `(P t)^s`.
  have hmean : ∫ x in B, v x ^ s ∂μ ≤ μ.real B * (P ^ s * t ^ s) := by
    have h₀ : 0 ≤ ⨍ x in B, v x ^ s ∂μ :=
      average_nonneg_of_ae (hv₀.mono fun x hx => Real.rpow_nonneg hx s)
    rw [Real.rpow_inv_le_iff_of_pos h₀ (mul_nonneg hP ht) hs, Real.mul_rpow hP ht, setAverage_eq,
      smul_eq_mul, inv_mul_le_iff₀ hB'] at h
    exact h
  calc ∫ x in B, (v x + N) ^ s ∂μ ≤ ∫ x in B, 2 ^ s * (v x ^ s + N ^ s) ∂μ :=
        integral_mono_ae (integrableOn_add_rpow hs hN hB hv₀ hint)
          ((hint.add (integrableOn_const hB)).const_mul _)
          (hv₀.mono fun x hx => add_rpow_le_two_rpow_mul hx hN hs.le)
    _ = 2 ^ s * (∫ x in B, v x ^ s ∂μ + μ.real B * N ^ s) := by
        rw [integral_const_mul, integral_add hint (integrableOn_const hB), setIntegral_const,
          smul_eq_mul]
    _ ≤ 2 ^ s * (μ.real B * (P ^ s * t ^ s) + μ.real B * t ^ s) := by
        gcongr
    _ = 2 ^ s * μ.real B * (P ^ s + 1) * t ^ s := by ring

/-- Undoing the shift by `N` in a weak Harnack inequality: if `v, N ≥ 0` and
`∫_K (v + N)^s ≤ C t^s`, then `(⨍_K v^s)^{1/s} ≤ (C / μ(K))^{1/s} t`. -/
private theorem setAverage_rpow_rpow_inv_le_of_setIntegral_add_rpow_le {v : X → ℝ} {K : Set X}
    {s N C t : ℝ} (hs : 0 < s) (hN : 0 ≤ N) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hv₀ : ∀ᵐ x ∂μ.restrict K, 0 ≤ v x) (hint' : IntegrableOn (fun x => v x ^ s) K μ)
    (hint : IntegrableOn (fun x => (v x + N) ^ s) K μ)
    (h : ∫ x in K, (v x + N) ^ s ∂μ ≤ C * t ^ s) :
    (⨍ x in K, v x ^ s ∂μ) ^ s⁻¹ ≤ ((μ.real K)⁻¹ * C) ^ s⁻¹ * t := by
  have hmean₀ : 0 ≤ ⨍ x in K, v x ^ s ∂μ :=
    average_nonneg_of_ae (hv₀.mono fun x hx => Real.rpow_nonneg hx s)
  have hc : 0 ≤ (μ.real K)⁻¹ * C := by positivity
  rw [Real.rpow_inv_le_iff_of_pos hmean₀ (by positivity) hs, Real.mul_rpow (by positivity) ht,
    Real.rpow_inv_rpow hc hs.ne', setAverage_eq, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (integral_mono_ae hint' hint ?_) h) (by positivity)
  exact hv₀.mono fun x hx => Real.rpow_le_rpow hx (le_add_of_nonneg_right hN) hs.le

section Preconnected

variable [TopologicalSpace X] [μ.IsOpenPosMeasure]

open scoped Topology

/-- Comparisons on the neighbourhoods `V z` of the points `z` of a preconnected set `U`,
uniform over a family of functions, propagate to a comparison between any two of these
neighbourhoods. -/
private theorem exists_ae_ae_le_mul_of_isPreconnected {ι : Type*} {U : Set X} {g : ι → X → ℝ}
    {V : X → Set X} {C : X → ℝ} (hU : IsPreconnected U) (hV : ∀ z ∈ U, V z ∈ 𝓝 z)
    (hC : ∀ z ∈ U, 0 ≤ C z)
    (h : ∀ z ∈ U, ∀ i, ∀ᵐ x ∂μ.restrict (V z), ∀ᵐ y ∂μ.restrict (V z), g i y ≤ C z * g i x)
    {z w : X} (hz : z ∈ U) (hw : w ∈ U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ∀ᵐ x ∂μ.restrict (V z), ∀ᵐ y ∂μ.restrict (V w), g i y ≤ c * g i x := by
  -- `P z w`: one constant compares almost every value on `V z` with almost every value on `V w`.
  let P : X → X → Prop := fun z w => ∃ c : ℝ, 0 ≤ c ∧
    ∀ i, ∀ᵐ x ∂μ.restrict (V z), ∀ᵐ y ∂μ.restrict (V w), g i y ≤ c * g i x
  refine hU.induction₂' P (fun z hz => ?_) ?_ hz hw
  · -- A point `w` near `z` is compared with `z` through `V z ∩ V w`, a neighbourhood of `w`.
    filter_upwards [nhdsWithin_le_nhds (interior_mem_nhds.2 (hV z hz)), self_mem_nhdsWithin]
      with w hw hwU
    have hI : μ (V z ∩ V w) ≠ 0 := (Measure.measure_pos_of_mem_nhds μ
      (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hw) (hV w hwU))).ne'
    refine ⟨⟨C w * C z, mul_nonneg (hC w hwU) (hC z hz), fun i => ?_⟩,
      ⟨C z * C w, mul_nonneg (hC z hz) (hC w hwU), fun i => ?_⟩⟩
    · exact ae_ae_le_mul_trans (hC w hwU) hI
        ((h z hz i).mono fun x hx =>
          ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hx)
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (h w hwU i))
    · exact ae_ae_le_mul_trans (hC z hz) hI
        ((h w hwU i).mono fun x hx =>
          ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hx)
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (h z hz i))
  · -- Comparisons compose through `V w`, which has positive measure.
    rintro z w v - hw - ⟨c, hc, hzw⟩ ⟨d, hd, hwv⟩
    exact ⟨d * c, mul_nonneg hd hc, fun i => ae_ae_le_mul_trans hd
      (Measure.measure_pos_of_mem_nhds μ (hV w hw)).ne' (hzw i) (hwv i)⟩

/-- **Harnack chains over a preconnected set.** Let `μ` be positive on nonempty open sets, let
`U` be preconnected and let `K ⊆ U` be compact. Let `g i` be a family of functions, each
nonnegative almost everywhere on `K`. Suppose that every point of `U` has a neighbourhood `V` and
a constant `C ≥ 0` such that, for every `i`, almost every `x, y ∈ V` satisfy
`g i y ≤ C * g i x`. Then a single constant `C > 0` works on `K`: for every `i`, almost every
`x, y ∈ K` satisfy `g i y ≤ C * g i x`. -/
theorem _root_.IsPreconnected.exists_ae_ae_le_mul_of_locally {ι : Type*} {U K : Set X}
    {g : ι → X → ℝ} (hU : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ i, ∀ᵐ x ∂μ.restrict K, 0 ≤ g i x)
    (hloc : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ᵐ x ∂μ.restrict V, ∀ᵐ y ∂μ.restrict V, g i y ≤ C * g i x) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ᵐ x ∂μ.restrict K, ∀ᵐ y ∂μ.restrict K, g i y ≤ C * g i x := by
  choose! V hV C hC h using hloc
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, one_pos, fun i => by simp⟩
  -- Every point of `U` is compared with the base point `z₀`, in both directions.
  choose! b hb hbP using fun w (hw : w ∈ U) =>
    exists_ae_ae_le_mul_of_isPreconnected hU hV hC h (hKU hz₀) hw
  choose! a ha haP using fun w (hw : w ∈ U) =>
    exists_ae_ae_le_mul_of_isPreconnected hU hV hC h hw (hKU hz₀)
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V fun w hw => hV w (hKU hw)
  have htU : ∀ w ∈ t, w ∈ U := fun w hw => hKU (htK w hw)
  set M := (∑ w ∈ t, b w) * ∑ w ∈ t, a w
  have hb₀ : 0 ≤ ∑ w ∈ t, b w := Finset.sum_nonneg fun v hv => hb v (htU v hv)
  have hM : ∀ w ∈ t, ∀ w' ∈ t, b w' * a w ≤ M + 1 := fun w hw w' hw' =>
    (mul_le_mul (Finset.single_le_sum (fun v hv => hb v (htU v hv)) hw')
      (Finset.single_le_sum (fun v hv => ha v (htU v hv)) hw) (ha w (htU w hw)) hb₀).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨M + 1, add_pos_of_nonneg_of_pos
    (mul_nonneg hb₀ (Finset.sum_nonneg fun v hv => ha v (htU v hv))) one_pos, fun i => ?_⟩
  -- Any two sets `V w`, `V w'` of the finite cover are compared through `V z₀`.
  have hcover : ∀ᵐ x ∂μ.restrict (⋃ w ∈ t, V w), 0 ≤ g i x →
      ∀ᵐ y ∂μ.restrict (⋃ w ∈ t, V w), g i y ≤ (M + 1) * g i x := by
    rw [ae_restrict_biUnion_finset_iff]
    intro w hw
    filter_upwards [(Filter.eventually_all_finset t).2 fun w' hw' =>
      ae_ae_le_mul_trans (hb w' (htU w' hw'))
        (Measure.measure_pos_of_mem_nhds μ (hV z₀ (hKU hz₀))).ne' (haP w (htU w hw) i)
        (hbP w' (htU w' hw') i)] with x hx hx0
    rw [ae_restrict_biUnion_finset_iff]
    intro w' hw'
    filter_upwards [hx w' hw'] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right (hM w hw w' hw') hx0)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKt hcover, hg i] with x hx hx0
  exact ae_restrict_of_ae_restrict_of_subset hKt (hx hx0)

/-- **Chaining affine comparisons over a preconnected set.** This is the form of
`IsPreconnected.exists_ae_ae_le_mul_of_locally` for Harnack inequalities with a right-hand side. Let
`μ` be positive on nonempty open sets, let `U` be preconnected and let `K ⊆ U` be compact. Let `g i`
be a family of functions and `N i ≥ 0`. Suppose that every point of `U` has a neighbourhood `V` and
a constant `C ≥ 0` such that, for every `i`, `g i ≥ 0` almost everywhere on `V` and almost every
`x, y ∈ V` satisfy `g i y ≤ C * (g i x + N i)`. Then a single constant `C > 0` works on `K`: for
every `i`, almost every `x, y ∈ K` satisfy `g i y ≤ C * (g i x + N i)`.

Affine comparisons do not compose as they stand; the functions `g i + N i` satisfy homogeneous
ones, which do. -/
theorem _root_.IsPreconnected.exists_ae_ae_le_mul_add_of_locally {ι : Type*} {U K : Set X}
    {g : ι → X → ℝ} {N : ι → ℝ} (hU : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hN : ∀ i, 0 ≤ N i)
    (hloc : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∀ᵐ x ∂μ.restrict V, 0 ≤ g i x) ∧
      ∀ᵐ x ∂μ.restrict V, ∀ᵐ y ∂μ.restrict V, g i y ≤ C * (g i x + N i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ᵐ x ∂μ.restrict K, ∀ᵐ y ∂μ.restrict K,
      g i y ≤ C * (g i x + N i) := by
  choose! V hV C hC hg₀ h using hloc
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V fun w hw => hV w (hKU hw)
  have hgK : ∀ i, ∀ᵐ x ∂μ.restrict K, 0 ≤ g i x + N i := fun i => by
    refine ae_restrict_of_ae_restrict_of_subset hKt ?_
    rw [ae_restrict_biUnion_finset_iff]
    exact fun w hw => (hg₀ w (hKU (htK w hw)) i).mono fun x hx => add_nonneg hx (hN i)
  obtain ⟨c, hc, hKc⟩ := hU.exists_ae_ae_le_mul_of_locally (μ := μ) (g := fun i x => g i x + N i)
    hK hKU hgK fun z hz => ⟨V z, hV z hz, C z + 1, add_nonneg (hC z hz) zero_le_one, fun i => by
      filter_upwards [h z hz i, hg₀ z hz i] with x hx hx₀
      filter_upwards [hx] with y hy
      linarith⟩
  exact ⟨c, hc, fun i => (hKc i).mono fun x hx => hx.mono fun y hy =>
    (le_add_of_nonneg_right (hN i)).trans hy⟩

/-- Average-to-infimum bounds on the neighbourhoods `V z` of the points `z` of a preconnected set
`U`, uniform over a family of functions, make the integrals over any two of these neighbourhoods
comparable. -/
private theorem exists_setIntegral_le_mul_of_isPreconnected [IsLocallyFiniteMeasure μ]
    {ι : Type*} {U : Set X} {g : ι → X → ℝ} {V : X → Set X} {C : X → ℝ} (hU : IsPreconnected U)
    (hV : ∀ z ∈ U, V z ∈ 𝓝 z) (hC : ∀ z ∈ U, 0 ≤ C z)
    (hint : ∀ z ∈ U, ∀ i, IntegrableOn (g i) (V z) μ)
    (hg₀ : ∀ z ∈ U, ∀ i, ∀ᵐ x ∂μ.restrict (V z), 0 ≤ g i x)
    (h : ∀ z ∈ U, ∀ i, ∀ᵐ x ∂μ.restrict (V z), ∫ y in V z, g i y ∂μ ≤ C z * g i x)
    {z w : X} (hz : z ∈ U) (hw : w ∈ U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ∫ y in V z, g i y ∂μ ≤ c * ∫ y in V w, g i y ∂μ := by
  refine hU.induction₂' (fun z w => ∃ c : ℝ, 0 ≤ c ∧
    ∀ i, ∫ y in V z, g i y ∂μ ≤ c * ∫ y in V w, g i y ∂μ) (fun z hz => ?_) ?_ hz hw
  · -- For `w` near `z`, both integrals are compared on a subset of `V z ∩ V w`.
    filter_upwards [nhdsWithin_le_nhds (interior_mem_nhds.2 (hV z hz)), self_mem_nhdsWithin]
      with w hw hwU
    obtain ⟨T, hT, hTfin⟩ := μ.finiteAt_nhds w
    have hS₀ : μ (V z ∩ V w ∩ T) ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (Filter.inter_mem
      (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hw) (hV w hwU)) hT)).ne'
    have hS : μ (V z ∩ V w ∩ T) ≠ ⊤ := ((measure_mono Set.inter_subset_right).trans_lt hTfin).ne
    have hSz : V z ∩ V w ∩ T ⊆ V z := fun x hx => hx.1.1
    have hSw : V z ∩ V w ∩ T ⊆ V w := fun x hx => hx.1.2
    exact ⟨⟨_, div_nonneg (hC z hz) measureReal_nonneg, fun i =>
        setIntegral_le_div_mul_setIntegral_of_ae_le (hC z hz) hSz hSw hS₀ hS (hint w hwU i)
          (hg₀ w hwU i) (h z hz i)⟩,
      ⟨_, div_nonneg (hC w hwU) measureReal_nonneg, fun i =>
        setIntegral_le_div_mul_setIntegral_of_ae_le (hC w hwU) hSw hSz hS₀ hS (hint z hz i)
          (hg₀ z hz i) (h w hwU i)⟩⟩
  · rintro z w v - - - ⟨c, hc, hzw⟩ ⟨d, hd, hwv⟩
    refine ⟨c * d, mul_nonneg hc hd, fun i => (hzw i).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwv i) hc

/-- **Chaining integral bounds over a preconnected set.** Let `μ` be locally finite and positive on
nonempty open sets, let `U` be preconnected and let `K ⊆ U` be compact. Let `g i` be a family of
functions. Suppose that every point of `U` has a neighbourhood `V` and a constant `C ≥ 0` such
that, for every `i`, `g i` is integrable and nonnegative almost everywhere on `V` and almost every
`x ∈ V` satisfies `∫_V g i ≤ C * g i x`. Then a single constant `C > 0` works on `K`: for every
`i`, `g i` is integrable on `K` and almost every `x ∈ K` satisfies `∫_K g i ≤ C * g i x`.

This is how a weak Harnack inequality on small balls gives one on compact subsets of a connected
open set: it is applied to a power of the solution. The pairwise version is
`IsPreconnected.exists_ae_ae_le_mul_of_locally`. -/
theorem _root_.IsPreconnected.exists_ae_setIntegral_le_mul_of_locally [IsLocallyFiniteMeasure μ]
    {ι : Type*} {U K : Set X} {g : ι → X → ℝ} (hU : IsPreconnected U) (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hloc : ∀ z ∈ U, ∃ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, IntegrableOn (g i) V μ ∧
      (∀ᵐ x ∂μ.restrict V, 0 ≤ g i x) ∧ ∀ᵐ x ∂μ.restrict V, ∫ y in V, g i y ∂μ ≤ C * g i x) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, IntegrableOn (g i) K μ ∧
      ∀ᵐ x ∂μ.restrict K, ∫ y in K, g i y ∂μ ≤ C * g i x := by
  choose! V hV C hC hint hg₀ h using hloc
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, one_pos, fun i => by simp⟩
  choose! c hc hP using fun z (hz : z ∈ U) w (hw : w ∈ U) =>
    exists_setIntegral_le_mul_of_isPreconnected hU hV hC hint hg₀ h hz hw
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V fun w hw => hV w (hKU hw)
  have htU : ∀ w ∈ t, w ∈ U := fun w hw => hKU (htK w hw)
  -- Any two sets of the finite cover are compared through `V z₀`.
  set M := ∑ w ∈ t, c w z₀
  set N := ∑ w ∈ t, c z₀ w * C w
  have hM : 0 ≤ M := Finset.sum_nonneg fun w hw => hc w (htU w hw) z₀ (hKU hz₀)
  have hN' : ∀ w ∈ t, 0 ≤ c z₀ w * C w := fun w hw =>
    mul_nonneg (hc z₀ (hKU hz₀) w (htU w hw)) (hC w (htU w hw))
  have hN : 0 ≤ N := Finset.sum_nonneg hN'
  refine ⟨M * N + 1, by positivity, fun i => ⟨(integrableOn_finset_iUnion.2 fun w hw =>
    hint w (htU w hw) i).mono_set hKt, ae_restrict_of_ae_restrict_of_subset hKt ?_⟩⟩
  have hsum : ∫ y in K, g i y ∂μ ≤ M * ∫ y in V z₀, g i y ∂μ := by
    refine (setIntegral_le_sum_setIntegral_of_subset_biUnion hKt
      (fun w hw => hint w (htU w hw) i) ?_).trans ?_
    · rw [ae_restrict_biUnion_finset_iff]
      exact fun w hw => hg₀ w (htU w hw) i
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun w hw => hP w (htU w hw) z₀ (hKU hz₀) i
  rw [ae_restrict_biUnion_finset_iff]
  intro w hw
  filter_upwards [h w (htU w hw) i, hg₀ w (htU w hw) i] with x hx hx₀
  calc ∫ y in K, g i y ∂μ ≤ M * (c z₀ w * (C w * g i x)) := hsum.trans <|
        mul_le_mul_of_nonneg_left ((hP z₀ (hKU hz₀) w (htU w hw) i).trans
          (mul_le_mul_of_nonneg_left hx (hc z₀ (hKU hz₀) w (htU w hw)))) hM
    _ = M * (c z₀ w * C w) * g i x := by ring
    _ ≤ (M * N + 1) * g i x := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Finset.single_le_sum hN' hw) hM).trans
          (le_add_of_nonneg_right zero_le_one)) hx₀

/-- **Weak Harnack inequalities near every point of a connected set give one on compact subsets.**
Let `μ` be locally finite and positive on nonempty open sets, let `U` be preconnected, let `K ⊆ U`
be compact and let `s > 0`. Let `v i` be a family of functions and `N i ≥ 0`. Suppose that every
point of `U` has a neighbourhood `V` of finite measure and a constant `C ≥ 0` such that, for every
`i`, `v i ≥ 0` almost everywhere on `V`, `(v i)^s` is integrable there, and

`(⨍_V (v i)^s)^{1/s} ≤ C (v i x + N i)` for almost every `x ∈ V`.

Then a single constant `C > 0` works on `K`: for every `i`, `(v i)^s` is integrable on `K` and
`(⨍_K (v i)^s)^{1/s} ≤ C (v i x + N i)` for almost every `x ∈ K`.

For balls in a normed space, with an explicit constant, see
`TauCeti.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_forall_mem_closedBall`. -/
theorem _root_.IsPreconnected.exists_ae_setAverage_rpow_rpow_inv_le_mul_add_of_locally
    [IsLocallyFiniteMeasure μ] {ι : Type*} {U K : Set X} {v : ι → X → ℝ} {N : ι → ℝ} {s : ℝ}
    (hs : 0 < s) (hU : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U) (hN : ∀ i, 0 ≤ N i)
    (hloc : ∀ z ∈ U, ∃ V ∈ 𝓝 z, μ V ≠ ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (∀ᵐ x ∂μ.restrict V, 0 ≤ v i x) ∧ IntegrableOn (fun x => v i x ^ s) V μ ∧
        ∀ᵐ x ∂μ.restrict V, (⨍ y in V, v i y ^ s ∂μ) ^ s⁻¹ ≤ C * (v i x + N i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, IntegrableOn (fun x => v i x ^ s) K μ ∧
      ∀ᵐ x ∂μ.restrict K, (⨍ y in K, v i y ^ s ∂μ) ^ s⁻¹ ≤ C * (v i x + N i) := by
  choose! V hV hVfin C hC hv₀ hint h using hloc
  -- On each neighbourhood, `(v i + N i)^s` satisfies a homogeneous bound.
  obtain ⟨c, hc, hKc⟩ := hU.exists_ae_setIntegral_le_mul_of_locally (μ := μ)
    (g := fun i x => (v i x + N i) ^ s) hK hKU fun z hz => ⟨V z, hV z hz,
      2 ^ s * μ.real (V z) * (C z ^ s + 1), by have := hC z hz; positivity, fun i =>
      ⟨integrableOn_add_rpow hs (hN i) (hVfin z hz) (hv₀ z hz i) (hint z hz i),
        (hv₀ z hz i).mono fun x hx => Real.rpow_nonneg (add_nonneg hx (hN i)) s, by
          filter_upwards [h z hz i, hv₀ z hz i] with x hx hx₀
          exact setIntegral_add_rpow_le hs (hN i) (le_add_of_nonneg_left hx₀) (hC z hz)
            (Measure.measure_pos_of_mem_nhds μ (hV z hz)).ne' (hVfin z hz) (hv₀ z hz i)
            (hint z hz i) hx⟩⟩
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover V fun w hw => hV w (hKU hw)
  refine ⟨((μ.real K)⁻¹ * c) ^ s⁻¹ + 1, by positivity, fun i => ?_⟩
  have hvK : ∀ᵐ x ∂μ.restrict K, 0 ≤ v i x := by
    refine ae_restrict_of_ae_restrict_of_subset hKt ?_
    rw [ae_restrict_biUnion_finset_iff]
    exact fun w hw => hv₀ w (hKU (htK w hw)) i
  have hintK : IntegrableOn (fun x => v i x ^ s) K μ := (integrableOn_finset_iUnion.2 fun w hw =>
    hint w (hKU (htK w hw)) i).mono_set hKt
  refine ⟨hintK, ?_⟩
  filter_upwards [(hKc i).2, hvK] with x hx hx₀
  have hx' := add_nonneg hx₀ (hN i)
  exact (setAverage_rpow_rpow_inv_le_of_setIntegral_add_rpow_le hs (hN i) hc.le hx' hvK hintK
    (hKc i).1 hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx')

end Preconnected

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
  obtain ⟨Z, hZsub, hZcard, hcov'⟩ :=
    exists_finset_subset_closedBall_forall_dist_le (y := x₀) hR.le (div_pos hR hN0)
  have h2N : 2 * R / (R / N) = 2 * N := by field_simp
  rw [h2N] at hZcard
  have hcov : ∀ x ∈ ball x₀ R, ∃ z ∈ Z, x ∈ ball z (2 * ρ) := fun x hx =>
    (hcov' x (ball_subset_closedBall hx)).imp fun z ⟨hz, hxz⟩ =>
      ⟨hz, mem_ball.2 (hxz.trans_lt (by linarith [div_pos hR hN0]))⟩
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
  refine (setAverage_rpow_rpow_inv_le_of_subset_biUnion hs hR hcovU
    (fun z hz => hv0 z (hZsub hz)) (fun z hz => (hloc z (hZsub hz)).1) hAz).trans ?_
  have h2ρ : 2 * ρ / R = 2 / N := by rw [hρ]; field_simp
  rw [h2ρ, ← mul_assoc, hM]
  gcongr

end WeakHarnack

end TauCeti
