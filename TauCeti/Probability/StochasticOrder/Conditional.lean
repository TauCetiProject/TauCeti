/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Truncation
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# Conditional characterisations of the likelihood ratio and hazard rate orders

For finite measures `μ, ν` on `ℝ` and a measurable set `s` of positive mass under both, the
conditional laws `μ[|s]` and `ν[|s]` are probability measures. This file shows that the likelihood
ratio order and the hazard rate order are the usual stochastic order `cdf ν[|s] ≤ cdf μ[|s]` of
conditional laws, for all measurable `s` and for the right half-lines `s = Ioi t` respectively.

## Main results

* `TauCeti.cdf_cond_le_cdf_cond_iff`: the usual order of two conditional laws at `x`, in
  cross-multiplied form.
* `TauCeti.likelihoodRatioLE_iff_cond`: `μ ≤lr ν` exactly when `μ[|s] ≤st ν[|s]` for every
  measurable `s` with `μ s ≠ 0` and `ν s ≠ 0`.
* `TauCeti.hazardRateLE_iff_cond_Ioi`: `μ ≤hr ν` exactly when the residual lives at every
  threshold `t` are ordered, `μ[|Ioi t] ≤st ν[|Ioi t]`, wherever both are defined.

## Implementation notes

Comparing the conditional distribution functions at `x` is, after cross-multiplication, the
inequality defining the likelihood ratio order for the pair `s ∩ Iic x` below `s ∩ Ioi x`. For the
converse, a pair `s` below `t` is separated by `a = sSup s`: either `s ⊆ Iic a` and `t ⊆ Ioi a`,
which is one cut of `s ∪ t`; or `s ⊆ Iio a` and `t ⊆ Ici a`, a limit of the cuts at points
increasing to `a`; or `a` is a common point of `s` and `t`, and the inequality is the sum of the
three inequalities for the pieces `s \ {a}`, `{a}` and `t \ {a}`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007: (1.B.7), p. 17, and
  Theorem 1.C.6, p. 45.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The usual order of two conditional laws at a point, cross-multiplied: it compares the masses
of the two pieces of `s` cut at `x`. -/
theorem cdf_cond_le_cdf_cond_iff {s : Set ℝ} (hμs : μ s ≠ 0) (hνs : ν s ≠ 0) (x : ℝ) :
    cdf (ν[|s]) x ≤ cdf (μ[|s]) x ↔
      μ.real (s ∩ Ioi x) * ν.real (s ∩ Iic x) ≤ μ.real (s ∩ Iic x) * ν.real (s ∩ Ioi x) := by
  have hsplit (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      ρ.real s = ρ.real (s ∩ Iic x) + ρ.real (s ∩ Ioi x) := by
    rw [← measureReal_inter_add_sdiff (μ := ρ) (s := s) measurableSet_Iic, sdiff_eq, compl_Iic]
  have hpos (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρs : ρ s ≠ 0) : 0 < ρ.real s :=
    measureReal_nonneg.lt_of_ne (Ne.symm ((measureReal_ne_zero_iff (μ := ρ)).2 hρs))
  rw [Measure.cdf_cond μ hμs, Measure.cdf_cond ν hνs, div_le_div_iff₀ (hpos ν hνs) (hpos μ hμs),
    hsplit μ, hsplit ν]
  constructor <;> intro h <;> nlinarith

section LikelihoodRatio

/-- The cut form of the conditional usual order, for every measurable set, including those of zero
mass under `μ` or `ν`. -/
private theorem cut_le_of_cond
    (h : ∀ s : Set ℝ, MeasurableSet s → μ s ≠ 0 → ν s ≠ 0 → ∀ x, cdf (ν[|s]) x ≤ cdf (μ[|s]) x)
    {u : Set ℝ} (hu : MeasurableSet u) (x : ℝ) :
    μ.real (u ∩ Ioi x) * ν.real (u ∩ Iic x) ≤ μ.real (u ∩ Iic x) * ν.real (u ∩ Ioi x) := by
  by_cases hμu : μ u = 0
  · rw [(measureReal_eq_zero_iff (μ := μ)).2 (measure_mono_null inter_subset_left hμu), zero_mul]
    positivity
  by_cases hνu : ν u = 0
  · rw [(measureReal_eq_zero_iff (μ := ν)).2 (measure_mono_null inter_subset_left hνu), mul_zero]
    positivity
  exact (cdf_cond_le_cdf_cond_iff hμu hνu x).1 (h u hu hμu hνu x)

/-- A pair `s ⊆ Iic a` below `t ⊆ Ioi a` satisfies the likelihood ratio inequality: it is the cut
of `s ∪ t` at `a`. -/
private theorem le_of_cond_of_subset_Iic_of_subset_Ioi
    (h : ∀ s : Set ℝ, MeasurableSet s → μ s ≠ 0 → ν s ≠ 0 → ∀ x, cdf (ν[|s]) x ≤ cdf (μ[|s]) x)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) {a : ℝ} (hsa : s ⊆ Iic a)
    (hta : t ⊆ Ioi a) : μ.real t * ν.real s ≤ μ.real s * ν.real t := by
  have h₁ : (s ∪ t) ∩ Iic a = s := by
    rw [union_inter_distrib_right, inter_eq_left.2 hsa,
      (disjoint_left.2 fun y hy hy' ↦ not_lt_of_ge hy' (hta hy)).inter_eq, union_empty]
  have h₂ : (s ∪ t) ∩ Ioi a = t := by
    rw [union_inter_distrib_right, inter_eq_left.2 hta,
      (disjoint_left.2 fun y hy hy' ↦ not_lt_of_ge (hsa hy) hy').inter_eq, empty_union]
  simpa [h₁, h₂] using cut_le_of_cond h (hs.union ht) a

/-- A pair `s ⊆ Iio a` below `t ⊆ Ici a` satisfies the likelihood ratio inequality, as the limit
of the inequalities for `s ∩ Iic (a - 1 / (n + 1))` below `t`. -/
private theorem le_of_cond_of_subset_Iio_of_subset_Ici
    (h : ∀ s : Set ℝ, MeasurableSet s → μ s ≠ 0 → ν s ≠ 0 → ∀ x, cdf (ν[|s]) x ≤ cdf (μ[|s]) x)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) {a : ℝ} (hsa : s ⊆ Iio a)
    (hta : t ⊆ Ici a) : μ.real t * ν.real s ≤ μ.real s * ν.real t := by
  set b : ℕ → ℝ := fun n ↦ a - 1 / (n + 1)
  have hb : Monotone fun n ↦ s ∩ Iic (b n) := fun m n hmn ↦
    inter_subset_inter_right _ (Iic_subset_Iic.2 (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) a))
  have hU : ⋃ n, s ∩ Iic (b n) = s := by
    rw [← inter_iUnion, inter_eq_left]
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (hsa hy))
    exact mem_iUnion.2 ⟨n, by simp only [b, mem_Iic]; linarith⟩
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun n ↦ ρ.real (s ∩ Iic (b n))) atTop (𝓝 (ρ.real s)) := by
    have := tendsto_measure_iUnion_atTop (μ := ρ) hb
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ s)).comp this
  refine le_of_tendsto_of_tendsto' ((hlim ν).const_mul _) ((hlim μ).mul_const _) fun n ↦ ?_
  refine le_of_cond_of_subset_Iic_of_subset_Ioi h (hs.inter measurableSet_Iic) ht
    inter_subset_right fun y hy ↦ ?_
  exact lt_of_lt_of_le (sub_lt_self a (by positivity)) (hta hy)

/-- **The likelihood ratio order is the usual order of all conditional laws.** For finite
measures `μ, ν` on `ℝ`, `μ ≤lr ν` exactly when `μ[|s] ≤st ν[|s]` for every measurable `s` of
positive mass under both. -/
theorem likelihoodRatioLE_iff_cond :
    LikelihoodRatioLE μ ν ↔
      ∀ s : Set ℝ, MeasurableSet s → μ s ≠ 0 → ν s ≠ 0 →
        ∀ x, cdf (ν[|s]) x ≤ cdf (μ[|s]) x := by
  rw [likelihoodRatioLE_def]
  refine ⟨fun h s hs hμs hνs x ↦ (cdf_cond_le_cdf_cond_iff hμs hνs x).2 <|
    h _ _ (hs.inter measurableSet_Iic) (hs.inter measurableSet_Ioi)
      fun y hy z hz ↦ (mem_Iic.1 hy.2).trans (mem_Ioi.1 hz.2).le, fun h s t hs ht hst ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  rcases t.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hbdd : BddAbove s := ⟨y₀, fun x hx ↦ hst x hx y₀ hy₀⟩
  set a := sSup s
  have hsa : s ⊆ Iic a := fun x hx ↦ le_csSup hbdd hx
  have hta : t ⊆ Ici a := fun y hy ↦ csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ hst x hx y hy
  by_cases hat : a ∈ t
  swap
  · exact le_of_cond_of_subset_Iic_of_subset_Ioi h hs ht hsa
      fun y hy ↦ lt_of_le_of_ne (hta hy) fun hay ↦ hat (hay ▸ hy)
  by_cases has : a ∈ s
  swap
  · exact le_of_cond_of_subset_Iio_of_subset_Ici h hs ht
      (fun x hx ↦ lt_of_le_of_ne (hsa hx) fun hxa ↦ has (hxa ▸ hx)) hta
  -- `a` is the maximum of `s` and the minimum of `t`: split it off both sets.
  have hs₀ : s \ {a} ⊆ Iio a := fun x hx ↦ lt_of_le_of_ne (hsa hx.1) hx.2
  have ht₀ : t \ {a} ⊆ Ioi a := fun y hy ↦ lt_of_le_of_ne (hta hy.1) (Ne.symm hy.2)
  have h₁ := le_of_cond_of_subset_Iio_of_subset_Ici h (hs.diff (measurableSet_singleton a))
    (measurableSet_singleton a) hs₀ (singleton_subset_iff.2 (mem_Ici.2 le_rfl))
  have h₂ := le_of_cond_of_subset_Iic_of_subset_Ioi h (measurableSet_singleton a)
    (ht.diff (measurableSet_singleton a)) (singleton_subset_iff.2 (mem_Iic.2 le_rfl)) ht₀
  have h₃ := le_of_cond_of_subset_Iic_of_subset_Ioi h (hs.diff (measurableSet_singleton a))
    (ht.diff (measurableSet_singleton a)) (hs₀.trans Iio_subset_Iic_self) ht₀
  have hsplit (ρ : Measure ℝ) [IsFiniteMeasure ρ] {u : Set ℝ} (hau : a ∈ u) :
      ρ.real u = ρ.real (u \ {a}) + ρ.real {a} := by
    rw [measureReal_sdiff (singleton_subset_iff.2 hau) (measurableSet_singleton a)]
    ring
  rw [hsplit μ hat, hsplit ν hat, hsplit μ has, hsplit ν has]
  nlinarith

end LikelihoodRatio

/-- **The hazard rate order is the usual order of the residual lives.** For finite measures
`μ, ν` on `ℝ`, `μ ≤hr ν` exactly when `μ[|Ioi t] ≤st ν[|Ioi t]` for every threshold `t` at which
both survival functions are positive. -/
theorem hazardRateLE_iff_cond_Ioi :
    HazardRateLE μ ν ↔
      ∀ t : ℝ, μ (Ioi t) ≠ 0 → ν (Ioi t) ≠ 0 → ∀ x, cdf (ν[|Ioi t]) x ≤ cdf (μ[|Ioi t]) x := by
  have hIoc (ρ : Measure ℝ) [IsFiniteMeasure ρ] {t x : ℝ} (htx : t ≤ x) :
      ρ.real (Ioi t ∩ Iic x) = ρ.real (Ioi t) - ρ.real (Ioi x) := by
    rw [Ioi_inter_Iic, ← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi htx) measurableSet_Ioi]
  have hIoi {t x : ℝ} (htx : t ≤ x) : Ioi t ∩ Ioi x = Ioi x := by
    rw [Ioi_inter_Ioi, max_eq_right htx]
  rw [hazardRateLE_def]
  constructor
  · intro h t hμt hνt x
    rw [cdf_cond_le_cdf_cond_iff hμt hνt]
    rcases le_total x t with hxt | htx
    · rw [Ioi_inter_Iic, Ioc_eq_empty (not_lt_of_ge hxt), measureReal_empty, measureReal_empty,
        mul_zero, zero_mul]
    rw [hIoc μ htx, hIoc ν htx, hIoi htx]
    nlinarith [h t x htx]
  · intro h x y hxy
    by_cases hμx : μ (Ioi x) = 0
    · rw [(measureReal_eq_zero_iff (μ := μ)).2 (measure_mono_null (Ioi_subset_Ioi hxy) hμx),
        (measureReal_eq_zero_iff (μ := μ)).2 hμx]
      simp
    by_cases hνx : ν (Ioi x) = 0
    · rw [(measureReal_eq_zero_iff (μ := ν)).2 hνx, mul_zero]
      positivity
    have := (cdf_cond_le_cdf_cond_iff hμx hνx y).1 (h x hμx hνx y)
    rw [hIoc μ hxy, hIoc ν hxy, hIoi hxy] at this
    nlinarith

end TauCeti
