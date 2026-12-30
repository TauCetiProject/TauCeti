/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Probability.BrownianMotion.Vector.Regularity
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Independence.ZeroOneLaw
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Blumenthal's zero-one law and immediate visits of Brownian motion

Let `W` be a pre-Brownian motion in a finite-dimensional real inner product space `E`. If every
`W t` is strongly measurable, then an event that belongs to the σ-algebra of the values of `W` up to
time `ε`, for every `ε > 0`, has probability zero or one. This is Blumenthal's zero-one law.

It gives a sufficient criterion for immediate visits. If `W t` lies in a measurable set with
probability at least `δ > 0` for arbitrarily small times `t > 0`, then almost surely the path visits
the set at arbitrarily small positive times. By scaling, this holds for a set of positive volume
that contains `c • y` whenever it contains `y` and `0 < c ≤ 1`, for instance an open cone with
vertex `0`. Two consequences concern domains:

* A Brownian motion started at a point of the closure of a convex set with nonempty interior visits
  the interior at arbitrarily small times. So a domain is left immediately from a boundary point
  that lies on a closed ball, or on another convex body, disjoint from the domain.
* For a vector `n ≠ 0` and a constant `M`, almost surely `M * ‖W t‖ ^ 2 < ⟪n, W t⟫` at arbitrarily
  small times `t`. So a domain is left immediately from a boundary point near which it lies on one
  side of a graph over the tangent space, if `n` is normal to that space and points to the other
  side, and the function of the graph has at most quadratic growth.

The paths of `W` need not be continuous, and the results on visits do not assume that `W t` is
strongly measurable.

## Main results

* `TauCeti.Probability.IsPreBrownian.measure_eq_zero_or_one_of_rightCont_natural`: Blumenthal's
  zero-one law.
* `TauCeti.Probability.IsPreBrownian.ae_frequently_mem_of_frequently_le_measure`: visits at
  arbitrarily small times of a set with probabilities bounded below along small times.
* `TauCeti.Probability.IsPreBrownian.ae_frequently_mem_of_smul_mem`: the case of a measurable set of
  positive volume that is closed under multiplication by `c` for `0 < c ≤ 1`.
* `TauCeti.Probability.IsPreBrownian.ae_frequently_add_mem_interior_of_convex`: the interior of a
  convex set, from a starting point in the closure of the set.
* `TauCeti.Probability.IsPreBrownian.ae_frequently_mul_sq_norm_lt_inner`: the set of `y` with
  `M * ‖y‖ ^ 2 < ⟪n, y⟫`, which for `M > 0` is an open ball with `0` on its boundary.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 2.7 for the
  zero-one law and §3.1 for the cone condition.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §2.7 and §4.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : ℝ≥0 → Ω → E}

/-- **Blumenthal's zero-one law.** Let `W` be a pre-Brownian motion in a finite-dimensional real
inner product space with strongly measurable values. Every event of the right-continuous natural
filtration at time `0` has probability zero or one. -/
theorem IsPreBrownian.measure_eq_zero_or_one_of_rightCont_natural (hW : IsPreBrownian W P)
    (hmeas : ∀ t, StronglyMeasurable (W t)) {A : Set Ω}
    (hA : MeasurableSet[(Filtration.natural W hmeas).rightCont 0] A) : P A = 0 ∨ P A = 1 := by
  have := hW.isProbabilityMeasure
  have hF := hW.isFilteredPreBrownian_natural hmeas
  refine hF.adapted.measure_eq_zero_or_one_of_rightCont hF.indep_sub
    ⟨fun n ↦ 1 / (n + 1), fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      hW.ae_tendsto_eval tendsto_one_div_add_atTop_nhds_zero_nat⟩ hW.eval_zero_ae_eq_zero hA ?_
  rw [← Filtration.iSup_natural_eq_comap W hmeas]
  exact ((Filtration.rightCont_le_of_lt _ zero_lt_one).trans (le_iSup _ 1)) A hA

/-- **Immediate visits.** Let `A` be a measurable set and `δ ≠ 0`. If `W t` lies in `A` with
probability at least `δ` for arbitrarily small times `t > 0`, then almost surely `W t` lies in `A`
for arbitrarily small times `t > 0`. -/
theorem IsPreBrownian.ae_frequently_mem_of_frequently_le_measure (hW : IsPreBrownian W P)
    {A : Set E} (hA : MeasurableSet A) {δ : ENNReal} (hδ : δ ≠ 0)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), δ ≤ P (W t ⁻¹' A)) :
    ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), W t ω ∈ A := by
  have := hW.isProbabilityMeasure
  obtain ⟨t, ht, htδ⟩ := exists_seq_forall_of_frequently h
  let V (t : ℝ≥0) : Ω → E := (hW.aemeasurable t).mk (W t)
  have hWV (t : ℝ≥0) : W t =ᵐ[P] V t := (hW.aemeasurable t).ae_eq_mk
  have hV : IsPreBrownian V P := hW.congr hWV
  have hF := hV.isFilteredPreBrownian_natural
    fun t ↦ ((hW.aemeasurable t).measurable_mk).stronglyMeasurable
  have hVA := hF.adapted.ae_frequently_mem_of_frequently_le_measure hF.indep_sub
    ⟨fun n ↦ 1 / (n + 1), fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      hV.ae_tendsto_eval tendsto_one_div_add_atTop_nhds_zero_nat⟩ hV.eval_zero_ae_eq_zero ht hA hδ
    (.of_forall fun n ↦ (htδ n).trans_eq (measure_congr ((hWV (t n)).preimage A)))
  filter_upwards [hVA, ae_all_iff.2 fun n ↦ hWV (t n)] with ω h hω
  exact ht.frequently (h.mono fun n hn ↦ by rwa [hω n])

/-- Let `K` be a measurable set of positive volume that contains `c • y` for every `y ∈ K` and
`0 < c ≤ 1`, for instance an open cone with vertex `0`. Then almost surely `W t` lies in `K` for
arbitrarily small times `t > 0`. -/
theorem IsPreBrownian.ae_frequently_mem_of_smul_mem (hW : IsPreBrownian W P) {K : Set E}
    (hK : MeasurableSet K) (hK0 : volume K ≠ 0)
    (hsmul : ∀ y ∈ K, ∀ c ∈ Ioc (0 : ℝ) 1, c • y ∈ K) :
    ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), W t ω ∈ K := by
  refine hW.ae_frequently_mem_of_frequently_le_measure hK
    (fun h ↦ hK0 (volume_absolutelyContinuous_stdGaussian h)) (Eventually.frequently ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  refine le_of_le_of_eq ?_ ((hW.hasLaw_eval t).measure_eq (p := (· ∈ K)) hK).symm
  rw [ofPred_mem_eq, Measure.map_apply (by fun_prop) hK]
  exact measure_mono fun y hy ↦ hsmul y hy _
    ⟨Real.sqrt_pos.2 (NNReal.coe_pos.2 ht.1), Real.sqrt_le_one.2 (NNReal.coe_le_one.2 ht.2)⟩

/-- Let `C` be a convex set with nonempty interior and `x` a point of the closure of `C`. Then
almost surely `x + W t` lies in the interior of `C` for arbitrarily small times `t > 0`. -/
theorem IsPreBrownian.ae_frequently_add_mem_interior_of_convex (hW : IsPreBrownian W P)
    {C : Set E} (hC : Convex ℝ C) (hCi : (interior C).Nonempty) {x : E} (hx : x ∈ closure C) :
    ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), x + W t ω ∈ interior C := by
  have hK : IsOpen ((x + ·) ⁻¹' interior C) := isOpen_interior.preimage (continuous_const_add x)
  obtain ⟨z, hz⟩ := hCi
  exact hW.ae_frequently_mem_of_smul_mem (K := (x + ·) ⁻¹' interior C) hK.measurableSet
    (hK.measure_ne_zero _ ⟨z - x, by simpa using hz⟩)
    fun y hy c hc ↦ hC.add_smul_mem_interior' (y := y) hx hy hc

/-- Let `n ≠ 0` and `M` be a real number. Then almost surely `M * ‖W t‖ ^ 2 < ⟪n, W t⟫` for
arbitrarily small times `t > 0`. -/
theorem IsPreBrownian.ae_frequently_mul_sq_norm_lt_inner (hW : IsPreBrownian W P) {n : E}
    (hn : n ≠ 0) (M : ℝ) : ∀ᵐ ω ∂P, ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), M * ‖W t ω‖ ^ 2 < ⟪n, W t ω⟫ := by
  -- For `a > 0`, the points `y` with `a * ‖y‖ ^ 2 < ⟪n, y⟫` form a ball with `0` on its boundary.
  obtain ⟨a, ha, hMa⟩ : ∃ a : ℝ, 0 < a ∧ M ≤ a :=
    ⟨|M| + 1, by positivity, by linarith [le_abs_self M]⟩
  let c : E := (2 * a)⁻¹ • n
  have hc : 0 < ‖c‖ := norm_pos_iff.2 (smul_ne_zero (by positivity) hn)
  have h := hW.ae_frequently_add_mem_interior_of_convex (x := 0) (convex_ball c ‖c‖)
    ⟨c, by simpa [Metric.isOpen_ball.interior_eq] using hc⟩ (by simp [closure_ball c hc.ne'])
  refine h.mono fun ω h ↦ h.mono fun t ht ↦ ?_
  rw [zero_add, Metric.isOpen_ball.interior_eq, mem_ball_iff_norm,
    ← sq_lt_sq₀ (norm_nonneg _) hc.le, norm_sub_sq_real] at ht
  have hin : ⟪n, W t ω⟫ = 2 * a * ⟪W t ω, c⟫ := by
    rw [inner_smul_right, real_inner_comm]
    field_simp
  rw [hin]
  nlinarith [mul_le_mul_of_nonneg_right hMa (sq_nonneg ‖W t ω‖)]

end TauCeti.Probability
