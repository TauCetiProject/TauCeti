/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.CompleteSquare
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Pair
import TauCeti.Analysis.Normed.Group.WeightedVariance
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Optimality conditions for the quadratic multi-marginal problem

Let `E` be a real inner product space, `μ i` finitely many laws on `E` and `w i` nonnegative
weights summing to `1`. The quadratic multi-marginal problem minimizes

`γ ↦ ∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ(x)`

over the multi-marginal couplings `γ` of the family `μ`, where `m x = ∑ k, w k • x k` is the
weighted mean of a configuration `x : ι → E`. This file records a support-monotonicity
(exchange) optimality condition for its minimizers, following Gangbo and Święch. It produces no
transport maps: the map form of the optimality conditions, `∑ i, w i • T i = id` for the optimal
maps `T i` out of the barycenter, is not proved here.

Viewing an optimal multi-coupling `γ` as a two-marginal plan between the `j`th coordinate and the
whole configuration, it is optimal for the cost of the configuration with its `j`th coordinate
replaced (`TauCeti.Measure.IsMultiCoupling.isOptimalCoupling_map_prodMk`). This cost is
continuous, so when the minimum is finite the support of that plan is cyclically monotone
(`TauCeti.IsOptimalCoupling.isCyclicallyMonotone_support`). Exchanging the `j`th coordinates of
two configurations `x`, `y` in the support therefore does not lower their total cost, which for
`w j ≠ 0` means, by `Finset.sum_mul_norm_sub_sq_update_add_update`,

`w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`.

By Cauchy–Schwarz, `w j * ‖x j - y j‖ ≤ ‖m x - m y‖` there, so the `j`th point of a configuration
in the support is a `w j⁻¹`-Lipschitz function of its weighted mean.

Only the Borel sets of `E` need to be measurable, and `E` is assumed separable.

## Main statements

* `TauCeti.exists_isClosed_forall_mul_norm_sub_sq_le_inner` — for every index `j` of positive
  weight, an optimal multi-coupling of finite cost is concentrated on a closed set on which
  `w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`.
* `TauCeti.exists_isClosed_lipschitzOnWith_forall_eq_apply` — for every index `j` of positive
  weight, on such a closed set of full measure the `j`th point is a `w j⁻¹`-Lipschitz function of
  the weighted mean.

## References

* W. Gangbo and A. Święch, *Optimal maps for the multidimensional Monge--Kantorovich problem*,
  Comm. Pure Appl. Math. 51 (1998), 23--45, for the multi-marginal quadratic transport problem.
* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM J. Math. Anal. 43
  (2011), 904--924, Section 4.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ι → ℝ≥0}
  [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **The optimality condition for the quadratic multi-marginal problem.** For weights summing
to `1`, let `γ` be a multi-coupling of the laws `μ i` minimizing the multi-marginal cost
`∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ`, where `m x = ∑ k, w k • x k`, and suppose that this minimum is
finite. Then for every index `j` of positive weight with `μ j` finite, `γ` is concentrated on a
closed set of configurations on which
`w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`.

This makes the `j`th point a `w j⁻¹`-Lipschitz function of the weighted mean there
(`TauCeti.exists_isClosed_lipschitzOnWith_forall_eq_apply`). -/
theorem exists_isClosed_forall_mul_norm_sub_sq_le_inner
    (hw : ∑ i, w i = 1) {μ : ι → Measure E} {γ : Measure (ι → E)}
    (hγ : Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
      {γ' | Measure.IsMultiCoupling γ' μ} γ)
    (hfin : ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞)
    {j : ι} [IsFiniteMeasure (μ j)] (hj : w j ≠ 0) :
    ∃ S : Set (ι → E), IsClosed S ∧ γ Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S,
      (w j : ℝ) * ‖x j - y j‖ ^ 2 ≤
        ⟪∑ k, (w k : ℝ) • x k - ∑ k, (w k : ℝ) • y k, x j - y j⟫ := by
  classical
  set C : (ι → E) → ℝ := fun x ↦ ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • x k - x i‖ ^ 2 with hCdef
  set c : (ι → E) → ℝ≥0∞ := fun x ↦ ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2
  have hcC : c = fun x ↦ ENNReal.ofReal (C x) :=
    funext fun x ↦ Finset.univ.sum_mul_edist_sq_eq_ofReal w _ x
  have hC0 (x : ι → E) : 0 ≤ C x := Finset.sum_nonneg fun i _ ↦ by positivity
  have hcont : Continuous c := by
    rw [hcC]
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  -- The two-marginal view: `γ` is an optimal plan between the `j`th coordinate and the whole
  -- configuration, for the cost of the configuration whose `j`th point is replaced.
  set K : E × (ι → E) → ℝ≥0∞ := fun p ↦ c (update p.2 j p.1)
  have hK : Continuous K := hcont.comp (continuous_snd.update j continuous_fst)
  set f : (ι → E) → E × (ι → E) := fun x ↦ (x j, x)
  have hf : Continuous f := (continuous_apply j).prodMk continuous_id
  have hfm : Measurable f := (measurable_pi_apply j).prodMk measurable_id
  set π := γ.map f
  have hopt : IsOptimalCoupling K π (μ j) γ := hγ.isOptimalCoupling_map_prodMk hmin j
  have hπK : ∫⁻ p, K p ∂π = ∫⁻ x, c x ∂γ := by
    rw [lintegral_map hK.measurable hfm]
    simp only [K, f, update_eq_self]
  have hfin' : transportCost K (μ j) γ ≠ ∞ :=
    ne_top_of_le_ne_top (hπK ▸ hfin) (transportCost_le_lintegral hopt.toIsCoupling K)
  have hcm := hopt.isCyclicallyMonotone_support hK hfin'
  refine ⟨f ⁻¹' π.support, Measure.isClosed_support.preimage hf, ?_, fun x hx y hy ↦ ?_⟩
  · rw [← preimage_compl, ← Measure.map_apply hfm
      Measure.isClosed_support.isOpen_compl.measurableSet]
    exact Measure.measure_compl_support
  · -- Exchanging the `j`th points of `x` and `y` does not lower the cost.
    have h := hcm.add_le_add_swap hx hy
    simp only [K, update_eq_self, hcC] at h
    rw [← ENNReal.ofReal_add (hC0 _) (hC0 _), ← ENNReal.ofReal_add (hC0 _) (hC0 _),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (hC0 _) (hC0 _))] at h
    have hswap := Finset.univ.sum_mul_norm_sub_sq_update_add_update (w := fun i ↦ (w i : ℝ))
      (by exact_mod_cast hw) (Finset.mem_univ j) x y
    have hwj : (0 : ℝ) < w j := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hj)
    simp only [hCdef] at h
    nlinarith

/-- **The `j`th point of an optimal configuration is a Lipschitz function of the weighted mean.**
For weights summing to `1`, let `γ` be a multi-coupling of the laws `μ i` minimizing the
multi-marginal cost `∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ`, where `m x = ∑ k, w k • x k`, and suppose
that this minimum is finite. Then for every index `j` of positive weight with `μ j` finite, `γ` is
concentrated on a closed set `S` on which the `j`th point is recovered from the weighted mean by a
map `g` that is `w j⁻¹`-Lipschitz on `m '' S`. -/
theorem exists_isClosed_lipschitzOnWith_forall_eq_apply
    (hw : ∑ i, w i = 1) {μ : ι → Measure E} {γ : Measure (ι → E)}
    (hγ : Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
      {γ' | Measure.IsMultiCoupling γ' μ} γ)
    (hfin : ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞)
    {j : ι} [IsFiniteMeasure (μ j)] (hj : w j ≠ 0) :
    ∃ (S : Set (ι → E)) (g : E → E), IsClosed S ∧ γ Sᶜ = 0 ∧
      LipschitzOnWith (w j)⁻¹ g ((fun x ↦ ∑ k, (w k : ℝ) • x k) '' S) ∧
      ∀ x ∈ S, g (∑ k, (w k : ℝ) • x k) = x j := by
  set m : (ι → E) → E := fun x ↦ ∑ k, (w k : ℝ) • x k
  obtain ⟨S, hSc, hS, hmono⟩ := exists_isClosed_forall_mul_norm_sub_sq_le_inner hw hγ hmin hfin hj
  have hwj : (0 : ℝ) < w j := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hj)
  -- By Cauchy–Schwarz, `w j * ‖x j - y j‖ ≤ ‖m x - m y‖` on `S`.
  have hnorm (x : ι → E) (hx : x ∈ S) (y : ι → E) (hy : y ∈ S) :
      ‖x j - y j‖ ≤ (w j : ℝ)⁻¹ * ‖m x - m y‖ := by
    rw [le_inv_mul_iff₀ hwj]
    rcases (norm_nonneg (x j - y j)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ hpos
      calc (w j : ℝ) * ‖x j - y j‖ * ‖x j - y j‖ = (w j : ℝ) * ‖x j - y j‖ ^ 2 := by ring
        _ ≤ ⟪m x - m y, x j - y j⟫ := hmono x hx y hy
        _ ≤ ‖m x - m y‖ * ‖x j - y j‖ := real_inner_le_norm _ _
  obtain ⟨g, hgL, hg⟩ := exists_lipschitzOnWith_image_of_dist_le (f := fun x ↦ x j) (p := m)
    (K := (w j)⁻¹) fun x hx y hy ↦ by
      simpa only [dist_eq_norm, NNReal.coe_inv] using hnorm x hx y hy
  exact ⟨S, g, hSc, hS, hgL, hg⟩

end TauCeti
