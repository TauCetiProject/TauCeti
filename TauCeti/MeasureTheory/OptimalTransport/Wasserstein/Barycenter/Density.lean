/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Pair
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# The Agueh–Carlier density bound for quadratic Wasserstein barycenters

Let `E` be a finite-dimensional real inner product space, `μ i` finitely many probability laws
on `E` and `w i` nonnegative weights summing to `1`. A quadratic Wasserstein barycenter `ν`
minimizes `ν ↦ ∑ i, w i * W₂(ν, μ i) ^ 2`. If one input `μ j` of positive weight has a bounded
density with respect to an additive Haar measure `ρ`, then so does `ν`, and

`‖dν/dρ‖_∞ ≤ w j ^ (-dim E) * ‖dμ j/dρ‖_∞`.

More precisely, `ν ≤ (w j ^ (-dim E) * M) • ρ` whenever `μ j ≤ M • ρ`, and `ν ≪ ρ` whenever
`μ j ≪ ρ`.

The proof goes through the multi-marginal formulation: `ν` is the law of the weighted mean
`m x = ∑ k, w k • x k` under a multi-coupling `γ` of the laws `μ i` minimizing
`∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ` (`TauCeti.exists_isMinOn_lintegral_map_eq`).

* **A multi-map optimality condition.** Viewing `γ` as a two-marginal plan between the `j`th
  coordinate and the whole configuration, it is optimal for the cost of the configuration with
  its `j`th coordinate replaced (`TauCeti.Measure.IsMultiCoupling.isOptimalCoupling_map_prodMk`).
  The cost is continuous, so the support of this plan is
  cyclically monotone (`TauCeti.IsOptimalCoupling.isCyclicallyMonotone_support`). Exchanging the
  `j`th coordinates of two configurations `x`, `y` in the support therefore does not lower their
  total cost, which by the weighted variance decomposition means
  `w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`
  (`TauCeti.exists_isClosed_forall_mul_norm_sub_sq_le_inner`).
* **A Lipschitz inverse.** By Cauchy–Schwarz, `w j * ‖x j - y j‖ ≤ ‖m x - m y‖` on a closed set
  of full `γ`-measure, so there the `j`th coordinate is a `w j⁻¹`-Lipschitz function `g` of the
  weighted mean. Hence, for every Borel set `A`, `ν A` is at most the `μ j`-measure of the image
  under `g` of the weighted means in `A` of configurations of that set.
* **Lipschitz images.** A `K`-Lipschitz self-map of `E` increases Haar measure by at most the
  factor `K ^ dim E` (`LipschitzOnWith.addHaar_image_le`), and in particular maps Haar-null sets
  to Haar-null sets, which gives both the density bound and absolute continuity.

This argument uses neither the regularity of Brenier potentials nor the Monge–Ampère equation.

## Main statements

* `TauCeti.exists_isClosed_forall_mul_norm_sub_sq_le_inner` — the optimality condition: an
  optimal multi-coupling of finite cost is concentrated on a closed set on which
  `w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`.
* `TauCeti.map_sum_smul_le_smul_of_isMinOn` and
  `TauCeti.absolutelyContinuous_map_sum_smul_of_isMinOn` — the weighted mean of an optimal
  multi-coupling inherits a density bound, and absolute continuity, from `μ j`.
* `TauCeti.le_smul_of_isMinOn_sum_mul_wassersteinEDist_sq`,
  `TauCeti.absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq` and
  `TauCeti.eLpNorm_rnDeriv_top_le_of_isMinOn_sum_mul_wassersteinEDist_sq` — **the Agueh–Carlier
  density bound** for quadratic barycenters of finite cost;
  `TauCeti.WassersteinSpace.eLpNorm_rnDeriv_top_le_of_isFrechetBarycenter` is its form for
  Fréchet barycenters in `P₂(E)`.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM J. Math. Anal. 43
  (2011), 904--924, Theorem 5.1 and Remark 5.2.
* W. Gangbo and A. Święch, *Optimal maps for the multidimensional Monge--Kantorovich problem*,
  Comm. Pure Appl. Math. 51 (1998), 23--45, for the multi-marginal quadratic transport problem.
-/

public section

noncomputable section

open MeasureTheory Module Set Function
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ι → ℝ≥0}

/-! ### The exchange inequality -/

/-- **Exchanging one coordinate of two configurations.** For weights summing to `1`, write
`C x = ∑ i, w i * ‖m x - x i‖ ^ 2` for the quadratic multi-marginal cost of a configuration `x`,
where `m x = ∑ k, w k • x k`. Exchanging the `j`th points of `x` and `y` raises `C x + C y` by
`2 w j (⟪m x - m y, x j - y j⟫ - w j ‖x j - y j‖ ^ 2)`. -/
private theorem sum_mul_norm_sub_sq_update_add_update [DecidableEq ι] (hw : ∑ i, w i = 1) (j : ι)
    (x y : ι → E) :
    ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • update x j (y j) k - update x j (y j) i‖ ^ 2 +
        ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • update y j (x j) k - update y j (x j) i‖ ^ 2 =
      ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • x k - x i‖ ^ 2 +
        ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • y k - y i‖ ^ 2 +
        2 * w j * (⟪∑ k, (w k : ℝ) • x k - ∑ k, (w k : ℝ) • y k, x j - y j⟫ -
          w j * ‖x j - y j‖ ^ 2) := by
  have hw' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  -- The cost is the weighted second moment minus the squared norm of the mean.
  have hC (z : ι → E) : ∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • z k - z i‖ ^ 2 =
      ∑ i, (w i : ℝ) * ‖z i‖ ^ 2 - ‖∑ k, (w k : ℝ) • z k‖ ^ 2 := by
    have h := Finset.univ.sum_mul_norm_sub_sq_eq (w := fun i ↦ (w i : ℝ)) hw' 0 z
    simp only [zero_sub, norm_neg] at h
    linarith
  -- The exchange preserves the total weighted second moment.
  have hQ : ∑ i, (w i : ℝ) * ‖update x j (y j) i‖ ^ 2 +
      ∑ i, (w i : ℝ) * ‖update y j (x j) i‖ ^ 2 =
        ∑ i, (w i : ℝ) * ‖x i‖ ^ 2 + ∑ i, (w i : ℝ) * ‖y i‖ ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j
    · subst hi
      simp only [update_self]
      ring
    · simp only [update_of_ne hi]
  -- Replacing the `j`th point by `a` moves the weighted mean by `w j • (a - x j)`.
  have hm (z : ι → E) (a : E) :
      ∑ k, (w k : ℝ) • update z j a k = ∑ k, (w k : ℝ) • z k + (w j : ℝ) • (a - z j) := by
    have h (k : ι) : (w k : ℝ) • update z j a k =
        (w k : ℝ) • z k + (Pi.single j ((w j : ℝ) • (a - z j)) : ι → E) k := by
      by_cases hk : k = j
      · subst hk
        simp [smul_sub]
      · simp [hk]
    rw [Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, Finset.sum_pi_single']
    simp
  rw [hC, hC, hC, hC, hm, hm]
  set a := ∑ k, (w k : ℝ) • x k
  set b := ∑ k, (w k : ℝ) • y k
  have hyx : y j - x j = -(x j - y j) := (neg_sub _ _).symm
  rw [hyx, norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right, norm_smul,
    norm_smul, inner_neg_right, norm_neg, Real.norm_of_nonneg (NNReal.coe_nonneg _), inner_sub_left]
  linear_combination hQ

/-- The quadratic multi-marginal cost of a configuration, in `ℝ≥0∞`, is the image of its real
value. -/
private theorem sum_mul_edist_sq_eq_ofReal (x : ι → E) :
    ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 =
      ENNReal.ofReal (∑ i, (w i : ℝ) * ‖∑ k, (w k : ℝ) • x k - x i‖ ^ 2) := by
  simp only [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]

/-! ### The multi-map optimality condition -/

variable [MeasurableSpace E] [BorelSpace E]

/-- **The optimality condition for the quadratic multi-marginal problem.** For weights summing
to `1`, let `γ` be a multi-coupling of the laws `μ i` minimizing the multi-marginal cost
`∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ`, where `m x = ∑ k, w k • x k`, and suppose that this minimum is
finite. Then for every index `j` of positive weight, `γ` is concentrated on a closed set of
configurations on which
`w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`.

In particular `w j * ‖x j - y j‖ ≤ ‖m x - m y‖` there: on the support of an optimal
multi-coupling, the `j`th point of a configuration is a `w j⁻¹`-Lipschitz function of its weighted
mean. -/
theorem exists_isClosed_forall_mul_norm_sub_sq_le_inner [SecondCountableTopology E]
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
  have hcC : c = fun x ↦ ENNReal.ofReal (C x) := funext sum_mul_edist_sq_eq_ofReal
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
  set π := γ.map f
  have hopt : IsOptimalCoupling K π (μ j) γ :=
    hγ.isOptimalCoupling_map_prodMk hcont.measurable hmin j
  have hπK : ∫⁻ p, K p ∂π = ∫⁻ x, c x ∂γ := by
    rw [lintegral_map hK.measurable hf.measurable]
    simp only [K, f, update_eq_self]
  have hfin' : transportCost K (μ j) γ ≠ ∞ :=
    ne_top_of_le_ne_top (hπK ▸ hfin) (transportCost_le_lintegral hopt.toIsCoupling K)
  have hcm := hopt.isCyclicallyMonotone_support hK hfin'
  refine ⟨f ⁻¹' π.support, Measure.isClosed_support.preimage hf, ?_, fun x hx y hy ↦ ?_⟩
  · rw [← preimage_compl, ← Measure.map_apply hf.measurable
      Measure.isClosed_support.isOpen_compl.measurableSet]
    exact Measure.measure_compl_support
  · -- Exchanging the `j`th points of `x` and `y` does not lower the cost.
    have h := hcm.add_le_add_swap hx hy
    simp only [K, update_eq_self, hcC] at h
    rw [← ENNReal.ofReal_add (hC0 _) (hC0 _), ← ENNReal.ofReal_add (hC0 _) (hC0 _),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (hC0 _) (hC0 _))] at h
    have hswap := sum_mul_norm_sub_sq_update_add_update hw j x y
    have hwj : (0 : ℝ) < w j := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hj)
    simp only [hCdef] at h
    nlinarith

/-! ### Density bounds for the weighted mean of an optimal multi-coupling -/

variable [FiniteDimensional ℝ E]

/-- On a full-measure set of an optimal multi-coupling the `j`th point is a `w j⁻¹`-Lipschitz
function `g` of the weighted mean, so the law of the weighted mean is dominated by `μ j` through
`g`: `γ.map m A ≤ μ j (g '' (T ∩ A))` for every Borel set `A`, where `T` is the set of weighted
means of the configurations in that set. -/
private theorem exists_lipschitzOnWith_map_sum_smul_le (hw : ∑ i, w i = 1) {μ : ι → Measure E}
    {γ : Measure (ι → E)} (hγ : Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
      {γ' | Measure.IsMultiCoupling γ' μ} γ)
    (hfin : ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞)
    {j : ι} [IsFiniteMeasure (μ j)] (hj : w j ≠ 0) :
    ∃ (T : Set E) (g : E → E), LipschitzOnWith (w j)⁻¹ g T ∧ ∀ A, MeasurableSet A →
      γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) A ≤ μ j (g '' (T ∩ A)) := by
  set m : (ι → E) → E := fun x ↦ ∑ k, (w k : ℝ) • x k
  have hm : Measurable m := by fun_prop
  obtain ⟨S, -, hS, hmono⟩ := exists_isClosed_forall_mul_norm_sub_sq_le_inner hw hγ hmin hfin hj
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
  -- A choice of a configuration in `S` with given weighted mean recovers its `j`th point.
  set g : E → E := fun z ↦ invFunOn m S z j
  have hg (x : ι → E) (hx : x ∈ S) : g (m x) = x j := by
    obtain ⟨hmem, heq⟩ := invFunOn_pos (b := m x) ⟨x, hx, rfl⟩
    have h := hnorm _ hmem x hx
    rw [heq, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  refine ⟨m '' S, g, LipschitzOnWith.of_dist_le_mul ?_, fun A hA ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hg x hx, hg y hy, dist_eq_norm, dist_eq_norm, NNReal.coe_inv]
    exact hnorm x hx y hy
  · rw [Measure.map_apply hm hA, ← hγ.marginal_eq j]
    refine (measure_mono_ae ?_).trans (Measure.le_map_apply (measurable_pi_apply j).aemeasurable _)
    filter_upwards [mem_ae_iff.2 hS] with x hx hxA
    exact ⟨m x, ⟨mem_image_of_mem m hx, hxA⟩, hg x hx⟩

/-- **The Agueh–Carlier density bound for optimal multi-couplings.** For weights summing to `1`,
let `γ` be a multi-coupling of the laws `μ i` minimizing the multi-marginal cost
`∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ`, where `m x = ∑ k, w k • x k`, and suppose that this minimum is
finite. If `μ j ≤ M • ρ` for an index `j` of positive weight and a left-invariant measure `ρ`
finite on compact sets, such as an additive Haar measure, then the law of the weighted mean
satisfies `γ.map m ≤ (w j ^ (-dim E) * M) • ρ`. -/
theorem map_sum_smul_le_smul_of_isMinOn (hw : ∑ i, w i = 1) {μ : ι → Measure E}
    {γ : Measure (ι → E)} (hγ : Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
      {γ' | Measure.IsMultiCoupling γ' μ} γ)
    (hfin : ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞)
    {j : ι} [IsFiniteMeasure (μ j)] (hj : w j ≠ 0) (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ]
    [ρ.IsAddLeftInvariant] {M : ℝ≥0∞} (hμ : μ j ≤ M • ρ) :
    γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) ≤ ((w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E * M) • ρ := by
  obtain ⟨T, g, hg, hle⟩ := exists_lipschitzOnWith_map_sum_smul_le hw hγ hmin hfin hj
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have himage := (hg.mono (inter_subset_left (t := A))).addHaar_image_le ρ
  rw [ENNReal.coe_inv hj] at himage
  calc γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) A ≤ μ j (g '' (T ∩ A)) := hle A hA
    _ ≤ M * ρ (g '' (T ∩ A)) := hμ _
    _ ≤ M * ((w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E * ρ A) := by
        gcongr
        exact himage.trans (by gcongr; exact inter_subset_right)
    _ = (((w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E * M) • ρ) A := by
        rw [smul_apply, smul_eq_mul]
        ring

/-- **Absolute continuity of the weighted mean of an optimal multi-coupling.** Under the
hypotheses of `TauCeti.map_sum_smul_le_smul_of_isMinOn`, if `μ j ≪ ρ` for an index `j` of positive
weight and a left-invariant measure `ρ` finite on compact sets, such as an additive Haar measure,
then the law of the weighted mean is absolutely continuous with respect to `ρ`. No bound on the
density of `μ j` is needed. -/
theorem absolutelyContinuous_map_sum_smul_of_isMinOn (hw : ∑ i, w i = 1) {μ : ι → Measure E}
    {γ : Measure (ι → E)} (hγ : Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn
      (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
      {γ' | Measure.IsMultiCoupling γ' μ} γ)
    (hfin : ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞)
    {j : ι} [IsFiniteMeasure (μ j)] (hj : w j ≠ 0) (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ]
    [ρ.IsAddLeftInvariant] (hμ : μ j ≪ ρ) :
    γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) ≪ ρ := by
  obtain ⟨T, g, hg, hle⟩ := exists_lipschitzOnWith_map_sum_smul_le hw hγ hmin hfin hj
  refine Measure.AbsolutelyContinuous.mk fun A hA hρA ↦ nonpos_iff_eq_zero.1 ?_
  refine (hle A hA).trans_eq (hμ (nonpos_iff_eq_zero.1 ?_))
  refine ((hg.mono inter_subset_left).addHaar_image_le ρ).trans_eq ?_
  rw [measure_mono_null inter_subset_right hρA, mul_zero]

/-! ### Density bounds for quadratic barycenters -/

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A law of finite weighted quadratic cost is a probability law, being at finite distance from
the probability law `μ j` for an index `j` of positive weight. -/
private theorem isProbabilityMeasure_of_sum_mul_wassersteinEDist_ne_top {μ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure E}
    (hfin : ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2 ≠ ∞) {j : ι} (hj : w j ≠ 0) :
    IsProbabilityMeasure ν := by
  have hterm : (w j : ℝ≥0∞) * wassersteinEDist 2 ν (μ j) ^ 2 ≠ ∞ :=
    ne_top_of_le_ne_top hfin (Finset.single_le_sum
      (f := fun i ↦ (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2) (fun _ _ ↦ bot_le)
      (Finset.mem_univ j))
  have hW : wassersteinEDist 2 ν (μ j) ≠ ∞ := by
    intro h
    simp [h, hj] at hterm
  exact ⟨by rw [(exists_isCoupling_of_wassersteinEDist_ne_top hW).choose_spec.measure_univ_eq,
    measure_univ]⟩

/-- A barycenter of finite cost is the weighted mean of an optimal multi-coupling of finite
cost. -/
private theorem exists_isMinOn_lintegral_ne_top_map_eq (hw : ∑ i, w i = 1) {μ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure E}
    (hν : IsMinOn (fun ν' ↦ ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν' (μ i) ^ 2)
      {ν' | IsProbabilityMeasure ν'} ν)
    (hfin : ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2 ≠ ∞) {j : ι} (hj : w j ≠ 0) :
    ∃ γ : Measure (ι → E), Measure.IsMultiCoupling γ μ ∧
      IsMinOn
        (fun γ' ↦ ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ')
        {γ' | Measure.IsMultiCoupling γ' μ} γ ∧
      ∫⁻ x, ∑ i, (w i : ℝ≥0∞) * edist (∑ k, (w k : ℝ) • x k) (x i) ^ 2 ∂γ ≠ ∞ ∧
      γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) = ν := by
  have := isProbabilityMeasure_of_sum_mul_wassersteinEDist_ne_top hfin hj
  obtain ⟨γ, hγ, hmin, hγν⟩ := exists_isMinOn_lintegral_map_eq hw hν hfin
  obtain ⟨γ', hγ', hle⟩ := exists_isMultiCoupling_lintegral_add_wassersteinEDist_sq_le hw μ ν
  exact ⟨γ, hγ, hmin, ne_top_of_le_ne_top hfin ((isMinOn_iff.1 hmin γ' hγ').trans
    (le_self_add.trans hle)), hγν⟩

/-- **The Agueh–Carlier density bound.** For finitely many probability laws `μ i` on a
finite-dimensional real inner product space `E` and weights `w i` summing to `1`, let `ν` be a
probability law minimizing `ν ↦ ∑ i, w i * W₂(ν, μ i) ^ 2`, with finite minimum. If
`μ j ≤ M • ρ` for an index `j` of positive weight and a left-invariant measure `ρ` finite on
compact sets, such as an additive Haar measure, then `ν ≤ (w j ^ (-dim E) * M) • ρ`. -/
theorem le_smul_of_isMinOn_sum_mul_wassersteinEDist_sq (hw : ∑ i, w i = 1) {μ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure E}
    (hν : IsMinOn (fun ν' ↦ ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν' (μ i) ^ 2)
      {ν' | IsProbabilityMeasure ν'} ν)
    (hfin : ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2 ≠ ∞) {j : ι} (hj : w j ≠ 0)
    (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] [ρ.IsAddLeftInvariant] {M : ℝ≥0∞}
    (hμ : μ j ≤ M • ρ) :
    ν ≤ ((w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E * M) • ρ := by
  obtain ⟨γ, hγ, hmin, hγfin, rfl⟩ := exists_isMinOn_lintegral_ne_top_map_eq hw hν hfin hj
  exact map_sum_smul_le_smul_of_isMinOn hw hγ hmin hγfin hj ρ hμ

/-- **Absolute continuity of quadratic barycenters.** For finitely many probability laws `μ i` on
a finite-dimensional real inner product space and weights `w i` summing to `1`, let `ν` be a
probability law minimizing `ν ↦ ∑ i, w i * W₂(ν, μ i) ^ 2`, with finite minimum. If `μ j ≪ ρ`
for an index `j` of positive weight and a left-invariant measure `ρ` finite on compact sets, such
as an additive Haar measure, then `ν ≪ ρ`. -/
theorem absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq (hw : ∑ i, w i = 1)
    {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure E}
    (hν : IsMinOn (fun ν' ↦ ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν' (μ i) ^ 2)
      {ν' | IsProbabilityMeasure ν'} ν)
    (hfin : ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2 ≠ ∞) {j : ι} (hj : w j ≠ 0)
    (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] [ρ.IsAddLeftInvariant] (hμ : μ j ≪ ρ) :
    ν ≪ ρ := by
  obtain ⟨γ, hγ, hmin, hγfin, rfl⟩ := exists_isMinOn_lintegral_ne_top_map_eq hw hν hfin hj
  exact absolutelyContinuous_map_sum_smul_of_isMinOn hw hγ hmin hγfin hj ρ hμ

/-- **The Agueh–Carlier `L^∞` bound** (Agueh–Carlier 2011, Theorem 5.1 and Remark 5.2). For
finitely many probability laws `μ i` on a finite-dimensional real inner product space `E` and
weights `w i` summing to `1`, let `ν` be a probability law minimizing
`ν ↦ ∑ i, w i * W₂(ν, μ i) ^ 2`, with finite minimum. If `μ j ≪ ρ` for an index `j` of positive
weight and a left-invariant measure `ρ` finite on compact sets, such as an additive Haar measure,
then `ν ≪ ρ`
(`TauCeti.absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq`) and the densities satisfy
`‖dν/dρ‖_∞ ≤ w j ^ (-dim E) * ‖dμ j/dρ‖_∞`. -/
theorem eLpNorm_rnDeriv_top_le_of_isMinOn_sum_mul_wassersteinEDist_sq (hw : ∑ i, w i = 1)
    {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure E}
    (hν : IsMinOn (fun ν' ↦ ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν' (μ i) ^ 2)
      {ν' | IsProbabilityMeasure ν'} ν)
    (hfin : ∑ i, (w i : ℝ≥0∞) * wassersteinEDist 2 ν (μ i) ^ 2 ≠ ∞) {j : ι} (hj : w j ≠ 0)
    (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] [ρ.IsAddLeftInvariant] (hμ : μ j ≪ ρ) :
    eLpNorm (ν.rnDeriv ρ) ∞ ρ ≤
      (w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E * eLpNorm ((μ j).rnDeriv ρ) ∞ ρ :=
  have := isProbabilityMeasure_of_sum_mul_wassersteinEDist_ne_top hfin hj
  (Measure.eLpNorm_rnDeriv_top_le_iff
    (absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq hw hν hfin hj ρ hμ)).2 <|
    le_smul_of_isMinOn_sum_mul_wassersteinEDist_sq hw hν hfin hj ρ
      ((Measure.eLpNorm_rnDeriv_top_le_iff hμ).1 le_rfl)

/-- **The Agueh–Carlier `L^∞` bound in `P₂(E)`.** For weights summing to `1` and laws `μ i` of
finite second moment on a finite-dimensional real inner product space `E`, let `ν` be a quadratic
Fréchet barycenter in `P₂(E)` of `∑ i, w i • δ_{μ i}`. If `μ j ≪ ρ` for an index `j` of positive
weight and a left-invariant measure `ρ` finite on compact sets, such as an additive Haar measure,
then `‖dν/dρ‖_∞ ≤ w j ^ (-dim E) * ‖dμ j/dρ‖_∞`. -/
theorem WassersteinSpace.eLpNorm_rnDeriv_top_le_of_isFrechetBarycenter
    (hw : ∑ i, w i = 1) {μ : ι → WassersteinSpace 2 E} {ν : WassersteinSpace 2 E}
    (hν : IsFrechetBarycenter 2 (∑ i, w i • Measure.dirac (μ i)) ν) {j : ι} (hj : w j ≠ 0)
    (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] [ρ.IsAddLeftInvariant]
    (hμ : ((μ j : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    eLpNorm (((ν : ProbabilityMeasure E) : Measure E).rnDeriv ρ) ∞ ρ ≤
      (w j : ℝ≥0∞)⁻¹ ^ finrank ℝ E *
        eLpNorm (((μ j : ProbabilityMeasure E) : Measure E).rnDeriv ρ) ∞ ρ := by
  have hfin := WassersteinSpace.sum_mul_wassersteinEDist_rpow_ne_top (w := w) μ ν
  have hmin := WassersteinSpace.isMinOn_sum_mul_wassersteinEDist_rpow_of_isFrechetBarycenter
    ENNReal.ofNat_ne_top hν
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hfin hmin
  exact eLpNorm_rnDeriv_top_le_of_isMinOn_sum_mul_wassersteinEDist_sq hw hmin hfin hj ρ hμ

end TauCeti
