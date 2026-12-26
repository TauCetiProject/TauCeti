/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Quadratic
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# The Agueh–Carlier density bound for quadratic Wasserstein barycenters

Let `E` be a finite-dimensional real inner product space, `μ i` finitely many probability laws
on `E` and `w i` nonnegative weights summing to `1`. A quadratic Wasserstein barycenter `ν`
minimizes `ν ↦ ∑ i, w i * W₂(ν, μ i) ^ 2`. If this minimum is finite and one input `μ j` of
positive weight has a bounded density with respect to an additive Haar measure `ρ`, then so does
`ν`, and

`‖dν/dρ‖_∞ ≤ w j ^ (-dim E) * ‖dμ j/dρ‖_∞`.

More precisely, `ν ≤ (w j ^ (-dim E) * M) • ρ` whenever `μ j ≤ M • ρ`, and `ν ≪ ρ` whenever
`μ j ≪ ρ`. The finiteness of the minimum cannot be dropped: if every probability law has infinite
cost, then every probability law, including a Dirac law, is a minimizer.

The proof goes through the multi-marginal formulation: `ν` is the law of the weighted mean
`m x = ∑ k, w k • x k` under a multi-coupling `γ` of the laws `μ i` minimizing
`∫ ∑ i, w i * ‖m x - x i‖ ^ 2 dγ`, with finite minimum (`TauCeti.exists_isMinOn_lintegral_map_eq`).

* **A support-monotonicity optimality condition.** On a closed set of full `γ`-measure,
  `w j * ‖x j - y j‖ ^ 2 ≤ ⟪m x - m y, x j - y j⟫`
  (`TauCeti.exists_isClosed_forall_mul_norm_sub_sq_le_inner`), so there the `j`th coordinate is a
  `w j⁻¹`-Lipschitz function `g` of the weighted mean
  (`TauCeti.exists_isClosed_lipschitzOnWith_forall_eq_apply`). Hence, for every Borel set `A`,
  `ν A` is at most the `μ j`-measure of the image under `g` of the weighted means in `A` of
  configurations of that set.
* **Lipschitz images.** A `K`-Lipschitz self-map of `E` increases Haar measure by at most the
  factor `K ^ dim E` (`LipschitzOnWith.addHaar_image_le`), which gives the density bound.
  Absolute continuity is the case `M = ‖dμ j/dρ‖_∞`, which may be infinite.

This argument uses neither the regularity of Brenier potentials nor the Monge–Ampère equation.

## Main statements

* `TauCeti.map_sum_smul_le_smul_of_isMinOn` and
  `TauCeti.absolutelyContinuous_map_sum_smul_of_isMinOn` — the weighted mean of an optimal
  multi-coupling of finite cost inherits a density bound, and absolute continuity, from `μ j`.
* `TauCeti.le_smul_of_isMinOn_sum_mul_wassersteinEDist_sq`,
  `TauCeti.absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq` and
  `TauCeti.eLpNorm_rnDeriv_top_le_of_isMinOn_sum_mul_wassersteinEDist_sq` — **the Agueh–Carlier
  density bound** for quadratic barycenters of finite cost;
  `TauCeti.WassersteinSpace.absolutelyContinuous_of_isFrechetBarycenter` and
  `TauCeti.WassersteinSpace.eLpNorm_rnDeriv_top_le_of_isFrechetBarycenter` are its forms for
  Fréchet barycenters in `P₂(E)`.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space*, SIAM J. Math. Anal. 43
  (2011), 904--924, Theorem 5.1 and Remark 5.2.
* W. Gangbo and A. Święch, *Optimal maps for the multidimensional Monge--Kantorovich problem*,
  Comm. Pure Appl. Math. 51 (1998), 23--45, for the multi-marginal quadratic transport problem.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {w : ι → ℝ≥0}

/-! ### Density bounds for the weighted mean of an optimal multi-coupling -/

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
  obtain ⟨S, g, -, hS, hgL, hg⟩ :=
    exists_isClosed_lipschitzOnWith_forall_eq_apply hw hγ hmin hfin hj
  refine ⟨m '' S, g, hgL, fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm hA, ← hγ.marginal_eq j]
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
    γ.map (fun x ↦ ∑ k, (w k : ℝ) • x k) ≪ ρ :=
  Measure.absolutelyContinuous_of_le_smul <| map_sum_smul_le_smul_of_isMinOn hw hγ hmin hfin hj ρ
    ((Measure.eLpNorm_rnDeriv_top_le_iff hμ).1 le_rfl)

/-! ### Density bounds for quadratic barycenters -/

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
  obtain ⟨γ, hγ, hmin, hγfin, rfl⟩ := exists_isMinOn_lintegral_map_eq hw hν hfin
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
  obtain ⟨γ, hγ, hmin, hγfin, rfl⟩ := exists_isMinOn_lintegral_map_eq hw hν hfin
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
  have := isProbabilityMeasure_of_sum_mul_wassersteinEDist_rpow_ne_top (Finset.mem_univ j)
    (ENNReal.coe_ne_zero.2 hj) two_pos (by simpa only [ENNReal.rpow_two] using hfin)
  (Measure.eLpNorm_rnDeriv_top_le_iff
    (absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq hw hν hfin hj ρ hμ)).2 <|
    le_smul_of_isMinOn_sum_mul_wassersteinEDist_sq hw hν hfin hj ρ
      ((Measure.eLpNorm_rnDeriv_top_le_iff hμ).1 le_rfl)

/-- **Absolute continuity of quadratic barycenters in `P₂(E)`.** For weights summing to `1` and
laws `μ i` of finite second moment on a finite-dimensional real inner product space `E`, let `ν` be
a quadratic Fréchet barycenter in `P₂(E)` of `∑ i, w i • δ_{μ i}`. If `μ j ≪ ρ` for an index `j` of
positive weight and a left-invariant measure `ρ` finite on compact sets, such as an additive Haar
measure, then `ν ≪ ρ`. -/
theorem WassersteinSpace.absolutelyContinuous_of_isFrechetBarycenter
    (hw : ∑ i, w i = 1) {μ : ι → WassersteinSpace 2 E} {ν : WassersteinSpace 2 E}
    (hν : IsFrechetBarycenter 2 (∑ i, w i • Measure.dirac (μ i)) ν) {j : ι} (hj : w j ≠ 0)
    (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] [ρ.IsAddLeftInvariant]
    (hμ : ((μ j : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ((ν : ProbabilityMeasure E) : Measure E) ≪ ρ := by
  have hfin := WassersteinSpace.sum_mul_wassersteinEDist_rpow_ne_top (w := w) μ ν
  have hmin := WassersteinSpace.isMinOn_sum_mul_wassersteinEDist_rpow_of_isFrechetBarycenter
    ENNReal.ofNat_ne_top hν
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hfin hmin
  exact absolutelyContinuous_of_isMinOn_sum_mul_wassersteinEDist_sq hw hmin hfin hj ρ hμ

/-- **The Agueh–Carlier `L^∞` bound in `P₂(E)`.** For weights summing to `1` and laws `μ i` of
finite second moment on a finite-dimensional real inner product space `E`, let `ν` be a quadratic
Fréchet barycenter in `P₂(E)` of `∑ i, w i • δ_{μ i}`. If `μ j ≪ ρ` for an index `j` of positive
weight and a left-invariant measure `ρ` finite on compact sets, such as an additive Haar measure,
then `ν ≪ ρ` (`TauCeti.WassersteinSpace.absolutelyContinuous_of_isFrechetBarycenter`) and the
densities satisfy `‖dν/dρ‖_∞ ≤ w j ^ (-dim E) * ‖dμ j/dρ‖_∞`. -/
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
