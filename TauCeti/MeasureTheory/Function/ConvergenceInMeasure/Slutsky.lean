/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Slutsky's lemma on varying probability spaces

Let `X i` and `Y i` be random elements of a pseudometric space `E`, defined on probability spaces
`(Ω i, μ i)` that may vary with the index `i`, and let `l` be any filter on the indices. If
`X i → Z` in distribution and `dist (Y i) (X i) → 0` in probability, with `Y i` almost everywhere
measurable, then `Y i → Z` in distribution (van der Vaart, Theorem 2.7 (iv), p. 10). The
distance `dist (Y i) (X i)` need not be measurable: convergence in probability is measured by the
outer measure (`TauCeti.TendstoInProbability`). With a constant `c`, `Y i → Z` in distribution and
`W i → c` in probability, with every `W i` almost everywhere measurable, give the joint convergence
`(Y i, W i) → (Z, c)` (van der Vaart, Theorem 2.7 (v)) whenever the open sets of `E × F` are
measurable for the product σ-algebra (for instance when one factor is second countable), and a
family converging in distribution is bounded in probability.

More generally, the random elements `X k i` which approximate `Y i` may depend on a further index
`k`. If `X k i → W k` in distribution for each `k`, if `W k → Z` in distribution, and if for every
`ε > 0` the upper limit over `i` of the probability of `{ε ≤ dist (Y i) (X k i)}` tends to `0` in
`k`, then `Y i → Z` in distribution (Billingsley, Theorem 3.2). Slutsky's lemma is the case in which
`X k i` and `W k` do not depend on `k`.

Mathlib's `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` and
`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const` are the fixed-space,
second-countable forms along countably generated filters. Here the filter is arbitrary: for a
bounded Lipschitz `f`, `|∫ f(Y i) - ∫ f(X i)| ≤ L δ + 2‖f‖ μ i {δ ≤ dist (Y i) (X i)}`, and a
bounded continuous function is approximated from below and above by bounded Lipschitz functions
(`BoundedContinuousFunction.exists_seq_lipschitzWith_le_tendsto`), which needs no countability.

## Main results

* `MeasureTheory.abs_integral_sub_integral_le_of_lipschitzWith`: for a `K`-Lipschitz `f` of
  oscillation at most `C`, `|∫ f(Y) - ∫ f(X)| ≤ K δ + C μ {δ ≤ dist Y X}`, with the outer measure.
* `MeasureTheory.TendstoInDistribution.of_tendsto_limsup_measure_dist`: converging together with an
  iterated limit.
* `MeasureTheory.TendstoInDistribution.of_tendstoInProbability_dist`: Slutsky's lemma on varying
  spaces.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability_dist`: under the hypotheses of
  Slutsky's lemma, the two families converge jointly, to the diagonal.
* `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub_of_measurable`: Slutsky's lemma in
  Mathlib's form, `Y i - X i → 0` in measure on one space, without second countability.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability`: the joint form with a
  constant limit.
* `MeasureTheory.TendstoInDistribution.div_of_tendstoInProbability`: Slutsky's lemma for quotients
  of real random variables.
* `MeasureTheory.TendstoInDistribution.tendsto_measure_le_of_tendstoInProbability`: the portmanteau
  theorem for events `{X i ≤ W i}` with a random threshold converging in probability.
* `MeasureTheory.TendstoInDistribution.isBoundedInProbabilityAlong`: convergence in distribution
  implies boundedness in probability.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 2.7,
  p. 10, and §2.2, pp. 12–13.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 3.2.
-/

public section

open Filter Topology BoundedContinuousFunction TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {l : Filter ι}

section Slutsky

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Coupling estimate for a bounded Lipschitz test function.** If `f` is `K`-Lipschitz with
oscillation at most `C`, then for `δ ≥ 0` the expectations of `f (Y ω)` and `f (X ω)` differ by
at most `K δ + C ν {δ ≤ dist (Y ω) (X ω)}`. The set is measured by the outer measure, so the
distance between `X` and `Y` need not be measurable. This is the bound in the proof of Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` (Rémy Degenne), whose argument is
adapted here to a pseudometric space and the outer measure. -/
theorem abs_integral_sub_integral_le_of_lipschitzWith {α : Type*} {_ : MeasurableSpace α}
    {ν : Measure α} [IsProbabilityMeasure ν] {f : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f)
    {C : ℝ} (hC : ∀ x y, dist (f x) (f y) ≤ C) {X Y : α → E} (hX : AEMeasurable X ν)
    (hY : AEMeasurable Y ν) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ ω, f (Y ω) ∂ν - ∫ ω, f (X ω) ∂ν| ≤ K * δ + C * ν.real {ω | δ ≤ dist (Y ω) (X ω)} := by
  -- `f` as a bounded continuous function, whose coercion `mkOfBound_coe` turns back into `f`
  let g : E →ᵇ ℝ := mkOfBound ⟨f, hK.continuous⟩ C hC
  have hint {V : α → E} (hV : AEMeasurable V ν) : Integrable (fun ω ↦ f (V ω)) ν := by
    simpa [g, Function.comp_def] using (g.integrable (ν.map V)).comp_aemeasurable hV
  -- Off the measurable hull `S` of `{δ ≤ dist Y X}` the integrand is at most `K δ`.
  set S := toMeasurable ν {ω | δ ≤ dist (Y ω) (X ω)}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hpt (ω : α) : |f (Y ω) - f (X ω)| ≤ K * δ + S.indicator (fun _ ↦ C) ω := by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, ← Real.dist_eq]
      linarith [hC (Y ω) (X ω), mul_nonneg K.coe_nonneg hδ]
    · have hlt : dist (Y ω) (X ω) < δ := not_le.1 fun h ↦ hω (subset_toMeasurable _ _ h)
      rw [Set.indicator_of_notMem hω, add_zero, ← Real.dist_eq]
      exact (hK.dist_le_mul _ _).trans (by gcongr)
  rw [← integral_sub (hint hY) (hint hX), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    ((integrable_const _).add ((integrable_const C).indicator hS)) (ae_of_all _ hpt)).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _) ((integrable_const C).indicator hS),
    integral_indicator_const _ hS]
  simp [S, Measure.real, measure_toMeasurable, mul_comm]

/-- **Converging together, with an iterated limit** (Billingsley, Theorem 3.2), on varying spaces.
Let `X k i` be random elements which approximate `Y i`, in the sense that for every `ε > 0` the
upper limit over `i` of the probability that `Y i` and `X k i` are at distance at least `ε` tends
to `0` in `k`. If `X k i → W k` in distribution for frequently many `k`, and `W k → Z` in
distribution, then `Y i → Z` in distribution. The filters are arbitrary, and the distances need not
be measurable. -/
theorem TendstoInDistribution.of_tendsto_limsup_measure_dist {κ : Type*} {m : Filter κ}
    {Ω'' : κ → Type*} [∀ k, MeasurableSpace (Ω'' k)] {ν : ∀ k, Measure (Ω'' k)}
    [∀ k, IsProbabilityMeasure (ν k)] {X : κ → ∀ i, Ω i → E} {Y : ∀ i, Ω i → E}
    {W : ∀ k, Ω'' k → E} {Z : Ω' → E} (hWZ : TendstoInDistribution W m Z ν μ')
    (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXW : ∃ᶠ k in m, TendstoInDistribution (X k) l (W k) μ (ν k))
    (hXY : ∀ ε > 0,
      Tendsto (fun k ↦ limsup (fun i ↦ μ i {ω | ε ≤ dist (Y i ω) (X k i ω)}) l) m (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ' := by
  have hZ := hWZ.aemeasurable_limit
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hWZ.forall_aemeasurable hZ] at hWZ
  refine .of_forall_lipschitzWith_integral_tendsto hY hZ fun g K hg ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Choose `δ` and `η` so that the coupling estimate is at most `ε / 2` if the tail is below `η`.
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) K
  obtain ⟨η, hη, hgη⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (2 * ‖g‖)
  -- Fix `k` for which the tail and the distance from `W k` to `Z` are small.
  obtain ⟨k, hXk, hWk, htail⟩ := (hXW.and_eventually
    ((Metric.tendsto_nhds.1 (hWZ g) (ε / 4) (by positivity)).and
      ((hXY δ hδ).eventually_lt_const (ENNReal.ofReal_pos.2 hη)))).exists
  have hXg := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hXk.forall_aemeasurable hXk.aemeasurable_limit).1 hXk g
  filter_upwards [Metric.tendsto_nhds.1 hXg (ε / 4) (by positivity),
    eventually_lt_of_limsup_lt htail] with i hi hηi
  have hreal : (μ i).real {ω | δ ≤ dist (Y i ω) (X k i ω)} ≤ η :=
    ENNReal.toReal_le_of_le_ofReal hη.le hηi.le
  have hYX := abs_integral_sub_integral_le_of_lipschitzWith hg g.dist_le_two_norm
    (hXk.forall_aemeasurable i) (hY i) hδ.le
  rw [← Real.dist_eq] at hYX
  linarith [dist_triangle4 (∫ ω, g (Y i ω) ∂μ i) (∫ ω, g (X k i ω) ∂μ i) (∫ ω, g (W k ω) ∂ν k)
    (∫ ω, g (Z ω) ∂μ'), mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ 2 * ‖g‖)]

/-- **Slutsky's lemma on varying spaces** (van der Vaart, Theorem 2.7 (iv)). If `X i → Z` in
distribution and `dist (Y i) (X i) → 0` in probability along any filter, with every `Y i` almost
everywhere measurable, then `Y i → Z` in distribution. The distance need not be measurable. -/
theorem TendstoInDistribution.of_tendstoInProbability_dist {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInDistribution Y l Z μ μ' := by
  -- This is the case of approximations which do not depend on `k`.
  refine (tendstoInDistribution_const (l := (⊤ : Filter Unit)) hXZ.aemeasurable_limit
    ).of_tendsto_limsup_measure_dist (X := fun _ ↦ X) hY (.of_forall fun _ ↦ hXZ) fun ε hε ↦ ?_
  have h := tendstoInProbability_iff_dist.1 hXY ε hε
  simp only [Real.dist_eq, sub_zero, abs_dist] at h
  rcases l.eq_or_neBot with rfl | _
  · simp
  · simp [h.limsup_eq]

/-- **Slutsky's lemma, joint form for two families at vanishing distance.** If `X i → Z` in
distribution and `dist (Y i) (X i) → 0` in probability along any filter, with every `Y i` almost
everywhere measurable, then `(Y i, X i) → (Z, Z)` in distribution. The open sets of `E × E` are
assumed measurable for the product σ-algebra, which holds for instance when `E` is second
countable. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability_dist [OpensMeasurableSpace (E × E)]
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : TendstoInProbability μ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, X i ω)) l (fun ω ↦ (Z ω, Z ω)) μ μ' := by
  have hX := hXZ.forall_aemeasurable
  -- first `(X i, X i) → (Z, Z)`, by composing with the diagonal
  have hdiag : TendstoInDistribution (fun i ω ↦ (X i ω, X i ω)) l (fun ω ↦ (Z ω, Z ω)) μ μ' :=
    hXZ.continuous_comp_of_measurable (g := fun x ↦ (x, x)) (by fun_prop) (by fun_prop)
  refine hdiag.of_tendstoInProbability_dist (fun i ↦ (hY i).prodMk (hX i)) ?_
  simpa only [Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_left] using hXY

end Slutsky

/-- **Slutsky's lemma without second countability** (van der Vaart, Theorem 2.7 (iv)). Let `X i`
and `Y i` be random elements of a seminormed group on one probability space, along any filter. If
`X i → Z` in distribution, `Y i - X i → 0` in measure and every `Y i` is almost everywhere
measurable, then `Y i → Z` in distribution. Mathlib's
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub` has the same conclusion, but assumes
a second countable Borel space and a countably generated filter; here the open sets need only be
measurable. -/
theorem tendstoInDistribution_of_tendstoInMeasure_sub_of_measurable {Ω'' F : Type*}
    [MeasurableSpace Ω''] {ν : Measure Ω''} [IsProbabilityMeasure ν] [SeminormedAddCommGroup F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {X : ι → Ω'' → F} (Y : ι → Ω'' → F)
    (Z : Ω' → F) (hXZ : TendstoInDistribution X l Z (fun _ ↦ ν) μ')
    (hXY : TendstoInMeasure ν (Y - X) l 0) (hY : ∀ i, AEMeasurable (Y i) ν) :
    TendstoInDistribution Y l Z (fun _ ↦ ν) μ' := by
  refine hXZ.of_tendstoInProbability_dist hY (tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_)
  simpa [Real.dist_eq, abs_dist, dist_eq_norm] using tendstoInMeasure_iff_norm.1 hXY ε hε

/-- **Slutsky's lemma, joint form** (van der Vaart, Theorem 2.7 (v)). If `Y i → Z` in
distribution and `W i → c` in probability for a constant `c`, with every `W i` almost everywhere
measurable, then `(Y i, W i) → (Z, c)` in distribution, along any filter. The open sets of
`E × F` are assumed measurable for the product σ-algebra, which holds for instance when one of the
two spaces is second countable. -/
theorem TendstoInDistribution.prodMk_of_tendstoInProbability {E F : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [PseudoMetricSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace (E × F)]
    {Y : ∀ i, Ω i → E} {W : ∀ i, Ω i → F} {Z : Ω' → E} {c : F}
    (hYZ : TendstoInDistribution Y l Z μ μ') (hW : ∀ i, AEMeasurable (W i) (μ i))
    (hWc : TendstoInProbability μ W l c) :
    TendstoInDistribution (fun i ω ↦ (Y i ω, W i ω)) l (fun ω ↦ (Z ω, c)) μ μ' := by
  have hY := hYZ.forall_aemeasurable
  -- first `(Y i, c) → (Z, c)`, by composing with `y ↦ (y, c)`
  have hc : TendstoInDistribution (fun i ω ↦ (Y i ω, c)) l (fun ω ↦ (Z ω, c)) μ μ' :=
    hYZ.continuous_comp_of_measurable (g := fun y ↦ (y, c)) (by fun_prop) (by fun_prop)
  refine hc.of_tendstoInProbability_dist (fun i ↦ (hY i).prodMk (hW i)) ?_
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  simpa only [Prod.dist_eq, dist_self, dist_nonneg, sup_of_le_right, Real.dist_eq, sub_zero,
    abs_dist] using tendstoInProbability_iff_dist.1 hWc ε hε

/-- **Slutsky's lemma for quotients.** If `X i → Z` in distribution and `W i → c` in probability
for a nonzero real `c`, with every `W i` almost everywhere measurable, then `X i / W i → Z / c` in
distribution, along any filter and on varying probability spaces. -/
theorem TendstoInDistribution.div_of_tendstoInProbability
    {X W : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z μ μ') (hW : ∀ i, AEMeasurable (W i) (μ i))
    (hWc : TendstoInProbability μ W l c) (hc : c ≠ 0) :
    TendstoInDistribution (fun i ω ↦ X i ω / W i ω) l (fun ω ↦ Z ω / c) μ μ' := by
  have hprod := hX.prodMk_of_tendstoInProbability (fun i ↦ (hW i).inv)
    (hWc.continuousAt_comp (g := fun x : ℝ ↦ x⁻¹) (continuousAt_inv₀ hc))
  simpa only [Function.comp_def, Pi.inv_apply, ← div_eq_mul_inv] using
    hprod.continuous_comp (g := fun p : ℝ × ℝ ↦ p.1 * p.2) continuous_mul

/-- Lower bound for `TendstoInDistribution.tendsto_measure_le_of_tendstoInProbability`. -/
private theorem eventually_lt_measure_le_of_tendstoInProbability
    {X W : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z μ μ') (hW : TendstoInProbability μ W l c)
    (hc : μ' {ω | Z ω = c} = 0) {a : ℝ≥0∞} (ha : a < μ' {ω | Z ω ≤ c}) :
    ∀ᶠ i in l, a < μ i {ω | X i ω ≤ W i ω} := by
  have hsub0 : {ω | Z ω ≤ c} ⊆ {ω | Z ω < c} ∪ {ω | Z ω = c} := fun ω h ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h ⊢
    exact h.lt_or_eq
  have hlt : μ' {ω | Z ω < c} = μ' {ω | Z ω ≤ c} :=
    le_antisymm (measure_mono fun ω (h : Z ω < c) ↦ h.le)
      ((measure_mono hsub0).trans ((measure_union_le _ _).trans_eq (by rw [hc, add_zero])))
  have hU : ⋃ n : ℕ, {ω | Z ω < c - ((n : ℝ) + 1)⁻¹} = {ω | Z ω < c} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (sub_lt_self _ (by positivity)), fun hω ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
    exact ⟨n, by rw [← one_div]; linarith⟩
  have hmon : Monotone fun n : ℕ ↦ {ω | Z ω < c - ((n : ℝ) + 1)⁻¹} := fun m n hmn ω hω ↦
    hω.trans_le (sub_le_sub_left (inv_anti₀ (by positivity) (by gcongr)) c)
  have hlim : Tendsto (fun n : ℕ ↦ μ' {ω | Z ω < c - ((n : ℝ) + 1)⁻¹}) atTop
      (𝓝 (μ' {ω | Z ω ≤ c})) := by
    simpa only [Function.comp_def, hU, hlt] using tendsto_measure_iUnion_atTop (μ := μ') hmon
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
  obtain ⟨m, ham, hmn⟩ := exists_between hn
  set δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hopen : μ' {ω | Z ω < c - δ} ≤ l.liminf fun i ↦ μ i {ω | X i ω < c - δ} := by
    simpa only [Measure.coe_toProbabilityMeasure, Set.preimage, Set.mem_Iio,
      Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable _) measurableSet_Iio,
      Measure.map_apply_of_aemeasurable hX.aemeasurable_limit measurableSet_Iio] using
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX.tendsto isOpen_Iio
  filter_upwards [eventually_lt_of_lt_liminf (hmn.trans_le hopen),
    (tendstoInProbability_iff_dist.1 hW δ (by positivity)).eventually
      (gt_mem_nhds (tsub_pos_of_lt ham))] with i hi hBi
  have hsub : {ω | X i ω < c - δ} ⊆ {ω | X i ω ≤ W i ω} ∪ {ω | δ ≤ dist (W i ω) c} := by
    intro ω hω
    by_cases hB : δ ≤ dist (W i ω) c
    · exact Or.inr hB
    · rw [not_le, Real.dist_eq, abs_lt] at hB
      exact Or.inl (by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hB.1])
  by_contra hnot
  have hsum : μ i {ω | X i ω ≤ W i ω} + μ i {ω | δ ≤ dist (W i ω) c} < m := by
    calc μ i {ω | X i ω ≤ W i ω} + μ i {ω | δ ≤ dist (W i ω) c}
        ≤ a + μ i {ω | δ ≤ dist (W i ω) c} := by gcongr; exact not_lt.1 hnot
      _ < a + (m - a) := ENNReal.add_lt_add_left (ne_top_of_lt ham) hBi
      _ = m := add_tsub_cancel_of_le ham.le
  exact (hi.trans_le ((measure_mono hsub).trans (measure_union_le _ _))).not_ge hsum.le

/-- Upper bound for `TendstoInDistribution.tendsto_measure_le_of_tendstoInProbability`. -/
private theorem eventually_measure_le_lt_of_tendstoInProbability
    {X W : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z μ μ') (hW : TendstoInProbability μ W l c)
    {b : ℝ≥0∞} (hb : μ' {ω | Z ω ≤ c} < b) :
    ∀ᶠ i in l, μ i {ω | X i ω ≤ W i ω} < b := by
  have hI : ⋂ n : ℕ, {ω | Z ω ≤ c + ((n : ℝ) + 1)⁻¹} = {ω | Z ω ≤ c} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun hω n ↦ hω.trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).trans (by rw [← one_div]; linarith)
  have hant : Antitone fun n : ℕ ↦ {ω | Z ω ≤ c + ((n : ℝ) + 1)⁻¹} := fun m n hmn ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (by gcongr)
  have hlim : Tendsto (fun n : ℕ ↦ μ' {ω | Z ω ≤ c + ((n : ℝ) + 1)⁻¹}) atTop
      (𝓝 (μ' {ω | Z ω ≤ c})) := by
    have hmeas (n : ℕ) : NullMeasurableSet {ω | Z ω ≤ c + ((n : ℝ) + 1)⁻¹} μ' := by
      simpa only [Set.preimage, Set.mem_Iic] using
        hX.aemeasurable_limit.nullMeasurableSet_preimage
          (measurableSet_Iic (a := c + ((n : ℝ) + 1)⁻¹))
    simpa only [Function.comp_def, hI] using
      tendsto_measure_iInter_atTop (μ := μ') hmeas hant ⟨0, measure_ne_top _ _⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hb)).exists
  obtain ⟨m, hnm, hmb⟩ := exists_between hn
  set δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hclosed : (l.limsup fun i ↦ μ i {ω | X i ω ≤ c + δ}) ≤ μ' {ω | Z ω ≤ c + δ} := by
    simpa only [Measure.coe_toProbabilityMeasure, Set.preimage, Set.mem_Iic,
      Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable _) measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hX.aemeasurable_limit measurableSet_Iic] using
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto isClosed_Iic
  filter_upwards [eventually_lt_of_limsup_lt (hclosed.trans_lt hnm),
    (tendstoInProbability_iff_dist.1 hW δ (by positivity)).eventually
      (gt_mem_nhds (tsub_pos_of_lt hmb))] with i hi hBi
  have hsub : {ω | X i ω ≤ W i ω} ⊆ {ω | X i ω ≤ c + δ} ∪ {ω | δ ≤ dist (W i ω) c} := by
    intro ω hω
    by_cases hB : δ ≤ dist (W i ω) c
    · exact Or.inr hB
    · rw [not_le, Real.dist_eq, abs_lt] at hB
      exact Or.inl (by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [hB.2])
  calc μ i {ω | X i ω ≤ W i ω}
      ≤ μ i {ω | X i ω ≤ c + δ} + μ i {ω | δ ≤ dist (W i ω) c} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ m + μ i {ω | δ ≤ dist (W i ω) c} := by gcongr
    _ < m + (b - m) := ENNReal.add_lt_add_left (ne_top_of_lt hmb) hBi
    _ = b := add_tsub_cancel_of_le hmb.le

/-- **Portmanteau theorem with a random threshold.** If `X i → Z` in distribution and `W i → c` in
probability, and `Z` does not charge `{c}`, then `μ i {ω | X i ω ≤ W i ω} → μ' {ω | Z ω ≤ c}`,
along any filter and on varying probability spaces. No measurability of `W i` is required. -/
theorem TendstoInDistribution.tendsto_measure_le_of_tendstoInProbability
    {X W : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z μ μ') (hW : TendstoInProbability μ W l c)
    (hc : μ' {ω | Z ω = c} = 0) :
    Tendsto (fun i ↦ μ i {ω | X i ω ≤ W i ω}) l (𝓝 (μ' {ω | Z ω ≤ c})) :=
  tendsto_order.2
    ⟨fun _ ha ↦ eventually_lt_measure_le_of_tendstoInProbability hX hW hc ha,
      fun _ hb ↦ eventually_measure_le_lt_of_tendstoInProbability hX hW hb⟩

/-- **Convergence in distribution implies boundedness in probability.** If `X i → Z` in
distribution along `l`, then `X` is bounded in probability along `l`. -/
theorem TendstoInDistribution.isBoundedInProbabilityAlong {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} (h : TendstoInDistribution X l Z μ μ') :
    IsBoundedInProbabilityAlong μ X l := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := h.exists_measure_nnnorm_ge_le (ENNReal.ofReal_pos.2 hε)
  refine ⟨R + 1, by positivity, hR.mono fun i hi ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans (ENNReal.toReal_le_of_le_ofReal hε.le hi)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  linarith

end MeasureTheory
