/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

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
measurable for the product σ-algebra (for instance when one factor is second countable). A family
converging in distribution is bounded in probability, and converges in probability if its limit is
almost surely constant (van der Vaart, Theorem 2.7 (iii)).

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
* `MeasureTheory.TendstoInDistribution.of_dist_le`: the case in which `dist (Y i) (X i) ≤ c i`
  almost surely, for real numbers `c i → 0`.
* `MeasureTheory.tendsto_integral_of_tendstoInProbability_dist`: Slutsky's lemma for integrals of
  bounded continuous functions, under measures which need not be probability measures.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability_dist`: under the hypotheses of
  Slutsky's lemma, the two families converge jointly, to the diagonal.
* `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub_of_measurable`: Slutsky's lemma in
  Mathlib's form, `Y i - X i → 0` in measure on one space, without second countability.
* `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInProbability`: the joint form with a
  constant limit.
* `MeasureTheory.TendstoInDistribution.tendstoInProbability_of_ae_eq_const`: convergence in
  distribution to an almost surely constant limit implies convergence in probability.
* `MeasureTheory.TendstoInDistribution.isBoundedInProbabilityAlong`: convergence in distribution
  implies boundedness in probability.
* `MeasureTheory.TendstoInDistribution.sub_div_of_tendsto_sub_div`: if `(Y i - b i) / a i → Z` in
  distribution and `(b i - b' i) / a i → c`, then `(Y i - b' i) / a i → Z + c` in distribution.
* `MeasureTheory.TendstoInDistribution.smul_of_tendsto`: if `X i → Z` in distribution and the
  scalars `c i` converge to `a`, then `c i • X i → a • Z` in distribution.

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

/-- **Slutsky's lemma with deterministic bounds.** If `X i → Z` in distribution and, eventually
along `l`, almost surely `dist (Y i) (X i) ≤ c i` for real numbers `c i → 0`, with every `Y i`
almost everywhere measurable, then `Y i → Z` in distribution. -/
theorem TendstoInDistribution.of_dist_le {X Y : ∀ i, Ω i → E} {Z : Ω' → E} {c : ι → ℝ}
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hXZ : TendstoInDistribution X l Z μ μ')
    (hXY : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, dist (Y i ω) (X i ω) ≤ c i) (hc : Tendsto c l (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ' := by
  refine hXZ.of_tendstoInProbability_dist hY <| tendstoInProbability_iff_dist.2 fun ε hε ↦
    tendsto_const_nhds.congr' ?_
  filter_upwards [hXY, hc.eventually_lt_const hε] with i hi hci
  refine (measure_eq_zero_iff_ae_notMem.2 (hi.mono fun ω hω hmem ↦ ?_)).symm
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_dist] at hmem
  exact (hmem.trans hω).not_gt hci

/-- **Slutsky's lemma for test functions, under measures of any mass.** Let `P` be a finite nonzero
measure. Suppose that `∫ F(X i) ∂ρ i → ∫ F(Z) ∂P` for every bounded continuous `F`, and that
`dist (Y i) (X i) → 0` in probability under the measures `ρ i`, with all the `X i`, `Y i` and `Z`
almost everywhere measurable. Then `∫ F(Y i) ∂ρ i → ∫ F(Z) ∂P` for every bounded continuous `F`. The
`ρ i` need not be probability measures, nor finite; the first hypothesis, for `F = 1`, implies that
the real numbers `(ρ i).real univ` tend to the total mass of `P`. -/
theorem tendsto_integral_of_tendstoInProbability_dist {ρ : ∀ i, Measure (Ω i)} {P : Measure Ω'}
    [IsFiniteMeasure P] [NeZero P] {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (ρ i)) (hY : ∀ i, AEMeasurable (Y i) (ρ i))
    (hZ : AEMeasurable Z P)
    (hXZ : ∀ F : E →ᵇ ℝ, Tendsto (fun i ↦ ∫ ω, F (X i ω) ∂ρ i) l (𝓝 (∫ ω, F (Z ω) ∂P)))
    (hXY : TendstoInProbability ρ (fun i ω ↦ dist (Y i ω) (X i ω)) l 0)
    (F : E →ᵇ ℝ) : Tendsto (fun i ↦ ∫ ω, F (Y i ω) ∂ρ i) l (𝓝 (∫ ω, F (Z ω) ∂P)) := by
  have hP : P.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  have hmass : Tendsto (fun i ↦ (ρ i).real Set.univ) l (𝓝 (P.real Set.univ)) := by
    simpa using hXZ (BoundedContinuousFunction.const _ 1)
  -- Keep the indices for which `ρ i` can be normalized to a probability measure `κ i`.
  let S : Set ι := {i | (ρ i).real Set.univ ≠ 0}
  have hS : Set.range ((↑) : S → ι) ∈ l := by
    rw [Subtype.range_coe]
    exact hmass.eventually_ne hP
  have hmassS := hmass.comp (tendsto_comap (f := ((↑) : S → ι)))
  let κ (j : S) : Measure (Ω j) := (ρ j Set.univ)⁻¹ • ρ j
  have hρ (j : S) : ρ j Set.univ ≠ 0 ∧ ρ j Set.univ ≠ ∞ := ENNReal.toReal_ne_zero.1 j.property
  have (j : S) : IsProbabilityMeasure (κ j) := ⟨ENNReal.inv_mul_cancel (hρ j).1 (hρ j).2⟩
  have hmeas {V : ∀ i, Ω i → E} (hV : ∀ i, AEMeasurable (V i) (ρ i)) (j : S) :
      AEMeasurable (V j) (κ j) := (hV j).smul_measure _
  have hZP : AEMeasurable Z ((P Set.univ)⁻¹ • P) := hZ.smul_measure _
  have hXκ : TendstoInDistribution (fun (j : S) ↦ X j) (comap (↑) l) Z κ
      ((P Set.univ)⁻¹ • P) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (hmeas hX) hZP).2 fun G ↦ ?_
    simpa [κ, integral_smul_measure, Measure.real] using
      (hmassS.inv₀ hP).mul ((hXZ G).comp tendsto_comap)
  -- The normalization multiplies the tails by numbers which converge in `ℝ≥0∞`.
  have hXYκ : TendstoInProbability κ (fun (j : S) ω ↦ dist (Y j ω) (X j ω)) (comap (↑) l) 0 := by
    refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
    have hmassE : Tendsto (fun j : S ↦ ρ j Set.univ) (comap (↑) l) (𝓝 (P Set.univ)) := by
      simpa [Function.comp_def, ofReal_measureReal, (hρ _).2] using
        ENNReal.tendsto_ofReal hmassS
    simpa [κ] using ENNReal.Tendsto.mul hmassE.inv (.inr ENNReal.zero_ne_top)
      ((tendstoInProbability_iff_dist.1 hXY ε hε).comp tendsto_comap)
      (.inr (ENNReal.inv_ne_top.2 (NeZero.ne _)))
  have hF := hmassS.mul ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (hmeas hY)
    hZP).1 (hXκ.of_tendstoInProbability_dist (hmeas hY) hXYκ) F)
  rw [← tendsto_comap'_iff hS]
  refine (hF.congr fun j ↦ ?_).trans_eq ?_
  · simp [κ, integral_smul_measure, ← measureReal_def, mul_inv_cancel_left₀ j.property]
  · simp [integral_smul_measure, ← measureReal_def, mul_inv_cancel_left₀ hP]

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

/-- **Convergence in distribution to a constant** (van der Vaart, Theorem 2.7 (iii)). If `X i → Z`
in distribution along any filter and `Z` is almost surely equal to a constant `c`, then `X i → c` in
probability. -/
theorem TendstoInDistribution.tendstoInProbability_of_ae_eq_const {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {X : ∀ i, Ω i → E} {Z : Ω' → E} {c : E}
    (h : TendstoInDistribution X l Z μ μ') (hZ : ∀ᵐ ω ∂μ', Z ω = c) :
    TendstoInProbability μ X l c := by
  have hc : μ'.map Z = (Measure.dirac c).map id := by
    rw [Measure.map_congr (show Z =ᵐ[μ'] fun _ ↦ c from hZ)]
    simp
  exact tendstoInOuterDistribution_dirac_iff.1 (h.congr_map h.forall_aemeasurable
    aemeasurable_id (.of_forall fun _ ↦ rfl) hc).tendstoInOuterDistribution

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

/-- **Change of centering.** Let the random variables `Y i` take values in a normed division ring
with its Borel `σ`-algebra. If `(Y i - b i) / a i` converges in distribution to `Z` and
`(b i - b' i) / a i → c`, then `(Y i - b' i) / a i` converges in distribution to `Z + c`, along any
filter. There is no condition on the constants `a i`. -/
theorem TendstoInDistribution.sub_div_of_tendsto_sub_div {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {Y : ∀ i, Ω i → 𝕜} {Z : Ω' → 𝕜} {a b b' : ι → 𝕜} {c : 𝕜}
    (h : TendstoInDistribution (fun i ω ↦ (Y i ω - b i) / a i) l Z μ μ')
    (hc : Tendsto (fun i ↦ (b i - b' i) / a i) l (𝓝 c)) :
    TendstoInDistribution (fun i ω ↦ (Y i ω - b' i) / a i) l (fun ω ↦ Z ω + c) μ μ' := by
  have heq (i : ι) (ω : Ω i) : (Y i ω - b' i) / a i = (Y i ω - b i) / a i + (b i - b' i) / a i := by
    rw [← add_div, sub_add_sub_cancel]
  -- The translates by `(b i - b' i) / a i` and by `c` are at distance `‖(b i - b' i) / a i - c‖`.
  refine (h.continuous_comp (continuous_add_const c)).of_tendstoInProbability_dist (fun i ↦ ?_) ?_
  · simp only [heq]
    exact (continuous_add_const _).measurable.comp_aemeasurable (h.forall_aemeasurable i)
  · simp only [heq, Function.comp_apply, dist_add_left]
    exact (tendsto_iff_dist_tendsto_zero.1 hc).tendstoInProbability_const

/-- **Change of scale.** If `X i` converges in distribution to `Z` and the deterministic scalars
`c i` converge to `a`, then `c i • X i` converges in distribution to `a • Z`, along any filter. The
scalar action has to be bounded, as that of `ℝ≥0` on itself, and multiplication by each fixed scalar
has to be measurable. -/
theorem TendstoInDistribution.smul_of_tendsto {𝕜 E : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜]
    [PseudoMetricSpace E] [Zero E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableConstSMul 𝕜 E] {X : ∀ i, Ω i → E} {Z : Ω' → E}
    {c : ι → 𝕜} {a : 𝕜} (h : TendstoInDistribution X l Z μ μ') (hc : Tendsto c l (𝓝 a)) :
    TendstoInDistribution (fun i ω ↦ c i • X i ω) l (fun ω ↦ a • Z ω) μ μ' := by
  refine (h.continuous_comp_of_measurable (continuous_const_smul a)
    (measurable_const_smul a)).of_tendstoInProbability_dist
      (fun i ↦ (h.forall_aemeasurable i).const_smul (c i)) ?_
  -- The distance of `c i • X i` to `a • X i` is at most `dist (X i) 0 * dist (c i) a`.
  have hX := (h.continuous_comp (continuous_id.dist (continuous_const (y := (0 : E)))))
    |>.isBoundedInProbabilityAlong
  refine (hX.smul_tendstoInProbability_zero
    (tendsto_iff_dist_tendsto_zero.1 hc).tendstoInProbability_const).of_dist_le
      (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
  simpa [mul_comm] using dist_pair_smul (c i) a (X i ω)

end MeasureTheory
