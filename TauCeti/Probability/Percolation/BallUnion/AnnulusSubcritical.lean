/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Inequality
import TauCeti.Probability.Percolation.BallUnion.Renormalisation.AnnulusCrossing
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The annulus-subcritical phase of the Poisson Boolean model is open

Consider the Poisson Boolean model on `ℝ^d` with radius law `ν`, and let `Λ̂(ν)` be the set
`TauCeti.annulusSubcriticalSet d ν` of the positive intensities at which the probability that a
component of the union of the balls meets both spheres of radii `r` and `2 r` tends to `0` as
`r → ∞`. This file proves that for a finite radius law the set `Λ̂(ν)` is open, and that percolation
has probability `0` at each of its points. So at an annulus-subcritical intensity the model is
strictly below the critical intensity.

Write `π_γ(α)` for the renormalisation probability `m.renormProb γ ν α` and `ε(α)` for the tail
moment `ν.radiusTail d α`. The proof has three parts, stated for a real normed space of finite
dimension `d` with an additive Haar measure `m`.

* A single ball of radius `ρ ≥ 8 r` centred within `ρ / 2` of the origin crosses the annulus. So
  crossings can only become unlikely if `ε(α) → 0`, whatever the radius law.
* If `ε(α) → 0`, then for large `M` the bound `2 * 3381 ^ d * π_γ(α) ≤ 1` on the single decade
  `[M, 10 M]` implies `π_γ(α) → 0`: the renormalisation inequality carries the bound to all larger
  scales, and then contracts. The size of `M` depends only on an upper bound for `γ`.
* On a bounded set of scales, `π_γ` changes little when `γ` changes little, because by superposition
  `π_{γ + η}(α) ≤ π_γ(α) + η m(B(0, 10 α)) ν((0, ∞))`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.one_sub_expNeg_le_measure_crossesAnnulus`: the lower
  bound for the crossing probability through one ball.
* `MeasureTheory.Measure.eventually_tendsto_renormProb_of_forall_mem_Icc`: the criterion on one
  decade of scales.
* `MeasureTheory.Measure.exists_lt_tendsto_renormProb`: decay of the renormalisation probability
  persists at some larger intensity.
* `TauCeti.isOpen_annulusSubcriticalSet`: the set `Λ̂(ν)` is open.
* `TauCeti.booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet`: no percolation at an
  annulus-subcritical intensity;
  `TauCeti.coe_lt_booleanCriticalIntensity_of_mem_annulusSubcriticalSet`: such an intensity is
  smaller than the critical one.
* `TauCeti.lintegral_ofReal_pow_lt_top_of_mem_annulusSubcriticalSet`: if `Λ̂(ν)` is nonempty, then
  `ν` has a finite moment of order `d`.

## References

* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Theorem 11 and Lemma 13.
* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Lemmas 3.7 and 3.9.
-/

public section

open Filter MeasureTheory Measure Metric Module Set TauCeti.Probability

open scoped ENNReal NNReal Topology

/-! ### Crossing an annulus with one ball -/

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `α > 0`, the balls of radius `ρ ≥ α` centred in `ball 0 (ρ / 2)` have mass at least
`m (ball 0 2⁻¹)` times the tail moment of `ν`. -/
private theorem mul_radiusTail_le_prod (m : Measure E) [m.IsAddHaarMeasure] (ν : Measure ℝ)
    [SigmaFinite ν] {α : ℝ} (hα : 0 < α) :
    m (ball 0 2⁻¹) * ν.radiusTail (finrank ℝ E) α ≤
      m.prod ν {p | α ≤ p.2 ∧ ‖p.1‖ < p.2 * 2⁻¹} := by
  have ht : MeasurableSet {p : E × ℝ | α ≤ p.2 ∧ ‖p.1‖ < p.2 * 2⁻¹} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_fst.norm (measurable_snd.mul_const _))
  rw [prod_apply_symm ht, radiusTail_def, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_mono fun ρ ↦ ?_
  by_cases hρ : ρ ∈ Ici α
  case neg => simp [indicator_of_notMem hρ]
  have hρ0 : 0 < ρ := hα.trans_le hρ
  rw [indicator_of_mem hρ, ← ENNReal.ofReal_pow hρ0.le, mul_comm,
    ← addHaar_ball_mul_of_pos m 0 hρ0]
  exact measure_mono fun c hc ↦ ⟨hρ, mem_ball_zero_iff.1 hc⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SigmaFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure (E × ℝ)}

/-- **One ball crosses an annulus.** In a Poisson Boolean model on a space of positive dimension
`d`, a point of norm `r > 0` and a point of norm `2 * r` lie in one component of the union of the
balls with probability at least `1 - exp (-γ m(B(0, 1 / 2)) ε(8 r))`. -/
theorem IsPoissonRandomMeasure.one_sub_expNeg_le_measure_crossesAnnulus [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) {r : ℝ} (hr : 0 < r) :
    1 - (ENNReal.expNeg (γ * (m (ball 0 2⁻¹) * ν.radiusTail (finrank ℝ E) (8 * r))) : ℝ≥0∞) ≤
      P {ω | (N ω).CrossesAnnulus r} := by
  have := h.isProbabilityMeasure
  let A : Set (E × ℝ) := {p | 8 * r ≤ p.2 ∧ ‖p.1‖ < p.2 * 2⁻¹}
  have hA : MeasurableSet A := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_fst.norm (measurable_snd.mul_const _))
  have hm : MeasurableSet {ω | N ω A = 0} :=
    (measurable_coe hA).comp h.measurable (measurableSet_singleton 0)
  calc 1 - (ENNReal.expNeg (γ * (m (ball 0 2⁻¹) *
          ν.radiusTail (finrank ℝ E) (8 * r))) : ℝ≥0∞)
      ≤ 1 - (ENNReal.expNeg ((γ • m.prod ν) A) : ℝ≥0∞) := by
        refine ENNReal.monotone_one_sub_expNeg ?_
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
        gcongr
        exact mul_radiusTail_le_prod m ν (by positivity)
    _ = P {ω | N ω A ≠ 0} := by
        rw [← h.measure_apply_eq_zero_eq_expNeg hA, ← prob_compl_eq_one_sub hm]
        rfl
    _ ≤ P {ω | (N ω).CrossesAnnulus r} := by
        refine measure_mono fun ω hω ↦ crossesAnnulus_of_measure_ne_zero hr fun h0 ↦ hω ?_
        refine measure_mono_null (fun p hp ↦ ?_) h0
        rw [mem_ofPred_eq]
        linarith [hp.1, hp.2]

/-- **Unlikely crossings force a vanishing tail moment.** If the probability of crossing the annulus
between the spheres of radii `r` and `2 * r` tends to `0` in a Poisson Boolean model of positive
intensity, on a space of positive dimension `d`, then the tail moment of order `d` of the radius law
tends to `0`. -/
theorem IsPoissonRandomMeasure.tendsto_radiusTail_of_tendsto_measure_crossesAnnulus [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0)
    (hN : Tendsto (fun r : ℝ ↦ P {ω | (N ω).CrossesAnnulus r}) atTop (𝓝 0)) :
    Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0) := by
  have hlim := tendsto_atTop_iInf (ν.radiusTail_antitone (finrank ℝ E))
  set L : ℝ≥0∞ := ⨅ α, ν.radiusTail (finrank ℝ E) α
  suffices hL : L = 0 by rwa [hL] at hlim
  -- The bound through one ball holds with the limit `L` in place of the tail moment.
  have hle : 1 - (ENNReal.expNeg (γ * (m (ball (0 : E) 2⁻¹) * L)) : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto hN ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    refine le_trans ?_ (h.one_sub_expNeg_le_measure_crossesAnnulus hr)
    refine ENNReal.monotone_one_sub_expNeg ?_
    gcongr
    exact iInf_le _ _
  by_contra hL
  refine (ENNReal.expNeg_lt_one ?_).not_ge (tsub_nonpos.1 hle)
  exact mul_ne_zero (ENNReal.coe_ne_zero.2 hγ)
    (mul_ne_zero (measure_ball_pos m 0 (by norm_num)).ne' hL)

/-- **No percolation when renormalisation events become unlikely.** If the renormalisation
probability and the tail moment of the radius law both tend to `0` at large scales, then the cluster
of the origin in a Poisson Boolean model is almost surely bounded. -/
theorem IsPoissonRandomMeasure.measure_percolates_eq_zero_of_tendsto_renormProb
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0))
    (hε : Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0)) :
    P {ω | (N ω).Percolates} = 0 := by
  have hlim : Tendsto (fun α ↦ m.renormProb γ ν α +
      γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α) atTop (𝓝 0) := by
    simpa using hπ.add (ENNReal.Tendsto.const_mul hε
      (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne)))
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun α hα ↦ ?_))
  refine (measure_mono fun ω hω ↦ ?_).trans (h.measure_le_clusterDiam_le hα)
  rw [mem_ofPred_eq, percolates_iff_clusterDiam_eq_top.1 hω]
  exact le_top

end TauCeti.Probability

/-! ### Decay of the renormalisation probability at nearby intensities -/

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ}

/-- Where the renormalisation probability is at most `(2 * 3381 ^ d)⁻¹`, the renormalisation
inequality is a contraction by the factor `1 / 2`, up to the contribution of the large balls. -/
private theorem renormProb_ten_mul_le_half_mul_add [SigmaFinite ν] {α : ℝ}
    (h : m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹) :
    m.renormProb γ ν (10 * α) ≤ 2⁻¹ * m.renormProb γ ν α +
      γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α := by
  refine (renormProb_ten_mul_le m γ ν α).trans ?_
  rw [sq, ← mul_assoc]
  gcongr
  calc 3381 ^ finrank ℝ E * m.renormProb γ ν α
      ≤ 3381 ^ finrank ℝ E * (2 * 3381 ^ finrank ℝ E)⁻¹ := by gcongr
    _ = 2⁻¹ := by
        rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
          ENNReal.mul_inv_cancel (by simp) (by finiteness), mul_one]

/-- If the renormalisation probability is at most `δ = (2 * 3381 ^ d)⁻¹` on the decade `[M, 10 M]`,
and the contribution of the balls of radius at least `M` to the renormalisation inequality is at
most `δ / 2`, then the renormalisation probability is at most `δ` at every scale `α ≥ M`. -/
private theorem renormProb_le_of_forall_mem_Icc [SigmaFinite ν] {M : ℝ} (hM : 0 < M)
    (hε : γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) M ≤ (2 * 3381 ^ finrank ℝ E)⁻¹ / 2)
    (hπ : ∀ α ∈ Icc M (10 * M), m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹) {α : ℝ}
    (hα : M ≤ α) : m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹ := by
  -- Induction over the decades `[M, 10 ^ (n + 1) * M]`.
  have hdecade (n : ℕ) : ∀ β, M ≤ β → β ≤ 10 ^ n * (10 * M) →
      m.renormProb γ ν β ≤ (2 * 3381 ^ finrank ℝ E)⁻¹ := by
    induction n with
    | zero => exact fun β h1 h2 ↦ hπ β ⟨h1, by simpa using h2⟩
    | succ n ih =>
      intro β h1 h2
      rcases le_or_gt β (10 * M) with h | h
      · exact hπ β ⟨h1, h⟩
      have hβ : M ≤ β / 10 := by linarith
      calc m.renormProb γ ν β = m.renormProb γ ν (10 * (β / 10)) := by
            rw [mul_div_cancel₀ _ (by norm_num)]
        _ ≤ 2⁻¹ * m.renormProb γ ν (β / 10) +
              γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) (β / 10) :=
            renormProb_ten_mul_le_half_mul_add (ih _ hβ (by rw [pow_succ] at h2; linarith))
        _ ≤ 2⁻¹ * (2 * 3381 ^ finrank ℝ E)⁻¹ + (2 * 3381 ^ finrank ℝ E)⁻¹ / 2 := by
            gcongr
            · exact ih _ hβ (by rw [pow_succ] at h2; linarith)
            · refine le_trans ?_ hε
              gcongr
              exact ν.radiusTail_antitone _ hβ
        _ = (2 * 3381 ^ finrank ℝ E)⁻¹ := by
            rw [mul_comm, ← div_eq_mul_inv, ENNReal.add_halves]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (α / (10 * M)) (by norm_num : (1 : ℝ) < 10)
  exact hdecade n α hα ((div_le_iff₀ (by positivity)).1 hn.le)

/-- **A criterion on one decade of scales.** Let the tail moment of order `d` of the radius law tend
to `0`, and let `Γ` be a bound for the intensities. For all large `M`, if the renormalisation
probability at an intensity `γ ≤ Γ` is at most `1 / (2 * 3381 ^ d)` on the decade `[M, 10 * M]`,
then it tends to `0` at large scales. -/
theorem eventually_tendsto_renormProb_of_forall_mem_Icc [SigmaFinite ν]
    (hε : Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0)) (Γ : ℝ≥0) :
    ∀ᶠ M : ℝ in atTop, ∀ γ ≤ Γ,
      (∀ α ∈ Icc M (10 * M), m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹) →
        Tendsto (m.renormProb γ ν) atTop (𝓝 0) := by
  have hg (γ : ℝ≥0) : Tendsto (fun α ↦ γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hε
      (.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ball_lt_top (μ := m)).ne))
  have hδ : (0 : ℝ≥0∞) < (2 * 3381 ^ finrank ℝ E)⁻¹ / 2 :=
    ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by finiteness))
  filter_upwards [(hg Γ).eventually_le_const hδ, eventually_gt_atTop 0] with M hM hM0 γ hγ hπ
  have hle {α : ℝ} (hα : M ≤ α) : m.renormProb γ ν α ≤ (2 * 3381 ^ finrank ℝ E)⁻¹ :=
    renormProb_le_of_forall_mem_Icc hM0 (le_trans (by gcongr) hM) hπ hα
  -- The upper limit `L` satisfies `L ≤ L / 2`, and it is finite.
  set L := limsup (m.renormProb γ ν) atTop
  have hL : L ≤ 2⁻¹ * L := by
    calc L = limsup (fun α ↦ m.renormProb γ ν (10 * α)) atTop := by
          have : Filter.map (fun α : ℝ ↦ 10 * α) atTop = atTop :=
            (OrderIso.mulLeft₀ (10 : ℝ) (by norm_num)).map_atTop
          exact (congrArg (limsup (m.renormProb γ ν)) this).symm.trans (limsup_comp _ _ _).symm
      _ ≤ limsup ((fun α ↦ 2⁻¹ * m.renormProb γ ν α) +
            fun α ↦ γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α) atTop :=
          limsup_le_limsup ((eventually_ge_atTop M).mono fun α hα ↦
            renormProb_ten_mul_le_half_mul_add (hle hα))
      _ = 2⁻¹ * L := by
          rw [ENNReal.limsup_add_of_right_tendsto_zero (hg γ),
            ENNReal.limsup_const_mul_of_ne_top (by simp)]
  have hL1 : L ≤ 1 := limsup_le_of_le (by isBoundedDefault) (.of_forall (renormProb_le_one m γ ν))
  refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
  by_contra! h0
  refine hL.not_gt ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact ENNReal.half_lt_self h0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hL1)

/-- **Decay of the renormalisation probability is an open condition.** Let `ν` be a finite measure
whose tail moment of order `d` tends to `0`. If the renormalisation probability tends to `0` at
large scales at the intensity `γ`, then it does so at some larger intensity. -/
theorem exists_lt_tendsto_renormProb [IsFiniteMeasure ν]
    (hε : Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0))
    (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0)) :
    ∃ γ' > γ, Tendsto (m.renormProb γ' ν) atTop (𝓝 0) := by
  set δ : ℝ≥0∞ := (2 * 3381 ^ finrank ℝ E)⁻¹
  have hδ : 0 < δ / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (by finiteness))
  -- On a decade `[M, 10 M]` far out, the probability at `γ` is at most half the threshold.
  obtain ⟨M, hcrit, hM⟩ := ((eventually_tendsto_renormProb_of_forall_mem_Icc (m := m) hε
    (γ + 1)).and (eventually_forall_ge_atTop.2 (hπ.eventually_le_const hδ))).exists
  -- A small increase `η` of the intensity adds at most the other half.
  obtain ⟨η, hη0, hη⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.mul_ne_top (measure_ball_lt_top (μ := m) (x := 0) (r := 100 * M)).ne
      (measure_ne_top ν (Ioi 0))) hδ.ne'
  refine ⟨γ + min η 1, lt_add_of_pos_right γ (lt_min hη0 one_pos),
    hcrit _ (by gcongr; exact min_le_right _ _) fun α hα ↦ ?_⟩
  calc m.renormProb (γ + min η 1) ν α
      ≤ m.renormProb γ ν α + (min η 1 : ℝ≥0) * m (ball 0 (10 * α)) * ν (Ioi 0) :=
        renormProb_add_le m γ _ ν α
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        · exact hM α hα.1
        · refine le_trans ?_ hη.le
          rw [mul_assoc]
          gcongr ?_ * (m ?_ * _)
          · exact_mod_cast min_le_left _ _
          · exact ball_subset_ball (by linarith [hα.2])
    _ = δ := ENNReal.add_halves δ

end MeasureTheory.Measure

/-! ### The set of annulus-subcritical intensities -/

namespace TauCeti

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ}

/-- In dimension `0` there is no point of positive norm, so no annulus is ever crossed, and every
positive intensity is annulus-subcritical. -/
@[simp]
theorem annulusSubcriticalSet_zero (ν : Measure ℝ) [SigmaFinite ν] :
    annulusSubcriticalSet 0 ν = Ioi 0 := by
  ext γ
  refine mem_annulusSubcriticalSet_iff.trans (and_iff_left ?_)
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
  refine (measure_mono_null (t := ∅) (fun μ hμ ↦ ?_) measure_empty).symm
  obtain ⟨x, -, hx, -⟩ := crossesAnnulus_iff.1 hμ
  rw [Subsingleton.elim x 0, norm_zero] at hx
  exact hr.ne hx

/-- At an annulus-subcritical intensity in positive dimension `d`, the tail moment of order `d` of
the radius law tends to `0`. -/
theorem tendsto_radiusTail_of_mem_annulusSubcriticalSet [NeZero d] [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : Tendsto (ν.radiusTail d) atTop (𝓝 0) := by
  obtain ⟨hγ0, hlim⟩ := mem_annulusSubcriticalSet_iff.1 hγ
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν
    ).tendsto_radiusTail_of_tendsto_measure_crossesAnnulus hγ0.ne' hlim

/-- If some intensity is annulus-subcritical, then the finite radius law `ν` has a finite moment of
order `d`. -/
theorem lintegral_ofReal_pow_lt_top_of_mem_annulusSubcriticalSet [IsFiniteMeasure ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < ∞ := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have := NeZero.mk hd
  obtain ⟨M, hM⟩ := ((tendsto_radiusTail_of_mem_annulusSubcriticalSet hγ).eventually_lt_const
    ENNReal.zero_lt_top).exists
  rw [radiusTail_def] at hM
  rw [← lintegral_add_compl _ (measurableSet_Ici (a := M)), compl_Ici]
  refine ENNReal.add_lt_top.2 ⟨hM, ?_⟩
  calc ∫⁻ ρ in Iio M, ENNReal.ofReal ρ ^ d ∂ν ≤ ∫⁻ _ in Iio M, ENNReal.ofReal M ^ d ∂ν :=
        setLIntegral_mono measurable_const fun ρ hρ ↦ by
          gcongr
          exact (mem_Iio.1 hρ).le
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _)

/-- **No percolation at an annulus-subcritical intensity.** -/
theorem booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : booleanLaw d γ ν {μ | μ.Percolates} = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact measure_mono_null (t := ∅) (fun μ hμ ↦ percolates_iff.1 hμ
      (Set.toFinite _).isBounded) measure_empty
  have := NeZero.mk hd
  exact (isPoissonRandomMeasure_booleanLaw d γ ν
    ).measure_percolates_eq_zero_of_tendsto_renormProb
    (tendsto_renormProb_of_mem_annulusSubcriticalSet hγ)
    (by simpa using tendsto_radiusTail_of_mem_annulusSubcriticalSet hγ)

/-- For a finite radius law, some intensity above a given annulus-subcritical intensity is again
annulus-subcritical. -/
theorem exists_lt_mem_annulusSubcriticalSet [IsFiniteMeasure ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : ∃ γ' ∈ annulusSubcriticalSet d ν, γ < γ' := by
  have hγ0 := (mem_annulusSubcriticalSet_iff.1 hγ).1
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨γ + 1, by simp, lt_add_one γ⟩
  have := NeZero.mk hd
  have hε := tendsto_radiusTail_of_mem_annulusSubcriticalSet hγ
  obtain ⟨γ', hlt, hπ⟩ := exists_lt_tendsto_renormProb (by simpa using hε)
    (tendsto_renormProb_of_mem_annulusSubcriticalSet hγ)
  exact ⟨γ', (mem_annulusSubcriticalSet_iff_tendsto_renormProb hε).2 ⟨hγ0.trans hlt, hπ⟩, hlt⟩

variable (d ν) in
/-- **The annulus-subcritical phase is open.** For a finite radius law `ν`, the set of positive
intensities at which the probability of crossing the annulus between the spheres of radii `r` and
`2 * r` tends to `0` is open. -/
theorem isOpen_annulusSubcriticalSet [IsFiniteMeasure ν] :
    IsOpen (annulusSubcriticalSet d ν) := by
  refine isOpen_iff_mem_nhds.2 fun γ hγ ↦ ?_
  obtain ⟨γ', hγ', hlt⟩ := exists_lt_mem_annulusSubcriticalSet hγ
  filter_upwards [Ioo_mem_nhds (mem_annulusSubcriticalSet_iff.1 hγ).1 hlt] with x hx
  exact mem_annulusSubcriticalSet_of_le hγ' hx.1 hx.2.le

/-- For a finite radius law, every annulus-subcritical intensity is smaller than the critical
intensity. -/
theorem coe_lt_booleanCriticalIntensity_of_mem_annulusSubcriticalSet [IsFiniteMeasure ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : (γ : ℝ≥0∞) < booleanCriticalIntensity d ν := by
  obtain ⟨γ', hγ', hlt⟩ := exists_lt_mem_annulusSubcriticalSet hγ
  exact (ENNReal.coe_lt_coe.2 hlt).trans_le (le_booleanCriticalIntensity
    (booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet hγ'))

end TauCeti
