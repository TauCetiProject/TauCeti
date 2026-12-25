/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Event
public import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Measure.Haar.Cube
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# The renormalisation inequality for the Poisson Boolean model

Let `E` be a real normed space of finite dimension `d` with an additive Haar measure `m`, and let
`ν` be a measure on `ℝ`. The Poisson Boolean model of intensity `γ` and radius law `ν` is the union
of the open balls `ball c r` over the points `(c, r)` of a Poisson random measure on `E × ℝ` with
intensity `γ • m.prod ν`. Write `π(α)` for the probability `m.renormProb γ ν α` that the
renormalisation event holds at the scale `α`, and `ε(α) = ∫_{[α, ∞)} ρ ^ d ν(dρ)` for the tail
moment `ν.radiusTail d α`. This file proves, for all `γ` and `ν`, the bounds

* `π(10 α) ≤ 3381 ^ d π(α) ^ 2 + γ m(B(0, 100)) ε(α)`,
* `P(D ≥ 18 α) ≤ π(α) + γ m(B(0, 10)) ε(α)`, for the diameter `D` of the cluster of the origin and
  `α > 0`,
* `π(α) ≤ γ m(B(0, 10 α)) ν((0, ∞))`.

The first is a *renormalisation inequality*: up to the contribution of the balls of radius at least
`α`, the probability at the scale `10 α` is at most a constant times the square of the one at the
scale `α`. So once `π` is small on one decade of scales it decays, at a rate governed by `ε`, and by
the second bound the cluster of the origin is then bounded. This is how a subcritical phase is
obtained for unbounded radii.

The constant `3381 = 21 * 161` counts pairs of points in two nets, one of the sphere of radius `10`
and one of the sphere of radius `80`, each at scale `1`.

## Main definitions

* `MeasureTheory.Measure.radiusTail`: the tail moment `ε(α)`.
* `MeasureTheory.Measure.renormProb`: the probability `π(α)`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_renormEvent`: the renormalisation event has
  probability `π(α)` at every point, for every Poisson random measure with the given intensity.
* `MeasureTheory.Measure.renormProb_ten_mul_le`: the renormalisation inequality.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_le`: the bound on the diameter.
* `MeasureTheory.Measure.renormProb_le`: the bound at a fixed scale.
* `MeasureTheory.Measure.renormProb_volume_ten_mul_le`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_le_volume`,
  `MeasureTheory.Measure.renormProb_volume_le`: the three bounds for Lebesgue measure on a
  Euclidean space, with the single constant `3381 ^ d`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Proposition 3.1 and Lemmas 3.2–3.6.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability

open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### The tail moment of the radius -/

/-- The **tail moment** `∫_{[α, ∞)} ρ ^ d ν(dρ)` of order `d` of a radius law `ν`. -/
noncomputable def radiusTail (ν : Measure ℝ) (d : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ ρ in Ici α, ENNReal.ofReal ρ ^ d ∂ν

theorem radiusTail_def (ν : Measure ℝ) (d : ℕ) (α : ℝ) :
    ν.radiusTail d α = ∫⁻ ρ in Ici α, ENNReal.ofReal ρ ^ d ∂ν := (rfl)

/-- The tail moment decreases with the threshold. -/
theorem antitone_radiusTail (ν : Measure ℝ) (d : ℕ) : Antitone (ν.radiusTail d) :=
  fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.2 h)

/-! ### The probability of the renormalisation event -/

section Prob

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The **renormalisation probability** `π(α)`: the probability of the renormalisation event at the
origin and the scale `α` in the Poisson Boolean model of intensity `γ` and radius law `ν`, where
the centres are measured by `m`. -/
noncomputable def renormProb (m : Measure E) [SigmaFinite m] (γ : ℝ≥0) (ν : Measure ℝ)
    [SigmaFinite ν] (α : ℝ) : ℝ≥0∞ :=
  (γ • m.prod ν).poissonLaw {μ | μ.RenormEvent 0 α}

theorem renormProb_def (m : Measure E) [SigmaFinite m] (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) : m.renormProb γ ν α = (γ • m.prod ν).poissonLaw {μ | μ.RenormEvent 0 α} := (rfl)

/-- **The bound at a fixed scale.** The probability `π(α)` is at most the mean number of balls of
positive radius centred in `ball 0 (10 * α)`. For a probability measure `ν` this is at most
`γ * m (ball 0 (10 * α))`. -/
theorem renormProb_le [OpensMeasurableSpace E] (m : Measure E) [SigmaFinite m] (γ : ℝ≥0)
    (ν : Measure ℝ) [SigmaFinite ν] (α : ℝ) :
    m.renormProb γ ν α ≤ γ * m (ball 0 (10 * α)) * ν (Ioi 0) := by
  calc m.renormProb γ ν α
      ≤ (γ • m.prod ν).poissonLaw {μ | μ (ball 0 (10 * α) ×ˢ Ioi 0) ≠ 0} :=
        measure_mono fun μ hμ h0 ↦ not_renormEvent_of_measure_eq_zero h0 hμ
    _ ≤ (γ • m.prod ν) (ball 0 (10 * α) ×ˢ Ioi 0) :=
        (isPoissonRandomMeasure_poissonLaw _).measure_apply_ne_zero_le
          (isOpen_ball.measurableSet.prod measurableSet_Ioi)
    _ = γ * m (ball 0 (10 * α)) * ν (Ioi 0) := by
        rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, mul_assoc]

end Prob

/-! ### The renormalisation inequality -/

/-- The sphere of radius `c * α` has a net at the scale `α` of at most `(2 * c + 1) ^ d` points. -/
private theorem exists_finset_net_sphere {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) (c : ℕ) :
    ∃ K : Finset E, (K : Set E) ⊆ sphere 0 (c * α) ∧
      (∀ z ∈ sphere (0 : E) (c * α), ∃ k ∈ (K : Set E), dist z k ≤ α) ∧
        K.card ≤ (2 * c + 1) ^ finrank ℝ E := by
  lift α to ℝ≥0 using hα.le
  have hα0 : α ≠ 0 := by simpa using hα.ne'
  obtain ⟨K, hKs, hK, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (ε := α)
    (r := c * α) (A := sphere (0 : E) (c * α)) (x := 0) hα0
    (by simpa using sphere_subset_closedBall)
  refine ⟨K, hKs, fun z hz ↦ ?_, ?_⟩
  · simpa using hK.subset_iUnion_closedBall hz
  · have hc : (1 + 2 * ((c * α : ℝ≥0) : ℝ) / α : ℝ) = 2 * c + 1 := by
      push_cast
      field_simp
      ring
    rw [hc] at hcard
    exact_mod_cast hcard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SigmaFinite ν] {α : ℝ}

/-- A set of balls of radius `ρ ≥ α` centred in `ball 0 (R * ρ)` has mass at most `m (ball 0 R)`
times the tail moment of `ν`. -/
private theorem prod_le_mul_radiusTail (hα : 0 < α) {R : ℝ} {s : Set (E × ℝ)}
    (hs : MeasurableSet s) (h : ∀ p ∈ s, α ≤ p.2 ∧ ‖p.1‖ < p.2 * R) :
    m.prod ν s ≤ m (ball 0 R) * ν.radiusTail (finrank ℝ E) α := by
  rw [prod_apply_symm hs, radiusTail_def, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_mono fun ρ ↦ ?_
  by_cases hρ : α ≤ ρ
  · rw [indicator_of_mem (mem_Ici.2 hρ), ← ENNReal.ofReal_pow (hα.le.trans hρ), mul_comm,
      ← addHaar_ball_mul_of_pos m 0 (hα.trans_le hρ)]
    exact measure_mono fun c hc ↦ mem_ball_zero_iff.2 (h _ hc).2
  · rw [indicator_of_notMem (by simpa using hρ), nonpos_iff_eq_zero]
    exact measure_mono_null (fun c hc ↦ hρ (h _ hc).1) measure_empty

end MeasureTheory.Measure

namespace TauCeti.Probability

open MeasureTheory.Measure

variable {γ : ℝ≥0} {ν : Measure ℝ} [SigmaFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Stationarity.** In a Poisson Boolean model the renormalisation event at the scale `α` has the
same probability `m.renormProb γ ν α` at every point, when the measure `m` of the centres is
translation invariant. -/
theorem IsPoissonRandomMeasure.measure_renormEvent {E : Type*} [SeminormedAddCommGroup E]
    [LocallyConnectedSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [SigmaFinite m] [m.IsAddRightInvariant]
    {N : Ω → Measure (E × ℝ)} (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) (α : ℝ) :
    P {ω | (N ω).RenormEvent x α} = m.renormProb γ ν α := by
  -- Translating every centre by `-x` preserves the intensity, hence the law.
  let e : E ≃ᵢ E := IsometryEquiv.subRight x
  have hmp : MeasurePreserving (Prod.map e id : E × ℝ → E × ℝ) (γ • m.prod ν) (γ • m.prod ν) :=
    ((measurePreserving_sub_right m x).prod (.id ν)).smul_measure γ
  have h' := h.map hmp.measurable
  rw [hmp.map_eq] at h'
  rw [renormProb_def, ← h'.hasLaw_poissonLaw.map_eq,
    map_apply h'.measurable (measurableSet_setOf_renormEvent 0 α)]
  congr 1
  ext ω
  have h0 : e x = 0 := sub_self x
  rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← h0, renormEvent_map_prodMap_isometryEquiv_iff]

/-- **A large cluster is unlikely.** In a Poisson Boolean model the cluster of the origin has
diameter at least `18 * α` with probability at most `π(α) + γ m(B(0, 10)) ε(α)`. -/
theorem IsPoissonRandomMeasure.measure_le_clusterDiam_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {α : ℝ} {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hα : 0 < α) :
    P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam} ≤
      m.renormProb γ ν α + γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α := by
  have hs : MeasurableSet {p : E × ℝ | 10 * α ≤ ‖p.1‖ ∧ ‖p.1‖ < 9 * α + p.2} :=
    (measurableSet_le measurable_const measurable_fst.norm).inter
      (measurableSet_lt measurable_fst.norm (measurable_snd.const_add _))
  calc P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam}
      ≤ P ({ω | (N ω).RenormEvent 0 α} ∪
          {ω | N ω {p | 10 * α ≤ ‖p.1‖ ∧ ‖p.1‖ < 9 * α + p.2} ≠ 0}) := by
        refine measure_mono fun ω hω ↦ or_iff_not_imp_right.2 fun h0 ↦ ?_
        exact renormEvent_zero_of_le_clusterDiam hα hω (not_not.1 h0)
    _ ≤ m.renormProb γ ν α + (γ • m.prod ν) {p | 10 * α ≤ ‖p.1‖ ∧ ‖p.1‖ < 9 * α + p.2} :=
        (measure_union_le _ _).trans
          (add_le_add (h.measure_renormEvent 0 α).le (h.measure_apply_ne_zero_le hs))
    _ ≤ _ := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]
        gcongr
        refine prod_le_mul_radiusTail hα hs fun p hp ↦ ?_
        have : α ≤ p.2 := by linarith [hp.1, hp.2]
        exact ⟨this, by linarith [hp.2]⟩

end TauCeti.Probability

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For finite sets `K₁` and `K₂` of points on the spheres of radii `10 * α` and `80 * α`, the
probability that the renormalisation event at the scale `α` holds both at a point of `K₁` and at a
point of `K₂` is at most `#K₁ π(α) * (#K₂ π(α))`: the events at the two spheres depend on the balls
centred in two disjoint sets, so they are independent. -/
private theorem poissonLaw_inter_biUnion_renormEvent_le (m : Measure E) [m.IsAddHaarMeasure]
    (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν] {α : ℝ} {K₁ K₂ : Finset E}
    (hK₁ : (K₁ : Set E) ⊆ sphere 0 (10 * α)) (hK₂ : (K₂ : Set E) ⊆ sphere 0 (80 * α)) :
    (γ • m.prod ν).poissonLaw ((⋃ k ∈ K₁, {μ | μ.RenormEvent k α}) ∩
        ⋃ k ∈ K₂, {μ | μ.RenormEvent k α}) ≤
      K₁.card * m.renormProb γ ν α * (K₂.card * m.renormProb γ ν α) := by
  rcases le_or_gt α 0 with hα | hα
  · refine (measure_mono_null (t := ∅) (fun μ hμ ↦ ?_) measure_empty).trans_le zero_le
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hμ.1
    exact hα.not_gt (RenormEvent.pos hk)
  have hN := isPoissonRandomMeasure_poissonLaw (γ • m.prod ν)
  let A (K : Finset E) : Set (Measure (E × ℝ)) := ⋃ k ∈ K, {μ | μ.RenormEvent k α}
  have hA (K : Finset E) : MeasurableSet (A K) :=
    K.measurableSet_biUnion fun k _ ↦ measurableSet_setOf_renormEvent k α
  -- The union bound, with the same probability at every point.
  have hLA (K : Finset E) : (γ • m.prod ν).poissonLaw (A K) ≤ K.card * m.renormProb γ ν α := by
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun k _ ↦ by exact hN.measure_renormEvent k α, Finset.sum_const,
      nsmul_eq_mul]
  let s : Set (E × ℝ) := ball 0 (20 * α) ×ˢ univ
  have hs : MeasurableSet s := isOpen_ball.measurableSet.prod .univ
  have hAs {K : Finset E} {t : Set (E × ℝ)} (hK : ∀ k ∈ K, ball k (10 * α) ×ˢ univ ⊆ t) :
      (fun μ ↦ μ.restrict t) ⁻¹' A K = A K := by
    ext μ
    simp only [A, mem_iUnion, mem_preimage, mem_ofPred_eq]
    exact exists₂_congr fun k hk ↦ renormEvent_restrict_iff (hK k hk)
  have hs₁ : ∀ k ∈ K₁, ball k (10 * α) ×ˢ univ ⊆ s := fun k hk ↦ by
    refine prod_mono_left (ball_subset_ball' ?_)
    rw [mem_sphere.1 (hK₁ hk)]
    linarith
  have hs₂ : ∀ k ∈ K₂, ball k (10 * α) ×ˢ univ ⊆ sᶜ := fun k hk p hp hps ↦ by
    have h1 := mem_ball'.1 hp.1
    have h2 := mem_ball.1 hps.1
    linarith [mem_sphere.1 (hK₂ hk), dist_triangle k p.1 0]
  have hind := (hN.indepFun_restrict hs hs.compl disjoint_compl_right).measure_inter_preimage_eq_mul
    _ _ (hA K₁) (hA K₂)
  simp only [id, hAs hs₁, hAs hs₂] at hind
  exact hind.trans_le (mul_le_mul' (hLA K₁) (hLA K₂))

/-- **The renormalisation inequality** for the Poisson Boolean model: up to a term which bounds the
contribution of the balls of radius at least `α`, the renormalisation probability at the scale
`10 * α` is at most `3381 ^ d` times the square of the one at the scale `α`. -/
theorem renormProb_ten_mul_le (m : Measure E) [m.IsAddHaarMeasure] (γ : ℝ≥0) (ν : Measure ℝ)
    [SigmaFinite ν] (α : ℝ) :
    m.renormProb γ ν (10 * α) ≤ 3381 ^ finrank ℝ E * m.renormProb γ ν α ^ 2 +
      γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α := by
  rcases le_or_gt α 0 with hα | hα
  · rw [renormProb_def, measure_mono_null (t := ∅)
      (fun μ hμ ↦ by linarith [RenormEvent.pos hμ]) measure_empty]
    exact zero_le
  obtain ⟨K₁, hK₁s, hK₁, hcard₁⟩ := exists_finset_net_sphere (E := E) hα 10
  obtain ⟨K₂, hK₂s, hK₂, hcard₂⟩ := exists_finset_net_sphere (E := E) hα 80
  push_cast at hK₁s hK₁ hK₂s hK₂
  have hball : MeasurableSet (ball (0 : E) (100 * α) ×ˢ Ici α) :=
    isOpen_ball.measurableSet.prod measurableSet_Ici
  calc m.renormProb γ ν (10 * α)
      ≤ (γ • m.prod ν).poissonLaw (((⋃ k ∈ K₁, {μ | μ.RenormEvent k α}) ∩
          ⋃ k ∈ K₂, {μ | μ.RenormEvent k α}) ∪ {μ | μ (ball 0 (100 * α) ×ˢ Ici α) ≠ 0}) := by
        refine measure_mono fun μ hμ ↦ or_iff_not_imp_right.2 fun h0 ↦ ?_
        exact ⟨mem_iUnion₂.2 (by
            simpa using RenormEvent.exists_mem_of_sphere_ten hμ (not_not.1 h0) hK₁s hK₁),
          mem_iUnion₂.2 (by
            simpa using RenormEvent.exists_mem_of_sphere_eighty hμ (not_not.1 h0) hK₂s hK₂)⟩
    _ ≤ K₁.card * m.renormProb γ ν α * (K₂.card * m.renormProb γ ν α) +
          (γ • m.prod ν) (ball 0 (100 * α) ×ˢ Ici α) :=
        (measure_union_le _ _).trans
          (add_le_add (poissonLaw_inter_biUnion_renormEvent_le m γ ν hK₁s hK₂s)
            ((isPoissonRandomMeasure_poissonLaw _).measure_apply_ne_zero_le hball))
    _ ≤ ((2 * 10 + 1) ^ finrank ℝ E : ℕ) * m.renormProb γ ν α *
          (((2 * 80 + 1) ^ finrank ℝ E : ℕ) * m.renormProb γ ν α) +
          γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc (γ : ℝ≥0∞)]
        gcongr
        refine prod_le_mul_radiusTail hα hball fun p hp ↦ ⟨hp.2, ?_⟩
        have h1 := mem_ball_zero_iff.1 hp.1
        have h2 := mem_Ici.1 hp.2
        linarith
    _ = _ := by
        push_cast
        rw [show (3381 : ℝ≥0∞) = (2 * 10 + 1) * (2 * 80 + 1) by norm_num, mul_pow]
        ring

end MeasureTheory.Measure

/-! ### The bounds with one constant in a Euclidean space -/

section Euclidean

open MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume of a ball, bounded by a power of an upper bound for its diameter. -/
private theorem volume_ball_le_pow {r : ℝ} (hr : 0 ≤ r) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal (2 * r) ≤ c) : volume (ball (0 : E) r) ≤ c ^ finrank ℝ E :=
  (measure_mono ball_subset_closedBall).trans <|
    (TauCeti.volume_closedBall_le_ofReal_two_mul_pow 0 hr).trans <| by
      rw [ENNReal.ofReal_pow (by positivity)]
      gcongr

/-- The renormalisation inequality for Lebesgue measure on a Euclidean space, with the single
constant `3381 ^ d`. -/
theorem MeasureTheory.Measure.renormProb_volume_ten_mul_le (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) :
    (volume : Measure E).renormProb γ ν (10 * α) ≤
      3381 ^ finrank ℝ E * ((volume : Measure E).renormProb γ ν α ^ 2 +
        γ * ν.radiusTail (finrank ℝ E) α) := by
  refine (renormProb_ten_mul_le volume γ ν α).trans ?_
  rw [mul_add, mul_left_comm (_ ^ _), ← mul_assoc]
  gcongr
  exact volume_ball_le_pow (by norm_num) (by norm_num)

/-- The bound on the diameter of the cluster of the origin for Lebesgue measure on a Euclidean
space, with the single constant `3381 ^ d`. -/
theorem TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_le_volume {γ : ℝ≥0}
    {ν : Measure ℝ} [SigmaFinite ν] {α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • (volume : Measure E).prod ν)) (hα : 0 < α) :
    P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam} ≤
      (volume : Measure E).renormProb γ ν α +
        γ * 3381 ^ finrank ℝ E * ν.radiusTail (finrank ℝ E) α := by
  refine (h.measure_le_clusterDiam_le hα).trans ?_
  gcongr
  exact volume_ball_le_pow (by norm_num) (by norm_num)

/-- The bound at a fixed scale for Lebesgue measure on a Euclidean space, with the single
constant `3381 ^ d`. -/
theorem MeasureTheory.Measure.renormProb_volume_le (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) :
    (volume : Measure E).renormProb γ ν α ≤
      γ * 3381 ^ finrank ℝ E * ENNReal.ofReal α ^ finrank ℝ E * ν (Ioi 0) := by
  refine (renormProb_le volume γ ν α).trans ?_
  rcases le_or_gt α 0 with hα | hα
  · rw [ball_eq_empty.2 (by linarith), measure_empty, mul_zero, zero_mul]
    exact zero_le
  rw [mul_assoc (γ : ℝ≥0∞) (3381 ^ _), ← mul_pow]
  gcongr
  refine volume_ball_le_pow (by positivity) ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  norm_num

end Euclidean
