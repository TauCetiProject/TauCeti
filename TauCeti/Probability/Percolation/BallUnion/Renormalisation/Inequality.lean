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
import TauCeti.Probability.PointProcess.Poisson.Superposition.Law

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

The factor `3381 ^ d = 21 ^ d * 161 ^ d` bounds the number of pairs of points in two nets, one of
the sphere of radius `10` and one of the sphere of radius `80`, each at scale `1`.

## Main definitions

* `MeasureTheory.Measure.radiusTail`: the tail moment `ε(α)`.
* `MeasureTheory.Measure.renormProb`: the probability `π(α)`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.measure_renormEvent`: the renormalisation event has
  probability `π(α)` at every point, for every Poisson random measure with the given intensity.
* `MeasureTheory.Measure.renormProb_ten_mul_le`: the renormalisation inequality.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_far_ball_ne_zero_le`: the bound on the
  probability that a ball centred outside `B(x, 10 α)` meets `B(x, 9 α)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_le`: the bound on the diameter.
* `MeasureTheory.Measure.renormProb_le`: the bound at a fixed scale.
* `MeasureTheory.Measure.renormProb_add_le`: the effect of raising the intensity, at a fixed scale.
* `MeasureTheory.Measure.renormProb_volume_ten_mul_le`,
  `TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_volume_le`,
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
theorem radiusTail_antitone (ν : Measure ℝ) (d : ℕ) : Antitone (ν.radiusTail d) :=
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

/-- The renormalisation probability is at most `1`. -/
theorem renormProb_le_one (m : Measure E) [SigmaFinite m] (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) : m.renormProb γ ν α ≤ 1 :=
  have := (isPoissonRandomMeasure_poissonLaw (γ • m.prod ν)).isProbabilityMeasure
  prob_le_one

/-- The renormalisation probability is finite. -/
theorem renormProb_ne_top (m : Measure E) [SigmaFinite m] (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) : m.renormProb γ ν α ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (renormProb_le_one m γ ν α)

/-- **The bound at a fixed scale.** The probability `π(α)` is at most the mean number of balls of
positive radius centred in `ball 0 (10 * α)`. For a probability measure `ν` this is at most
`γ * m (ball 0 (10 * α))`. -/
theorem renormProb_le (m : Measure E) [SigmaFinite m] (γ : ℝ≥0)
    (ν : Measure ℝ) [SigmaFinite ν] (α : ℝ) :
    m.renormProb γ ν α ≤ γ * m (ball 0 (10 * α)) * ν (Ioi 0) := by
  calc m.renormProb γ ν α
      ≤ (γ • m.prod ν).poissonLaw {μ | μ (ball 0 (10 * α) ×ˢ Ioi 0) ≠ 0} :=
        measure_mono fun μ hμ h0 ↦ not_renormEvent_of_measure_eq_zero h0 hμ
    _ ≤ (γ • m.prod ν) (ball 0 (10 * α) ×ˢ Ioi 0) :=
        (isPoissonRandomMeasure_poissonLaw _).measure_apply_ne_zero_le _
    _ = γ * m (ball 0 (10 * α)) * ν (Ioi 0) := by
        rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, mul_assoc]

/-- **Changing the intensity.** At a fixed scale, raising the intensity from `γ` to `γ + η` raises
the renormalisation probability by at most the mean number of new balls of positive radius centred
in `ball 0 (10 * α)`. -/
theorem renormProb_add_le [LocallyConnectedSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E] (m : Measure E) [SigmaFinite m] (γ η : ℝ≥0) (ν : Measure ℝ)
    [SigmaFinite ν] (α : ℝ) :
    m.renormProb (γ + η) ν α ≤ m.renormProb γ ν α + η * m (ball 0 (10 * α)) * ν (Ioi 0) := by
  have hη := isPoissonRandomMeasure_poissonLaw (η • m.prod ν)
  have := (isPoissonRandomMeasure_poissonLaw (γ • m.prod ν)).isProbabilityMeasure
  have := hη.isProbabilityMeasure
  let A : Set (Measure (E × ℝ)) := {μ | μ.RenormEvent 0 α}
  let B : Set (Measure (E × ℝ)) := {μ | μ (ball 0 (10 * α) ×ˢ Ioi 0) ≠ 0}
  calc m.renormProb (γ + η) ν α
      = ((γ • m.prod ν).poissonLaw.prod (η • m.prod ν).poissonLaw)
          ((fun q ↦ q.1 + q.2) ⁻¹' A) := by
        simp only [renormProb_def, add_smul, poissonLaw_add]
        exact map_apply (by fun_prop) (measurableSet_setOf_renormEvent 0 α)
    _ ≤ ((γ • m.prod ν).poissonLaw.prod (η • m.prod ν).poissonLaw) (A ×ˢ univ ∪ univ ×ˢ B) := by
        -- The event at `γ + η` needs either the event at `γ` or a new ball near the origin.
        refine measure_mono fun q hq ↦ or_iff_not_imp_right.2 fun hB ↦ ⟨?_, mem_univ _⟩
        have h0 : q.2 (ball 0 (10 * α) ×ˢ Ioi 0) = 0 := by
          by_contra h0
          exact hB ⟨mem_univ _, h0⟩
        exact (renormEvent_add_iff_of_measure_eq_zero h0).1 hq
    _ ≤ m.renormProb γ ν α + (η • m.prod ν).poissonLaw B := by
        refine (measure_union_le _ _).trans_eq ?_
        rw [prod_prod, prod_prod, measure_univ, measure_univ, mul_one, one_mul, renormProb_def]
    _ ≤ m.renormProb γ ν α + (η • m.prod ν) (ball 0 (10 * α) ×ˢ Ioi 0) := by
        gcongr
        exact hη.measure_apply_ne_zero_le _
    _ = _ := by rw [smul_apply, prod_prod, ENNReal.smul_def, smul_eq_mul, mul_assoc (η : ℝ≥0∞)]

end Prob

/-! ### The renormalisation inequality -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SigmaFinite ν] {α : ℝ}

/-- For `R ≥ 0`, a set of balls of radius `ρ ≥ α` centred in `ball 0 (R * ρ)` has mass at most
`m (ball 0 R)` times the tail moment of `ν`. -/
private theorem prod_le_mul_radiusTail {R : ℝ} (hR : 0 ≤ R) {s : Set (E × ℝ)}
    (h : ∀ p ∈ s, α ≤ p.2 ∧ ‖p.1‖ < p.2 * R) :
    m.prod ν s ≤ m (ball 0 R) * ν.radiusTail (finrank ℝ E) α := by
  have ht : MeasurableSet {p : E × ℝ | α ≤ p.2 ∧ ‖p.1‖ < p.2 * R} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_fst.norm (measurable_snd.mul_const R))
  refine (measure_mono (t := {p : E × ℝ | α ≤ p.2 ∧ ‖p.1‖ < p.2 * R}) h).trans ?_
  rw [prod_apply_symm ht, radiusTail_def, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_mono fun ρ ↦ ?_
  by_cases hρ : α ≤ ρ ∧ 0 < ρ
  · rw [indicator_of_mem (mem_Ici.2 hρ.1), ← ENNReal.ofReal_pow hρ.2.le, mul_comm,
      ← addHaar_ball_mul_of_pos m 0 hρ.2]
    exact measure_mono fun c hc ↦ mem_ball_zero_iff.2 hc.2
  · -- For `ρ ≤ 0` no centre `c` satisfies `‖c‖ < ρ * R`.
    refine (measure_mono_null (t := ∅) (fun c hc ↦ ?_) measure_empty).trans_le zero_le
    refine (hρ ⟨hc.1, ?_⟩).elim
    by_contra! h0
    exact (norm_nonneg c).not_gt (hc.2.trans_le (mul_nonpos_of_nonpos_of_nonneg h0 hR))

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

/-- **A far ball is unlikely to come close.** In a Poisson Boolean model, some ball centred at
distance at least `10 * α` from `x` meets `ball x (9 * α)` with probability at most
`γ m(B(0, 10)) ε(α)`. -/
theorem IsPoissonRandomMeasure.measure_far_ball_ne_zero_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (x : E) (α : ℝ) :
    P {ω | N ω {p | 10 * α ≤ dist p.1 x ∧ dist p.1 x < 9 * α + p.2} ≠ 0} ≤
      γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α := by
  let s (y : E) : Set (E × ℝ) := {p | 10 * α ≤ dist p.1 y ∧ dist p.1 y < 9 * α + p.2}
  -- Translating every centre by `-x` preserves the intensity and reduces to `x = 0`.
  have hmp : MeasurePreserving (Prod.map (· - x) id : E × ℝ → E × ℝ) (m.prod ν) (m.prod ν) :=
    (measurePreserving_sub_right m x).prod (.id ν)
  have hs : MeasurableSet (s 0) :=
    (measurableSet_le measurable_const (measurable_fst.dist measurable_const)).inter
      (measurableSet_lt (measurable_fst.dist measurable_const) (measurable_snd.const_add _))
  have hsx : s x = Prod.map (· - x) id ⁻¹' s 0 := by
    ext p
    simp [s, dist_eq_norm]
  refine (h.measure_apply_ne_zero_le (s x)).trans ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc, hsx,
    hmp.measure_preimage hs.nullMeasurableSet]
  gcongr
  refine prod_le_mul_radiusTail (by norm_num) fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := hp
  rw [dist_zero_right] at h1 h2
  have : α ≤ p.2 := by linarith
  exact ⟨this, by linarith⟩

/-- **A large cluster is unlikely.** In a Poisson Boolean model, for `α > 0`, the cluster of
the origin has diameter at least `18 * α` with probability at most
`π(α) + γ m(B(0, 10)) ε(α)`. -/
theorem IsPoissonRandomMeasure.measure_le_clusterDiam_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {α : ℝ} {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hα : 0 < α) :
    P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam} ≤
      m.renormProb γ ν α + γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) α := by
  calc P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam}
      ≤ P ({ω | (N ω).RenormEvent 0 α} ∪
          {ω | N ω {p | 10 * α ≤ ‖p.1‖ ∧ ‖p.1‖ < 9 * α + p.2} ≠ 0}) := by
        refine measure_mono fun ω hω ↦ or_iff_not_imp_right.2 fun h0 ↦ ?_
        exact renormEvent_zero_of_le_clusterDiam hα hω (not_not.1 h0)
    _ ≤ _ := (measure_union_le _ _).trans <| add_le_add (h.measure_renormEvent 0 α).le <| by
        simpa only [dist_zero_right] using h.measure_far_ball_ne_zero_le 0 α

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
  obtain ⟨K₁, hK₁s, hK₁card, hK₁⟩ :=
    TauCeti.exists_finset_subset_sphere_natCast_mul_forall_dist_le (c := 10) (by norm_num) (0 : E) α
  obtain ⟨K₂, hK₂s, hK₂card, hK₂⟩ :=
    TauCeti.exists_finset_subset_sphere_natCast_mul_forall_dist_le (c := 80) (by norm_num) (0 : E) α
  norm_num only [Nat.cast_ofNat] at hK₁s hK₁card hK₁ hK₂s hK₂card hK₂
  calc m.renormProb γ ν (10 * α)
      ≤ (γ • m.prod ν).poissonLaw (((⋃ k ∈ K₁, {μ | μ.RenormEvent k α}) ∩
          ⋃ k ∈ K₂, {μ | μ.RenormEvent k α}) ∪ {μ | μ (ball 0 (100 * α) ×ˢ Ici α) ≠ 0}) := by
        refine measure_mono fun μ hμ ↦ or_iff_not_imp_right.2 fun h0 ↦ ?_
        exact ⟨mem_iUnion₂.2 (by
            simpa using RenormEvent.exists_mem_of_sphere_ten hμ (not_not.1 h0) (N := K₁) hK₁),
          mem_iUnion₂.2 (by
            simpa using RenormEvent.exists_mem_of_sphere_eighty hμ (not_not.1 h0) (N := K₂) hK₂)⟩
    _ ≤ K₁.card * m.renormProb γ ν α * (K₂.card * m.renormProb γ ν α) +
          (γ • m.prod ν) (ball 0 (100 * α) ×ˢ Ici α) :=
        (measure_union_le _ _).trans
          (add_le_add (poissonLaw_inter_biUnion_renormEvent_le m γ ν hK₁s hK₂s)
            ((isPoissonRandomMeasure_poissonLaw _).measure_apply_ne_zero_le _))
    _ ≤ (21 ^ finrank ℝ E : ℕ) * m.renormProb γ ν α *
          ((161 ^ finrank ℝ E : ℕ) * m.renormProb γ ν α) +
          γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) α := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc (γ : ℝ≥0∞)]
        gcongr
        refine prod_le_mul_radiusTail (by norm_num) fun p hp ↦ ⟨hp.2, ?_⟩
        have h1 := mem_ball_zero_iff.1 hp.1
        have h2 := mem_Ici.1 hp.2
        linarith
    _ = _ := by
        push_cast
        rw [show (3381 : ℝ≥0∞) = 21 * 161 by norm_num, mul_pow]
        ring

end MeasureTheory.Measure

/-! ### The bounds with one constant in a Euclidean space -/

section Euclidean

open MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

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
  exact (TauCeti.volume_ball_le_ofReal_two_mul_pow (0 : E) _).trans (by gcongr; norm_num)

/-- The bound on the diameter of the cluster of the origin, for `α > 0` and Lebesgue measure on a
Euclidean space, with the single constant `3381 ^ d`. -/
theorem TauCeti.Probability.IsPoissonRandomMeasure.measure_le_clusterDiam_volume_le {γ : ℝ≥0}
    {ν : Measure ℝ} [SigmaFinite ν] {α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (E × ℝ)}
    (h : IsPoissonRandomMeasure P N (γ • (volume : Measure E).prod ν)) (hα : 0 < α) :
    P {ω | ENNReal.ofReal (18 * α) ≤ (N ω).clusterDiam} ≤
      (volume : Measure E).renormProb γ ν α +
        γ * 3381 ^ finrank ℝ E * ν.radiusTail (finrank ℝ E) α := by
  refine (h.measure_le_clusterDiam_le hα).trans ?_
  gcongr
  exact (TauCeti.volume_ball_le_ofReal_two_mul_pow (0 : E) _).trans (by gcongr; norm_num)

/-- The bound at a fixed scale for Lebesgue measure on a Euclidean space, with the single
constant `3381 ^ d`. -/
theorem MeasureTheory.Measure.renormProb_volume_le (γ : ℝ≥0) (ν : Measure ℝ) [SigmaFinite ν]
    (α : ℝ) :
    (volume : Measure E).renormProb γ ν α ≤
      γ * 3381 ^ finrank ℝ E * ENNReal.ofReal α ^ finrank ℝ E * ν (Ioi 0) := by
  refine (renormProb_le volume γ ν α).trans ?_
  rw [mul_assoc (γ : ℝ≥0∞) (3381 ^ _), ← mul_pow]
  gcongr
  refine (TauCeti.volume_ball_le_ofReal_two_mul_pow (0 : E) _).trans ?_
  rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  norm_num

end Euclidean
