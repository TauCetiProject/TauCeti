/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.BrownianMotion.Bridge.Interval
public import TauCeti.Probability.LineEnsemble.Barrier
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.BrownianMotion.Bridge.Support
import TauCeti.Probability.ConditionalProbability

/-!
# Avoiding Brownian bridge ensembles

Finitely many independent Brownian bridges of rate `θ` on `[a, b]`, the `i`-th from `(a, x i)` to
`(b, y i)`, form a random line configuration. Conditioning it on the event that the curves stay
strictly ordered and strictly between a lower barrier `g` and an upper barrier `f` gives the
avoiding Brownian bridge ensemble, the local law in the Brownian Gibbs property of line ensembles.

The conditioning is on an event of positive probability: if the end values are strictly ordered
and strictly between continuous barriers `g < f` with values in the extended reals, then the
bridges avoid each other and the barriers with positive probability. The law of the independent
bridges charges every open set containing a configuration with the prescribed end values, by the
full support of the standard Brownian bridge, and the avoiding event is open and contains one.

The curves are indexed by an arbitrary finite preorder, such as `Fin k` or a finite interval of
integers.

## Main definitions

* `TauCeti.bridgeEnsemble`: the configuration built from a family of paths on `[0, 1]`.
* `TauCeti.brownianBridgeEnsembleMeasure`: the law of independent Brownian bridges.
* `TauCeti.avoidingBridgeMeasure`: this law conditioned on `TauCeti.avoidingEvent`.

## Main results

* `TauCeti.support_brownianBridgeEnsembleMeasure`: the support of the law of independent bridges
  consists of all configurations with the prescribed end values.
* `TauCeti.brownianBridgeEnsembleMeasure_avoidingEvent_pos`, `TauCeti.avoidingAcceptance_pos`:
  positivity of the acceptance probability.
* `TauCeti.brownianBridgeEnsembleMeasure_avoidingEvent_pos_iff`: exact clearance criterion
  for a nonempty family of bridges.
* `TauCeti.isProbabilityMeasure_avoidingBridgeMeasure`: the avoiding law is a probability measure.
* `TauCeti.measurable_avoidingBridgeMeasure`: the avoiding law depends measurably on the end values
  and the barriers.
* `TauCeti.ae_eval_eq_brownianBridgeEnsembleMeasure`, `TauCeti.ae_eval_eq_avoidingBridgeMeasure`:
  under both laws almost every configuration has the prescribed end values.

## References

* I. Corwin, A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), Definitions 2.1–2.3.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace TauCeti

variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

/-- The line configuration on `[a, b]` whose `i`-th curve is the path `bridgePath` from `(a, x i)`
to `(b, y i)` at rate `θ` built from the path `X i` on `[0, 1]`. -/
noncomputable def bridgeEnsemble (a b θ : ℝ) (x y : ι → ℝ) (X : ι → C(I, ℝ)) :
    C(ι × Icc a b, ℝ) where
  toFun p := bridgePath a b θ (x p.1) (y p.1) (X p.1) p.2
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i ↦
    (bridgePath a b θ (x i) (y i) (X i)).continuous.comp continuous_subtypeVal

/-- The value of the `i`-th curve at time `t` is that of the `i`-th bridge path. -/
@[simp]
theorem bridgeEnsemble_apply (a b θ : ℝ) (x y : ι → ℝ) (X : ι → C(I, ℝ)) (p : ι × Icc a b) :
    bridgeEnsemble a b θ x y X p = bridgePath a b θ (x p.1) (y p.1) (X p.1) p.2 := (rfl)

/-- The configuration depends continuously on the end values and the paths it is built from. -/
@[fun_prop]
theorem continuous_uncurry_bridgeEnsemble (a b θ : ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) × (ι → C(I, ℝ)) ↦
      bridgeEnsemble a b θ p.1 p.2.1 p.2.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun p : ι × ((ι → ℝ) × (ι → ℝ) × (ι → C(I, ℝ))) × Icc a b ↦
      bridgePath a b θ (p.2.1.1 p.1) (p.2.1.2.1 p.1) (p.2.1.2.2 p.1) p.2.2 :=
    continuous_prod_of_discrete_left.2 fun i ↦ by dsimp only; fun_prop
  exact h.comp (f := fun p : ((ι → ℝ) × (ι → ℝ) × (ι → C(I, ℝ))) × (ι × Icc a b) ↦
    (p.2.1, (p.1, p.2.2))) (by fun_prop)

/-- The configuration depends continuously on the paths it is built from. -/
@[fun_prop]
theorem continuous_bridgeEnsemble (a b θ : ℝ) (x y : ι → ℝ) :
    Continuous (bridgeEnsemble a b θ x y) := by
  fun_prop

/-- Every configuration with the prescribed end values is built from paths on `[0, 1]` that vanish
at both ends. -/
private lemma exists_bridgeEnsemble_eq {a b θ : ℝ} (hab : a < b) (hθ : 0 < θ) {x y : ι → ℝ}
    {L : C(ι × Icc a b, ℝ)} (ha : ∀ i, L (i, ⟨a, left_mem_Icc.2 hab.le⟩) = x i)
    (hb : ∀ i, L (i, ⟨b, right_mem_Icc.2 hab.le⟩) = y i) :
    ∃ X : ι → C(I, ℝ), (∀ i, X i 0 = 0 ∧ X i 1 = 0) ∧ bridgeEnsemble a b θ x y X = L := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hr : √(θ * (b - a)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hθ hba)).ne'
  let e := iccHomeoI a b hab
  have he0 : e.symm 0 = ⟨a, left_mem_Icc.2 hab.le⟩ :=
    Subtype.ext (by simp [e, iccHomeoI_symm_apply_coe])
  have he1 : e.symm 1 = ⟨b, right_mem_Icc.2 hab.le⟩ :=
    Subtype.ext (by simp [e, iccHomeoI_symm_apply_coe])
  refine ⟨fun i ↦ ⟨fun u ↦ (L (i, e.symm u) - (x i + u * (y i - x i))) / √(θ * (b - a)),
    by fun_prop⟩, fun i ↦ ⟨by simp [he0, ha], by simp [he1, hb]⟩, ?_⟩
  ext ⟨i, t⟩
  have ht : projIcc 0 1 zero_le_one ((t - a) / (b - a)) = e t := by
    rw [← iccHomeoI_apply_coe a b hab t, projIcc_val]
  simp only [bridgeEnsemble_apply, bridgePath_apply, ht, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply, mul_div_cancel₀ _ hr]
  rw [iccHomeoI_apply_coe]
  ring

variable [Fintype ι]

/-- The law on line configurations on `[a, b]` of independent Brownian bridges of rate `θ`, the
`i`-th from `(a, x i)` to `(b, y i)`. -/
noncomputable def brownianBridgeEnsembleMeasure (a b θ : ℝ) (x y : ι → ℝ) :
    Measure C(ι × Icc a b, ℝ) :=
  (Measure.pi fun _ : ι ↦ standardBrownianBridgeMeasure).map (bridgeEnsemble a b θ x y)

/-- The configuration built from independent standard Brownian bridges has law
`brownianBridgeEnsembleMeasure`. -/
theorem hasLaw_bridgeEnsemble (a b θ : ℝ) (x y : ι → ℝ) :
    HasLaw (bridgeEnsemble a b θ x y) (brownianBridgeEnsembleMeasure a b θ x y)
      (Measure.pi fun _ : ι ↦ standardBrownianBridgeMeasure) :=
  ⟨(continuous_bridgeEnsemble a b θ x y).measurable.aemeasurable, rfl⟩

instance (a b θ : ℝ) (x y : ι → ℝ) :
    IsProbabilityMeasure (brownianBridgeEnsembleMeasure a b θ x y) :=
  (hasLaw_bridgeEnsemble a b θ x y).isProbabilityMeasure_iff.1 inferInstance

/-- **Full support of independent Brownian bridges.** The support of the law of independent
Brownian bridges of positive rate consists of all configurations with the prescribed end
values. -/
theorem support_brownianBridgeEnsembleMeasure {a b θ : ℝ} (hab : a < b) (hθ : 0 < θ)
    (x y : ι → ℝ) :
    (brownianBridgeEnsembleMeasure a b θ x y).support =
      {L | ∀ i, L (i, ⟨a, left_mem_Icc.2 hab.le⟩) = x i ∧
        L (i, ⟨b, right_mem_Icc.2 hab.le⟩) = y i} := by
  have himage : bridgeEnsemble a b θ x y ''
      (Measure.pi fun _ : ι ↦ standardBrownianBridgeMeasure).support =
      {L | ∀ i, L (i, ⟨a, left_mem_Icc.2 hab.le⟩) = x i ∧
        L (i, ⟨b, right_mem_Icc.2 hab.le⟩) = y i} := by
    rw [Measure.support_pi]
    ext L
    constructor
    · rintro ⟨X, hX, rfl⟩ i
      obtain ⟨h0, h1⟩ := support_standardBrownianBridgeMeasure.subset (hX i (mem_univ i))
      exact ⟨bridgePath_left a b θ _ _ h0, bridgePath_right hab.ne θ _ _ h1⟩
    · intro hL
      obtain ⟨X, hX, rfl⟩ := exists_bridgeEnsemble_eq hab hθ (fun i ↦ (hL i).1) fun i ↦ (hL i).2
      exact ⟨X, fun i _ ↦ support_standardBrownianBridgeMeasure.superset (hX i), rfl⟩
  rw [brownianBridgeEnsembleMeasure, Measure.support_map_eq_closure_image _
    Measure.support_mem_ae (continuous_bridgeEnsemble a b θ x y), himage, IsClosed.closure_eq]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i ↦ (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Almost every configuration of independent Brownian bridges has the prescribed end values. If the
two end times agree, then so must the end values. -/
theorem ae_eval_eq_brownianBridgeEnsembleMeasure {a b : ℝ} (hab : a ≤ b) (θ : ℝ) {x y : ι → ℝ}
    (hxy : a = b → x = y) :
    ∀ᵐ L ∂brownianBridgeEnsembleMeasure a b θ x y, ∀ i,
      L (i, ⟨a, left_mem_Icc.2 hab⟩) = x i ∧ L (i, ⟨b, right_mem_Icc.2 hab⟩) = y i := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hs : MeasurableSet {L : C(ι × Icc a b, ℝ) |
      L (i, ⟨a, left_mem_Icc.2 hab⟩) = x i ∧ L (i, ⟨b, right_mem_Icc.2 hab⟩) = y i} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)
  refine (ae_map_iff (continuous_bridgeEnsemble a b θ x y).measurable.aemeasurable hs).2 ?_
  filter_upwards [(Measure.quasiMeasurePreserving_eval _ i).ae
    (ae_eval_zero_standardBrownianBridgeMeasure.and ae_eval_one_standardBrownianBridgeMeasure)]
    with X hX
  refine ⟨bridgePath_left a b θ _ _ hX.1, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact (bridgePath_left a a θ _ _ hX.1).trans (congrFun (hxy rfl) i)
  · exact bridgePath_right hlt.ne θ _ _ hX.2

variable [Preorder ι]

/-- **Positivity of the acceptance probability.** If the end values are strictly ordered and
strictly between continuous barriers `g < f` at both ends, then independent Brownian bridges of
positive rate stay strictly ordered and strictly between the barriers with positive
probability. -/
theorem brownianBridgeEnsembleMeasure_avoidingEvent_pos {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    {x y : ι → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {f g : Icc a b → EReal}
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ t, g t < f t)
    (ha : ∀ i, g ⟨a, left_mem_Icc.2 hab⟩ < x i ∧ (x i : EReal) < f ⟨a, left_mem_Icc.2 hab⟩)
    (hb : ∀ i, g ⟨b, right_mem_Icc.2 hab⟩ < y i ∧ (y i : EReal) < f ⟨b, right_mem_Icc.2 hab⟩) :
    0 < brownianBridgeEnsembleMeasure a b θ x y (avoidingEvent f g) := by
  rcases hab.eq_or_lt with rfl | hab'
  · -- On a degenerate time interval every configuration built from bridges is the constant `x`.
    have huniv : bridgeEnsemble a a θ x y ⁻¹' avoidingEvent f g = univ := by
      refine eq_univ_of_forall fun X ↦ ?_
      have hX (p : ι × Icc a a) : bridgeEnsemble a a θ x y X p = x p.1 := by
        simp [bridgePath_apply]
      rw [mem_preimage, mem_avoidingEvent]
      refine ⟨.of_strictAnti fun t ↦ by simpa only [hX] using hx, fun i t ↦ ?_⟩
      rw [hX, Subsingleton.elim t ⟨a, left_mem_Icc.2 le_rfl⟩]
      exact ha i
    rw [brownianBridgeEnsembleMeasure, Measure.map_apply
      (continuous_bridgeEnsemble a a θ x y).measurable (measurableSet_avoidingEvent hf hg), huniv,
      measure_univ]
    exact zero_lt_one
  · obtain ⟨L, hL, hLab⟩ := exists_mem_avoidingEvent
      (a := (⟨a, left_mem_Icc.2 hab⟩ : Icc a b)) (b := ⟨b, right_mem_Icc.2 hab⟩)
      (by simpa using hab'.ne) hf hg hgf hx hy ha hb
    exact (Measure.mem_support_iff_forall L).1
      ((support_brownianBridgeEnsembleMeasure hab' hθ x y).superset hLab) _
      ((isOpen_avoidingEvent hf hg).mem_nhds hL)

/-- For a nonempty family of bridges of positive rate between continuous barriers, acceptance
has positive probability exactly when the barriers are strictly separated everywhere and the
end values are strictly ordered and strictly between the barriers. In particular, even a single
contact with a barrier at an endpoint forces acceptance probability zero. When the interval
collapses, the entrance and exit data must agree for this criterion. -/
theorem brownianBridgeEnsembleMeasure_avoidingEvent_pos_iff [Nonempty ι] {a b θ : ℝ}
    (hab : a ≤ b) (hθ : 0 < θ) {x y : ι → ℝ} (hxy : a = b → x = y)
    {f g : Icc a b → EReal} (hf : Continuous f) (hg : Continuous g) :
    0 < brownianBridgeEnsembleMeasure a b θ x y (avoidingEvent f g) ↔
      StrictAnti x ∧ StrictAnti y ∧ (∀ t, g t < f t) ∧
      (∀ i, g ⟨a, left_mem_Icc.2 hab⟩ < x i ∧ (x i : EReal) < f ⟨a, left_mem_Icc.2 hab⟩) ∧
      (∀ i, g ⟨b, right_mem_Icc.2 hab⟩ < y i ∧ (y i : EReal) < f ⟨b, right_mem_Icc.2 hab⟩) := by
  constructor
  · intro h
    obtain ⟨L, hL, he⟩ := ((frequently_ae_mem_iff.2 h.ne').and_eventually
      (ae_eval_eq_brownianBridgeEnsembleMeasure hab θ hxy)).exists
    obtain ⟨ho, hc⟩ := mem_avoidingEvent.1 hL
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨?_, ?_, fun t ↦ (hc i t).1.trans (hc i t).2, ?_, ?_⟩
    · simpa only [fun j ↦ (he j).1] using ho.strictAnti ⟨a, left_mem_Icc.2 hab⟩
    · simpa only [fun j ↦ (he j).2] using ho.strictAnti ⟨b, right_mem_Icc.2 hab⟩
    · intro j
      rw [← (he j).1]
      exact hc j _
    · intro j
      rw [← (he j).2]
      exact hc j _
  · rintro ⟨hx, hy, hgf, ha, hb⟩
    exact brownianBridgeEnsembleMeasure_avoidingEvent_pos hab hθ hx hy hf hg hgf ha hb

/-- **Positivity of the acceptance probability**, for the paths themselves. Let the end values
`x, y` be strictly ordered and lie strictly between two barriers `g < f` that are continuous on
`[a, b]` with values in the extended reals. Then the Brownian bridges of rate `θ > 0` from
`(a, x i)` to `(b, y i)`, built from independent standard Brownian bridges, stay strictly ordered
and strictly between `g` and `f` on `[a, b]` with positive probability. -/
theorem avoidingAcceptance_pos (a b : ℝ) {θ : ℝ} (hθ : 0 < θ) {x y : ι → ℝ} (hx : StrictAnti x)
    (hy : StrictAnti y) {f g : ℝ → EReal} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hgf : ∀ t ∈ Icc a b, g t < f t)
    (ha : ∀ i, g a < x i ∧ (x i : EReal) < f a) (hb : ∀ i, g b < y i ∧ (y i : EReal) < f b) :
    0 < Measure.pi (fun _ : ι ↦ standardBrownianBridgeMeasure)
      {X | ∀ t ∈ Icc a b,
        (∀ i, g t < bridgePath a b θ (x i) (y i) (X i) t ∧
          (bridgePath a b θ (x i) (y i) (X i) t : EReal) < f t) ∧
        ∀ i j, i < j →
          bridgePath a b θ (x j) (y j) (X j) t < bridgePath a b θ (x i) (y i) (X i) t} := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty hba.not_ge]
  have hf' := continuousOn_iff_continuous_domRestrict.1 hf
  have hg' := continuousOn_iff_continuous_domRestrict.1 hg
  have h := brownianBridgeEnsembleMeasure_avoidingEvent_pos hab hθ hx hy hf' hg'
    (fun t ↦ hgf t t.property) ha hb
  rw [brownianBridgeEnsembleMeasure, Measure.map_apply
    (continuous_bridgeEnsemble a b θ x y).measurable (measurableSet_avoidingEvent hf' hg')] at h
  refine h.trans_le (measure_mono fun X hX t ht ↦ ?_)
  obtain ⟨hord, hbar⟩ := mem_avoidingEvent.1 (mem_preimage.1 hX)
  exact ⟨fun i ↦ hbar i ⟨t, ht⟩, fun i j hij ↦
    ContinuousMap.isStrictlyOrdered_iff.1 hord hij ⟨t, ht⟩⟩

/-! ### The avoiding law -/

/-- The **avoiding Brownian bridge ensemble**: the law of independent Brownian bridges of rate `θ`
on `[a, b]`, the `i`-th from `(a, x i)` to `(b, y i)`, conditioned to stay strictly ordered and
strictly between the lower barrier `g` and the upper barrier `f`. -/
noncomputable def avoidingBridgeMeasure (a b θ : ℝ) (x y : ι → ℝ) (f g : Icc a b → EReal) :
    Measure C(ι × Icc a b, ℝ) :=
  (brownianBridgeEnsembleMeasure a b θ x y)[|avoidingEvent f g]

/-- The avoiding law is the conditional law of independent bridges given the avoiding event. -/
theorem avoidingBridgeMeasure_def (a b θ : ℝ) (x y : ι → ℝ) (f g : Icc a b → EReal) :
    avoidingBridgeMeasure a b θ x y f g =
      (brownianBridgeEnsembleMeasure a b θ x y)[|avoidingEvent f g] := (rfl)

/-- The avoiding law is a probability measure or, if the acceptance probability vanishes, zero. -/
instance (a b θ : ℝ) (x y : ι → ℝ) (f g : Icc a b → EReal) :
    IsZeroOrProbabilityMeasure (avoidingBridgeMeasure a b θ x y f g) := by
  rw [avoidingBridgeMeasure_def]
  infer_instance

/-- For admissible data the avoiding law is a probability measure. -/
theorem isProbabilityMeasure_avoidingBridgeMeasure {a b θ : ℝ} (hab : a ≤ b) (hθ : 0 < θ)
    {x y : ι → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {f g : Icc a b → EReal}
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ t, g t < f t)
    (ha : ∀ i, g ⟨a, left_mem_Icc.2 hab⟩ < x i ∧ (x i : EReal) < f ⟨a, left_mem_Icc.2 hab⟩)
    (hb : ∀ i, g ⟨b, right_mem_Icc.2 hab⟩ < y i ∧ (y i : EReal) < f ⟨b, right_mem_Icc.2 hab⟩) :
    IsProbabilityMeasure (avoidingBridgeMeasure a b θ x y f g) :=
  cond_isProbabilityMeasure
    (brownianBridgeEnsembleMeasure_avoidingEvent_pos hab hθ hx hy hf hg hgf ha hb).ne'

/-- Almost every configuration under the avoiding law is strictly ordered and strictly between the
barriers. -/
theorem ae_mem_avoidingEvent_avoidingBridgeMeasure (a b θ : ℝ) (x y : ι → ℝ)
    {f g : Icc a b → EReal} (hf : Continuous f) (hg : Continuous g) :
    ∀ᵐ L ∂avoidingBridgeMeasure a b θ x y f g, L ∈ avoidingEvent f g :=
  ae_cond_mem (measurableSet_avoidingEvent hf hg)

/-- Almost every configuration under the avoiding law has the prescribed end values. If the two end
times agree, then so must the end values. -/
theorem ae_eval_eq_avoidingBridgeMeasure {a b : ℝ} (hab : a ≤ b) (θ : ℝ) {x y : ι → ℝ}
    (hxy : a = b → x = y) (f g : Icc a b → EReal) :
    ∀ᵐ L ∂avoidingBridgeMeasure a b θ x y f g, ∀ i,
      L (i, ⟨a, left_mem_Icc.2 hab⟩) = x i ∧ L (i, ⟨b, right_mem_Icc.2 hab⟩) = y i :=
  cond_absolutelyContinuous.ae_le (ae_eval_eq_brownianBridgeEnsembleMeasure hab θ hxy)

/-- **The avoiding law depends measurably on its data.** If the end values and the continuous
barriers are measurable functions of a parameter, then so is the avoiding law. No admissibility is
needed: where the acceptance probability vanishes, the avoiding law is the zero measure. -/
@[fun_prop]
theorem measurable_avoidingBridgeMeasure {α : Type*} [MeasurableSpace α] (a b θ : ℝ)
    {x y : α → ι → ℝ} {f g : α → C(Icc a b, EReal)} (hx : Measurable x) (hy : Measurable y)
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z ↦ avoidingBridgeMeasure a b θ (x z) (y z) (f z) (g z) := by
  have hL : Measurable fun p : α × (ι → C(I, ℝ)) ↦ bridgeEnsemble a b θ (x p.1) (y p.1) p.2 :=
    (continuous_uncurry_bridgeEnsemble a b θ).measurable.comp
      ((hx.comp measurable_fst).prodMk ((hy.comp measurable_fst).prodMk measurable_snd))
  have hE : MeasurableSet {p : α × C(ι × Icc a b, ℝ) | p.2 ∈ avoidingEvent (f p.1) (g p.1)} :=
    isOpen_setOfPred_mem_avoidingEvent.measurableSet.preimage
      (((hf.comp measurable_fst).prodMk (hg.comp measurable_fst)).prodMk measurable_snd)
  have hμ : Measurable fun z ↦ brownianBridgeEnsembleMeasure a b θ (x z) (y z) :=
    MeasureTheory.measurable_map_of_measurable_uncurry hL
  simpa only [avoidingBridgeMeasure_def, preimage_ofPred_eq, ofPred_mem_eq] using
    hμ.cond (fun _ ↦ inferInstance) hE

/-- For one curve without barriers the avoiding law is the law of the Brownian bridge. -/
@[simp]
theorem avoidingBridgeMeasure_top_bot [Subsingleton ι] (a b θ : ℝ) (x y : ι → ℝ) :
    avoidingBridgeMeasure a b θ x y ⊤ ⊥ = brownianBridgeEnsembleMeasure a b θ x y := by
  have h : avoidingEvent (ι := ι) (T := Icc a b) ⊤ ⊥ = univ := by
    rw [avoidingEvent_top_bot]
    exact eq_univ_of_forall fun L ↦ .of_strictAnti fun _ ↦ Subsingleton.strictAnti _
  rw [avoidingBridgeMeasure, h, cond_univ]

end TauCeti
