/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Wasserstein distance under pushforward

The laws of two a.e. strongly measurable maps can be compared by pushing forward a coupling
of their source measures, with no topology on the sources or separability of the target.
The radial moment condition transfers exactly between the map and its law.

A Lipschitz map sends every coupling to a coupling of the pushforward measures, while increasing
the displacement of each coupled pair by at most its Lipschitz constant. Consequently pushforward
is Lipschitz for every Wasserstein exponent, including the essential-supremum endpoint.

This file proves the estimate first for the objective of a specified coupling and then for the
infimum over all couplings. The latter needs no hypothesis on the measures once the Lipschitz
constant is nonzero; for a zero constant it is stated for measures known to admit a coupling, a
condition the probability-measure specialization discharges with the independent coupling.
It also records preservation of finite moments, so the same map acts on finite-moment Wasserstein
spaces.

## Main statements

* `TauCeti.wassersteinEDist_map_le_eLpNorm` bounds the distance between the laws of two
  a.e. strongly measurable maps from arbitrary measurable spaces into a Borel extended
  pseudometric space, using any coupling of their source measures.
* `TauCeti.wassersteinEDist_map_le_eLpNorm_of_norm_sub_le` bounds the distance between the laws
  of two maps on one measure space by the `Lᵖ` seminorm of a pointwise bound of their difference.
* `TauCeti.wassersteinEDist_map_le_eLpNorm_of_measurable_edist` gives the same bound for
  a.e. measurable maps into any space with a measurable extended distance, such as `ℝ≥0∞`, which
  is not a pseudometric space in its order topology.
* `TauCeti.hasFiniteMoment_map_iff_memLp_edist` identifies the moment condition on a law
  with radial `MemLp` on its source.
* `TauCeti.exists_coe_eq_map_of_memLp` shows that the law of a map of `Lᵖ` under a probability
  measure lies in the finite-moment Wasserstein space.
* `TauCeti.wassersteinEDist_map_le_mul_eLpNorm` bounds the Wasserstein distance of two
  pushforwards by the Lipschitz constant times the objective of a specified source coupling.
* `TauCeti.wassersteinEDist_map_le_mul_of_ne_zero` gives the pushforward estimate for arbitrary
  measures and a nonzero Lipschitz constant.
* `TauCeti.wassersteinEDist_map_le_mul_of_exists_isCoupling` gives the pushforward estimate for any
  two measures admitting a coupling.
* `TauCeti.wassersteinEDist_map_le_mul` is the probability-measure specialization.
* `TauCeti.HasFiniteMoment.map` shows that Lipschitz pushforward preserves finite moments.
* `TauCeti.WassersteinSpace.map` lifts pushforward to finite-moment probability measures.
* `TauCeti.WassersteinSpace.lipschitzWith_map` gives the induced Lipschitz map between
  Wasserstein spaces.
* `TauCeti.WassersteinSpace.isometry_map` shows that pushforward by an isometric measurable
  embedding is an isometry of finite-moment Wasserstein spaces.
* `TauCeti.WassersteinSpace.mapIsometryEquiv` lifts measurable isometric equivalences.
* `TauCeti.wassersteinEDist_map_eq` gives invariance under an isometric measurable embedding.
* `TauCeti.wassersteinEDist_map_prod_le` shows that a common random nonexpansive map does not
  increase the Wasserstein distance.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 6.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser 2015, §5.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

universe u v w

section MeasurableSource

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [PseudoEMetricSpace Z] [BorelSpace Z] {μ : Measure X} {ν : Measure Y}
  {π : Measure (X × Y)} {f : X → Z} {g : Y → Z} {p : ℝ≥0∞}

/-- Two a.e. strongly measurable maps send a coupling to a transport plan whose cost bounds
the Wasserstein distance of their laws. The source spaces need no topology, and the target
need not be separable. This holds for every exponent, including `∞`, without moment assumptions. -/
theorem wassersteinEDist_map_le_eLpNorm (hπ : IsCoupling π μ ν)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    wassersteinEDist p (μ.map f) (ν.map g) ≤
      eLpNorm (fun q : X × Y ↦ edist (f q.1) (g q.2)) p π := by
  have hfπ := hf.aemeasurable.comp_quasiMeasurePreserving
    hπ.measurePreserving_fst.quasiMeasurePreserving
  have hgπ := hg.aemeasurable.comp_quasiMeasurePreserving
    hπ.measurePreserving_snd.quasiMeasurePreserving
  have hmap : IsCoupling (π.map fun q ↦ (f q.1, g q.2)) (μ.map f) (ν.map g) :=
    hπ.map₀ hf.aemeasurable hg.aemeasurable
  have hd := continuous_edist.comp_aestronglyMeasurable₂
    (hf.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
      hmap.measurePreserving_fst.quasiMeasurePreserving)
    (hg.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
      hmap.measurePreserving_snd.quasiMeasurePreserving)
  exact (wassersteinEDist_le hmap p).trans_eq
    (eLpNorm_map_measure hd (hfπ.prodMk hgπ))

end MeasurableSource

section SameSource

variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F] [MeasurableSpace F]
  [BorelSpace F] {μ : Measure X} {f g : X → F} {M : X → ℝ} {p : ℝ≥0∞}

/-- Two maps on one measure space with `‖f x - g x‖ ≤ M x` for each `x` push `μ` to laws at
Wasserstein distance at most `‖M‖_(Lᵖ(μ))`. -/
theorem wassersteinEDist_map_le_eLpNorm_of_norm_sub_le (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hM : ∀ x, ‖f x - g x‖ ≤ M x) :
    wassersteinEDist p (μ.map f) (μ.map g) ≤ eLpNorm M p μ := by
  have hπ := μ.isCoupling_diagonalCoupling
  refine (wassersteinEDist_map_le_eLpNorm hπ hf hg).trans ?_
  have hd : AEStronglyMeasurable (fun q : X × X ↦ edist (f q.1) (g q.2)) μ.diagonalCoupling :=
    continuous_edist.comp_aestronglyMeasurable₂
      (hf.comp_quasiMeasurePreserving hπ.measurePreserving_fst.quasiMeasurePreserving)
      (hg.comp_quasiMeasurePreserving hπ.measurePreserving_snd.quasiMeasurePreserving)
  rw [← eLpNorm_comp_measurePreserving hd (Measure.measurePreserving_diagonal μ)]
  refine eLpNorm_mono_eNorm (continuous_edist.comp_aestronglyMeasurable₂ hf hg) fun x ↦ ?_
  simp only [Function.comp_apply, eNorm_eq_self, eDist_eq_eNorm_sub]
  exact eNorm_le_iff_norm_le.2 ((hM x).trans (Real.le_norm_self _))

end SameSource

section MeasurableEDist

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [EDist Z]
  {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)} {f : X → Z} {g : Y → Z} {p : ℝ≥0∞}

/-- Two a.e. measurable maps into a space with a measurable extended distance send a coupling to a
transport plan whose cost bounds the Wasserstein distance of their laws. The target needs no
topology, so this applies to `ℝ≥0∞`, which is not a pseudometric space in its order topology. -/
theorem wassersteinEDist_map_le_eLpNorm_of_measurable_edist (hπ : IsCoupling π μ ν)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g ν) :
    wassersteinEDist p (μ.map f) (ν.map g) ≤
      eLpNorm (fun q : X × Y ↦ edist (f q.1) (g q.2)) p π := by
  -- Push `π` forward along measurable representatives of the two maps.
  have hσ := hπ.map hf.measurable_mk hg.measurable_mk
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk]
  refine (wassersteinEDist_le hσ p).trans_eq ?_
  rw [eLpNorm_map_measure hd.aestronglyMeasurable
    (hf.measurable_mk.prodMap hg.measurable_mk).aemeasurable]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk,
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk] with q h₁ h₂
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd] at h₁ h₂ ⊢
  rw [h₁, h₂]

end MeasurableEDist

section Moment

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [PseudoMetricSpace Z] [OpensMeasurableSpace Z] {μ : Measure X} {f : X → Z} {p : ℝ≥0∞}

/-- The law of an a.e. measurable map has finite `p`-moment exactly when its distance from
a specified basepoint belongs to `Lᵖ` on the source. This also covers the essential-boundedness
condition at `p = ∞`. -/
theorem hasFiniteMoment_map_iff_memLp_edist [IsFiniteMeasure μ] (hf : AEMeasurable f μ)
    (z : Z) : HasFiniteMoment p (μ.map f) ↔ MemLp (fun x ↦ edist (f x) z) p μ := by
  rw [hasFiniteMoment_iff_memLp_edist (x := z)
    measurable_edist_right.aestronglyMeasurable,
    memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable hf]
  simp only [Function.comp_def, edist_comm]

end Moment

section NormedMoment

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [MeasurableSpace F]
  [BorelSpace F] {p : ℝ≥0∞}

/-- **Pushing a law forward by a map of `Lᵖ`.** The law of a map `T ∈ Lᵖ(ν; F)` under a
probability measure `ν` is a law of finite `p`-moment, that is, a point of `P_p(F)`. -/
theorem exists_coe_eq_map_of_memLp {ν : ProbabilityMeasure X} {T : X → F}
    (hT : MemLp T p (ν : Measure X)) :
    ∃ ν' : WassersteinSpace p F, ((ν' : ProbabilityMeasure F) : Measure F) =
      (ν : Measure X).map T := by
  have hTm : AEMeasurable T (ν : Measure X) := hT.aestronglyMeasurable.aemeasurable
  have hm : HasFiniteMoment p ((ν : Measure X).map T) := by
    rw [hasFiniteMoment_map_iff_memLp_edist hTm 0]
    exact (memLp_congr_eNorm hT.aestronglyMeasurable
      (measurable_edist_left.comp_aemeasurable hTm).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hT
  refine ⟨.mk (ν.map T) (by rwa [ProbabilityMeasure.toMeasure_map]), ?_⟩
  rw [WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map]

end NormedMoment

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  {p : ℝ≥0∞} {K : ℝ≥0} {f : X → Y} {μ ν : Measure X} {π : Measure (X × X)}

section PseudoEMetric

variable [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The image of a specified coupling under a Lipschitz map bounds the Wasserstein distance of the
pushforward measures. This is the coupling-level estimate from which functoriality follows. -/
theorem wassersteinEDist_map_le_mul_eLpNorm
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (hπ : IsCoupling π μ ν) :
    wassersteinEDist p (μ.map f) (ν.map f) ≤
      K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
  calc
    wassersteinEDist p (μ.map f) (ν.map f)
        ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p (π.map (Prod.map f f)) :=
      wassersteinEDist_le (hπ.map hf hf) p
    _ = eLpNorm (fun z : X × X ↦ edist (f z.1) (f z.2)) p π := by
      have hcomp : (fun z : Y × Y ↦ edist z.1 z.2) ∘ Prod.map f f
          = fun z : X × X ↦ edist (f z.1) (f z.2) := by
        funext z
        simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
      rw [eLpNorm_map_measure hdY.aestronglyMeasurable (hf.prodMap hf).aemeasurable, hcomp]
    _ ≤ K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
      have hmeas : Measurable fun z : X × X ↦ edist (f z.1) (f z.2) :=
        hdY.comp (hf.prodMap hf)
      apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' hmeas.aestronglyMeasurable
      exact .of_forall fun z ↦ by
        simpa only [eNorm_eq_self, ENNReal.smul_def] using hLip.edist_le_mul z.1 z.2

/-- A Lipschitz map contracts Wasserstein distance up to a nonzero Lipschitz constant, for
arbitrary measures. Nothing is assumed about `μ` and `ν`: if they admit no coupling their distance
is `⊤`, and multiplying by a nonzero constant leaves the bound at `⊤`. -/
theorem wassersteinEDist_map_le_mul_of_ne_zero
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (hK : K ≠ 0) (μ ν : Measure X) :
    wassersteinEDist p (μ.map f) (ν.map f) ≤ K * wassersteinEDist p μ ν := by
  by_contra hbound
  have hlt : K * wassersteinEDist p μ ν < wassersteinEDist p (μ.map f) (ν.map f) :=
    lt_of_not_ge hbound
  have hsource : wassersteinEDist p μ ν <
      wassersteinEDist p (μ.map f) (ν.map f) / K := by
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hK))
      (Or.inl ENNReal.coe_ne_top)).2
    simpa only [mul_comm] using hlt
  obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 hsource
  have hmap := wassersteinEDist_map_le_mul_eLpNorm (p := p) hdY hf hLip hπ
  have hobj : K * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π <
      wassersteinEDist p (μ.map f) (ν.map f) := by
    simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
  exact (not_le_of_gt hobj) hmap

/-- A Lipschitz map contracts Wasserstein distance up to its Lipschitz constant, for arbitrary
measures admitting a coupling. The existence hypothesis is needed only when the Lipschitz
constant is zero: with Mathlib's extended-nonnegative-real convention, `0 * ∞ = 0`, whereas
measures of unequal mass have no coupling and remain at infinite distance after pushforward. -/
theorem wassersteinEDist_map_le_mul_of_exists_isCoupling
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (hμν : ∃ π, IsCoupling π μ ν) :
    wassersteinEDist p (μ.map f) (ν.map f) ≤ K * wassersteinEDist p μ ν := by
  by_cases hK : K = 0
  · obtain ⟨π, hπ⟩ := hμν
    refine (wassersteinEDist_map_le_mul_eLpNorm hdY hf hLip hπ).trans_eq ?_
    simp only [hK, ENNReal.coe_zero, zero_mul]
  · exact wassersteinEDist_map_le_mul_of_ne_zero hdY hf hLip hK μ ν

/-- Pushforward by a `K`-Lipschitz measurable map is `K`-Lipschitz for the `p`-Wasserstein
distance between probability measures. The statement includes `K = 0`, `p = 0`, and `p = ∞`. -/
theorem wassersteinEDist_map_le_mul
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hf : Measurable f)
    (hLip : LipschitzWith K f) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    wassersteinEDist p (μ.map f) (ν.map f) ≤ K * wassersteinEDist p μ ν :=
  wassersteinEDist_map_le_mul_of_exists_isCoupling hdY hf hLip ⟨μ.prod ν, isCoupling_prod μ ν⟩

/-- A Lipschitz measurable map sends a measure with finite `p`-moment to another measure with
finite `p`-moment. -/
theorem HasFiniteMoment.map (hμ : HasFiniteMoment p μ)
    (hdY : ∀ y : Y, Measurable fun z : Y ↦ edist y z) (hf : Measurable f)
    (hLip : LipschitzWith K f) : HasFiniteMoment p (μ.map f) := by
  rw [hasFiniteMoment_def] at hμ ⊢
  obtain ⟨x, hx⟩ := hμ
  refine ⟨f x, ?_⟩
  have hdist : AEStronglyMeasurable (fun y : Y ↦ edist (f x) y) (μ.map f) :=
    (hdY (f x)).aestronglyMeasurable
  rw [memLp_map_measure_iff hdist hf.aemeasurable]
  apply hx.of_eNorm_le_mul
  · exact ((hdY (f x)).comp hf).aestronglyMeasurable
  · exact .of_forall fun y ↦ by
      simpa only [Function.comp_apply, eNorm_eq_self] using hLip.edist_le_mul x y

namespace WassersteinSpace

/-- Pushforward by a measurable Lipschitz map, as a map between finite-moment Wasserstein
spaces. -/
noncomputable def map (f : X → Y)
    (hdY : ∀ y : Y, Measurable fun z : Y ↦ edist y z) (hf : Measurable f)
    (hLip : LipschitzWith K f) (mu : WassersteinSpace p X) : WassersteinSpace p Y :=
  .mk ((mu : ProbabilityMeasure X).map f) <| by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      (hasFiniteMoment mu).map hdY hf hLip

/-- The probability measure underlying a Wasserstein-space pushforward is the pushforward of the
underlying probability measure. -/
@[simp]
theorem coe_map (f : X → Y) (hdY : ∀ y : Y, Measurable fun z : Y ↦ edist y z)
    (hf : Measurable f) (hLip : LipschitzWith K f) (mu : WassersteinSpace p X) :
    (map f hdY hf hLip mu : ProbabilityMeasure Y) = (mu : ProbabilityMeasure X).map f :=
  by rw [map, coe_mk]

/-- Pushforward by the identity map is the identity on finite-moment Wasserstein spaces. -/
@[simp]
theorem map_id (hdX : ∀ x : X, Measurable fun z : X ↦ edist x z)
    (mu : WassersteinSpace p X) :
    map id hdX measurable_id LipschitzWith.id mu = mu := by
  apply ext
  rw [coe_map]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_id]

/-- Successive pushforwards are the pushforward along the composition, matching the orientation of
`MeasureTheory.Measure.map_map`. -/
@[simp]
theorem map_map {Z : Type w} [MeasurableSpace Z] [PseudoEMetricSpace Z] {g : Y → Z} {K' : ℝ≥0}
    (hdY : ∀ y : Y, Measurable fun z : Y ↦ edist y z)
    (hdZ : ∀ z : Z, Measurable fun w : Z ↦ edist z w)
    (hf : Measurable f) (hLip : LipschitzWith K f)
    (hg : Measurable g) (hgLip : LipschitzWith K' g)
    (mu : WassersteinSpace p X) :
    map g hdZ hg hgLip (map f hdY hf hLip mu) =
      map (g ∘ f) hdZ (hg.comp hf) (hgLip.comp hLip) mu := by
  apply ext
  rw [coe_map, coe_map, coe_map]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

end WassersteinSpace

section Isometry

/-- Pushforward by an isometric measurable embedding preserves Wasserstein distance. -/
@[simp]
theorem wassersteinEDist_map_eq (hf : MeasurableEmbedding f) (hi : Isometry f)
    (μ ν : Measure X) :
    wassersteinEDist p (μ.map f) (ν.map f) = wassersteinEDist p μ ν := by
  refine le_antisymm ?_ ?_
  · refine le_wassersteinEDist fun π hπ ↦ ?_
    calc wassersteinEDist p (μ.map f) (ν.map f)
        ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p (π.map (Prod.map f f)) :=
          wassersteinEDist_le (hπ.map hf.measurable hf.measurable) p
      _ = eLpNorm ((fun z : Y × Y ↦ edist z.1 z.2) ∘ Prod.map f f) p π :=
          (hf.prodMap hf).eLpNorm_map_measure
      _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
          eLpNorm_congr_ae (.of_forall fun z ↦ hi.edist_eq z.1 z.2)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
  -- A measurable left inverse `g` of `f`.
  set g : Y → X := Function.extend f id fun _ ↦ x₀
  have hg : Measurable g := hf.measurable_extend measurable_id measurable_const
  have hgf (x : X) : g (f x) = x := hf.injective.extend_apply _ _ x
  have hmap (m : Measure X) : (m.map f).map g = m := by
    rw [Measure.map_map hg hf.measurable]
    simp [Function.comp_def, hgf]
  -- Every coupling of the pushed-forward measures is concentrated on the product of the ranges,
  -- where `g` is again isometric and pulls the coupling back.
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨π, hπ, hπc⟩ := wassersteinEDist_lt_iff.1 hc
  have hrange : ∀ᵐ z ∂π, z.1 ∈ Set.range f ∧ z.2 ∈ Set.range f :=
    (hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_map_mem_range hf.measurableSet_range hf.measurable.aemeasurable)).and
      (hπ.measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_map_mem_range hf.measurableSet_range hf.measurable.aemeasurable))
  calc
    wassersteinEDist p μ ν = wassersteinEDist p ((μ.map f).map g) ((ν.map f).map g) := by
      rw [hmap, hmap]
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π.map (Prod.map g g)) :=
      wassersteinEDist_le (hπ.map hg hg) p
    _ = eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p
          ((π.map (Prod.map g g)).map (Prod.map f f)) := by
      rw [(hf.prodMap hf).eLpNorm_map_measure]
      exact eLpNorm_congr_ae (.of_forall fun z ↦ (hi.edist_eq _ _).symm)
    _ = eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p π := by
      rw [Measure.map_map (hf.measurable.prodMap hf.measurable) (hg.prodMap hg)]
      have hfg : (Prod.map f f ∘ Prod.map g g) =ᵐ[π] id := by
        filter_upwards [hrange] with z ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        refine Prod.ext ?_ ?_
        · simp only [Function.comp_apply, id_eq, Prod.map_fst]
          rw [← hx, hgf]
        · simp only [Function.comp_apply, id_eq, Prod.map_snd]
          rw [← hy, hgf]
      rw [Measure.map_congr hfg, Measure.map_id]
    _ < c := hπc

variable {e : X ≃ᵐ Y}

/-- A measurable isometric equivalence preserves the finite-moment condition. -/
@[simp]
theorem hasFiniteMoment_map_iff (he : Isometry e) :
    HasFiniteMoment p (μ.map e) ↔ HasFiniteMoment p μ := by
  have hmoment (x : X) : MemLp (fun y ↦ edist (e x) y) p (μ.map e) ↔
      MemLp (fun z ↦ edist x z) p μ := by
    rw [e.memLp_map_measure_iff]
    simp only [Function.comp_def, he.edist_eq]
  rw [hasFiniteMoment_def, hasFiniteMoment_def]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨e x, (hmoment x).2 hx⟩⟩
  rw [← hmoment, e.apply_symm_apply]
  exact hy

end Isometry

section RandomNonexpansive

variable {H : Type w} [MeasurableSpace H]

/-- **A common random nonexpansive map does not increase the Wasserstein distance.** If every
section `f (·, z)` is `1`-Lipschitz and `η` is a probability law, then pushing `μ ⊗ η` and `ν ⊗ η`
forward along `f` does not increase the `p`-Wasserstein distance, for every exponent `p`. -/
theorem wassersteinEDist_map_prod_le (hdX : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) {f : X × H → Y} (hf : Measurable f)
    (hfi : ∀ z, LipschitzWith 1 fun x ↦ f (x, z))
    (μ ν : Measure X) (η : Measure H) [IsProbabilityMeasure η] :
    wassersteinEDist p ((μ.prod η).map f) ((ν.prod η).map f) ≤ wassersteinEDist p μ ν := by
  refine le_wassersteinEDist fun π hπ ↦ ?_
  have hg : Measurable fun w : (X × X) × H ↦ (f (w.1.1, w.2), f (w.1.2, w.2)) := by fun_prop
  calc wassersteinEDist p ((μ.prod η).map f) ((ν.prod η).map f)
      ≤ eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p
          ((π.prod η).map fun w ↦ (f (w.1.1, w.2), f (w.1.2, w.2))) :=
        wassersteinEDist_le (hπ.map_prod η hf hf) p
    _ ≤ eLpNorm (fun w : (X × X) × H ↦ edist w.1.1 w.1.2) p (π.prod η) := by
        rw [eLpNorm_map_measure hdY.aestronglyMeasurable hg.aemeasurable]
        exact eLpNorm_mono_eNorm
          ((hdY.comp hg).aestronglyMeasurable (μ := π.prod η)) fun w ↦ by
          simpa only [Function.comp_apply, eNorm_eq_self, ENNReal.coe_one, one_mul] using
            (hfi w.2).edist_le_mul w.1.1 w.1.2
    _ = eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
        eLpNorm_comp_measurePreserving (g := fun z : X × X ↦ edist z.1 z.2) (f := Prod.fst)
          hdX.aestronglyMeasurable
          ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩

end RandomNonexpansive

end PseudoEMetric

namespace WassersteinSpace

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] [Fact (1 ≤ p)]

/-- Pushforward by a measurable `K`-Lipschitz map is `K`-Lipschitz between finite-moment
Wasserstein spaces. -/
theorem lipschitzWith_map (hf : Measurable f) (hLip : LipschitzWith K f) :
    LipschitzWith K (map (p := p) f (fun _ ↦ measurable_edist_right) hf hLip) := by
  intro mu nu
  simpa only [edist_def, coe_map, ProbabilityMeasure.toMeasure_map] using
    wassersteinEDist_map_le_mul (p := p) measurable_edist hf hLip
      ((mu : ProbabilityMeasure X) : Measure X) ((nu : ProbabilityMeasure X) : Measure X)

/-- Pushforward by an isometric measurable embedding is an isometry between finite-moment
Wasserstein spaces. -/
theorem isometry_map (hf : MeasurableEmbedding f) (hi : Isometry f) :
    Isometry (map (p := p) f (fun _ ↦ measurable_edist_right) hf.measurable hi.lipschitzWith) := by
  intro mu nu
  simpa only [edist_def, coe_map, ProbabilityMeasure.toMeasure_map] using
    wassersteinEDist_map_eq (p := p) hf hi
      ((mu : ProbabilityMeasure X) : Measure X) ((nu : ProbabilityMeasure X) : Measure X)

/-- A measurable isometric equivalence of ground spaces induces an isometric equivalence of their
finite-moment Wasserstein spaces. -/
noncomputable def mapIsometryEquiv (e : X ≃ᵐ Y) (he : Isometry e) :
    WassersteinSpace p X ≃ᵢ WassersteinSpace p Y := by
  have he_symm : Isometry e.symm := he.right_inv e.right_inv
  refine
    { toFun := map (p := p) e (fun _ ↦ measurable_edist_right) e.measurable
        he.lipschitzWith
      invFun := map (p := p) e.symm (fun _ ↦ measurable_edist_right) e.symm.measurable
        he_symm.lipschitzWith
      left_inv := ?_
      right_inv := ?_
      isometry_toFun := ?_ }
  · intro mu
    apply ext
    rw [coe_map, coe_map]
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map] using
      (e.map_symm_map (μ := ((mu : ProbabilityMeasure X) : Measure X)))
  · intro mu
    apply ext
    rw [coe_map, coe_map]
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map] using
      (e.map_map_symm (ν := ((mu : ProbabilityMeasure Y) : Measure Y)))
  · exact isometry_map e.measurableEmbedding he

/-- The isometric equivalence induced by a measurable isometric equivalence acts by pushforward
along that equivalence. -/
@[simp]
theorem mapIsometryEquiv_apply (e : X ≃ᵐ Y) (he : Isometry e) (mu : WassersteinSpace p X) :
    mapIsometryEquiv (p := p) e he mu =
      map e (fun _ ↦ measurable_edist_right) e.measurable he.lipschitzWith mu :=
  (rfl)

/-- The inverse of the induced isometric equivalence acts by pushforward along the inverse
equivalence. -/
@[simp]
theorem mapIsometryEquiv_symm_apply (e : X ≃ᵐ Y) (he : Isometry e) (nu : WassersteinSpace p Y) :
    (mapIsometryEquiv (p := p) e he).symm nu =
      map e.symm (fun _ ↦ measurable_edist_right) e.symm.measurable
        (he.right_inv e.right_inv : Isometry (e.symm : Y → X)).lipschitzWith nu :=
  (rfl)

end WassersteinSpace

end TauCeti
