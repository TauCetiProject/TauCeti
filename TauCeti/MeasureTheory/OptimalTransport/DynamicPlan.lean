/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Topology.MetricSpace.GeodesicPath
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Dynamic plans concentrated on geodesics

A *dynamic plan* on a metric space `X` is a measure `η` on the path space `C(I, X)`. Its law at
time `t`, `η.timeMarginal t`, is the pushforward of `η` along the evaluation at `t`, and its
*endpoint law* `η.endpointLaw` is the pushforward along
`γ ↦ (γ 0, γ 1)`, a measure on `X × X` whose marginals are the laws at times `0` and `1`. When
`η` is concentrated on the geodesic paths `TauCeti.geodesicPaths X`, the laws at times `s` and
`t` are coupled by the law of `(γ s, γ t)`, and each coupled pair is at distance `|s - t|` times the
distance between the endpoints of its geodesic. This gives the displacement bound
`W_p (η_s, η_t) ≤ |s - t| * ‖d‖_{Lᵖ(π)}` for every exponent `p`, where `π` is the endpoint law.

Conversely, on a metric space with a Polish topology every law `π` of pairs of points almost all of
which are joined by a geodesic (for instance, any law on a geodesic space) is the endpoint law of a
dynamic plan concentrated on geodesics. The metric itself need not be complete. The relation between
a pair of points and the geodesic paths joining them is closed
(`TauCeti.isClosed_setOf_mem_geodesicPaths_endpoints`), hence analytic in the Polish space `(X × X)
× C(I, X)`, so the Jankov–von Neumann uniformization theorem chooses, measurably in the pair of
endpoints and for `π`-almost every pair, a geodesic joining them. The pushforward of `π` along this
choice is the required dynamic plan. No global Borel choice of geodesics is claimed: the choice
depends on `π` and is only defined `π`-almost everywhere. When almost every pair of points under `π`
is joined by only one geodesic path, this dynamic plan is the only one: every plan concentrated on
geodesics with endpoint law `π` is the pushforward of `π` along the chosen geodesics.

Applied to an optimal coupling `π` of `μ` and `ν` on a geodesic space with a Polish topology, for
any exponent `p`, the laws at times `0 ≤ t ≤ 1` of this dynamic plan interpolate between `μ` and
`ν`, with `W_p (η_s, η_t) ≤ |s - t| * W_p (μ, ν)`.

## Main definitions

* `MeasureTheory.Measure.timeMarginal η t`: the law at time `t` of a dynamic plan `η`.
* `MeasureTheory.Measure.endpointLaw η`: the joint law of the two endpoints of a dynamic plan `η`.
* `MeasureTheory.Measure.IsQuadraticOptimalDynamicPlan`: a dynamic plan concentrated on geodesics
  whose endpoint law is a quadratic optimal coupling.

A dynamic plan is a plain `Measure C(I, X)`, so these declarations live in the namespace of
Mathlib's `MeasureTheory.Measure`, where dot notation such as `η.timeMarginal t` finds them.

## Main results

* `MeasureTheory.Measure.exists_measurable_ae_mem_geodesicPaths`: on a metric space with a
  Polish topology, relative to an s-finite law of pairs of points almost all of which are joined by
  a geodesic, a geodesic joining almost every pair can be chosen measurably in the pair.
* `MeasureTheory.Measure.exists_ae_mem_geodesicPaths_endpointLaw_eq`: every such law of pairs of
  points is the endpoint law of a dynamic plan concentrated on geodesics.
* `MeasureTheory.Measure.ae_exists_mem_geodesicPaths_endpointLaw`: on a metric space with a
  Polish topology, almost every pair of endpoints of a dynamic plan concentrated on geodesics is
  joined by a geodesic path.
* `MeasureTheory.Measure.eq_of_endpointLaw_eq_of_ae_subsingleton`: on a metric space with a
  Polish topology, two dynamic plans concentrated on geodesics with the same endpoint law are equal
  when almost every pair of endpoints is joined by at most one geodesic path.
* `TauCeti.ae_timeMarginal_mem_closedBall`: if the laws at times `0` and `1` of a dynamic plan
  concentrated on geodesics are carried by closed balls about a point, so is its law at every time.
* `TauCeti.eLpNorm_edist_map_eq`: for a dynamic plan concentrated on geodesics, the `Lᵖ`
  displacement of its joint law at times `s` and `t` is `|s - t|` times that of its endpoint law.
* `TauCeti.wassersteinEDist_timeMarginal_le`: the displacement bound between the laws at two times
  of a dynamic plan concentrated on geodesics.
* `TauCeti.exists_ae_mem_geodesicPaths_wassersteinEDist_timeMarginal_le`: on a geodesic space with a
  Polish topology and for every exponent `p`, two finite measures with a coupling are the laws at
  times `0` and `1` of a dynamic plan concentrated on geodesics whose laws at times `s` and `t` are
  within `|s - t| * W_p (μ, ν)` of each other.

## References

* L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2nd ed. 2008, §7.2.
* S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*, Calc. Var.
  Partial Differential Equations 28 (2007), 85--120.
* C. Villani, *Optimal Transport: Old and New*, Springer 2009, Chapter 7.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The law at time `t` of a dynamic plan `η` on the path space `C(I, X)`: the pushforward of `η`
along the evaluation `γ ↦ γ t`. -/
noncomputable def timeMarginal (η : Measure C(I, X)) (t : I) : Measure X :=
  η.map fun γ ↦ γ t

/-- The endpoint law of a dynamic plan `η` on the path space `C(I, X)`: the pushforward of `η`
along `γ ↦ (γ 0, γ 1)`, the joint law of the initial and final points of a path. -/
noncomputable def endpointLaw (η : Measure C(I, X)) : Measure (X × X) :=
  η.map fun γ ↦ (γ 0, γ 1)

/-- The law at time `t` is the pushforward along the evaluation at `t`. -/
theorem timeMarginal_def (η : Measure C(I, X)) (t : I) :
    timeMarginal η t = η.map fun γ ↦ γ t :=
  (rfl)

/-- The endpoint law is the pushforward along the pair of endpoints. -/
theorem endpointLaw_def (η : Measure C(I, X)) :
    endpointLaw η = η.map fun γ ↦ (γ 0, γ 1) :=
  (rfl)

/-- A finite dynamic plan has finite laws at every time. -/
instance isFiniteMeasure_timeMarginal (η : Measure C(I, X)) [IsFiniteMeasure η] (t : I) :
    IsFiniteMeasure (timeMarginal η t) := by
  rw [timeMarginal_def]
  infer_instance

/-- A finite dynamic plan has a finite endpoint law. -/
instance isFiniteMeasure_endpointLaw (η : Measure C(I, X)) [IsFiniteMeasure η] :
    IsFiniteMeasure (endpointLaw η) := by
  rw [endpointLaw_def]
  infer_instance

/-- A probability dynamic plan has probability laws at every time. -/
instance isProbabilityMeasure_timeMarginal (η : Measure C(I, X)) [IsProbabilityMeasure η]
    (t : I) : IsProbabilityMeasure (timeMarginal η t) := by
  rw [timeMarginal_def]
  infer_instance

/-- A probability dynamic plan has a probability endpoint law. -/
instance isProbabilityMeasure_endpointLaw (η : Measure C(I, X)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (endpointLaw η) := by
  rw [endpointLaw_def]
  infer_instance

/-- An s-finite dynamic plan has an s-finite endpoint law. -/
instance sFinite_endpointLaw (η : Measure C(I, X)) [SFinite η] : SFinite (endpointLaw η) := by
  rw [endpointLaw_def]
  infer_instance

variable [BorelSpace X]

/-- The pair of endpoints `γ ↦ (γ 0, γ 1)` of a path is a measurable function on `C(I, X)`. -/
theorem _root_.ContinuousMap.measurable_endpoints : Measurable fun γ : C(I, X) ↦ (γ 0, γ 1) :=
  (ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_eval 1)

/-- The value of the law at time `t` on a measurable set `s` is the `η`-measure of the paths
lying in `s` at time `t`. -/
theorem timeMarginal_apply (η : Measure C(I, X)) (t : I) {s : Set X} (hs : MeasurableSet s) :
    timeMarginal η t s = η {γ | γ t ∈ s} :=
  Measure.map_apply (ContinuousMap.measurable_eval t) hs

/-- The value of the endpoint law on a measurable set `s` is the `η`-measure of the paths whose
pair of endpoints lies in `s`. -/
theorem endpointLaw_apply (η : Measure C(I, X)) {s : Set (X × X)} (hs : MeasurableSet s) :
    endpointLaw η s = η {γ | (γ 0, γ 1) ∈ s} :=
  Measure.map_apply ContinuousMap.measurable_endpoints hs

/-- The first marginal of the endpoint law is the law at time `0`. -/
@[simp]
theorem fst_endpointLaw (η : Measure C(I, X)) : (endpointLaw η).fst = timeMarginal η 0 :=
  Measure.fst_map_prodMk (ContinuousMap.measurable_eval 0) (ContinuousMap.measurable_eval 1)

/-- The second marginal of the endpoint law is the law at time `1`. -/
@[simp]
theorem snd_endpointLaw (η : Measure C(I, X)) : (endpointLaw η).snd = timeMarginal η 1 :=
  Measure.snd_map_prodMk (ContinuousMap.measurable_eval 0) (ContinuousMap.measurable_eval 1)

/-- The joint law at times `s` and `t` of a dynamic plan couples its laws at those two times. -/
theorem isCoupling_map_timeMarginal (η : Measure C(I, X)) (s t : I) :
    TauCeti.IsCoupling (η.map fun γ ↦ (γ s, γ t)) (timeMarginal η s) (timeMarginal η t) :=
  TauCeti.isCoupling_map_prodMk_of_measurePreserving
    ⟨ContinuousMap.measurable_eval s, (timeMarginal_def η s).symm⟩
    ⟨ContinuousMap.measurable_eval t, (timeMarginal_def η t).symm⟩

/-- The law at time `t` is monotone in the dynamic plan. -/
@[gcongr]
theorem timeMarginal_mono {η η' : Measure C(I, X)} (h : η ≤ η') (t : I) :
    timeMarginal η t ≤ timeMarginal η' t :=
  Measure.map_mono h (ContinuousMap.measurable_eval t)

/-- Scaling a dynamic plan by `c` scales its law at every time by `c`. -/
@[simp]
theorem timeMarginal_smul (c : ℝ≥0∞) (η : Measure C(I, X)) (t : I) :
    timeMarginal (c • η) t = c • timeMarginal η t :=
  Measure.map_smul c (ContinuousMap.measurable_eval t).aemeasurable

/-- The law at time `t` of the image of a measure `μ` under a measurable family of paths `F` is the
image of `μ` under `a ↦ F a t`. -/
theorem timeMarginal_map {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : α → C(I, X)}
    (hF : Measurable F) (t : I) : timeMarginal (μ.map F) t = μ.map fun a ↦ F a t :=
  Measure.map_map (ContinuousMap.measurable_eval t) hF

/-- A measurable property holds almost everywhere for the law at time `t` exactly when almost
every path has it at time `t`. -/
theorem ae_timeMarginal_iff {η : Measure C(I, X)} {t : I} {p : X → Prop}
    (hp : MeasurableSet {x | p x}) : (∀ᵐ x ∂timeMarginal η t, p x) ↔ ∀ᵐ γ ∂η, p (γ t) :=
  ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable hp

/-- If the law at time `t` is the Dirac mass at `x`, almost every path passes through `x` at
time `t`. -/
theorem ae_eq_of_timeMarginal_eq_dirac [MeasurableSingletonClass X] {η : Measure C(I, X)} {t : I}
    {x : X} (h : timeMarginal η t = dirac x) : ∀ᵐ γ ∂η, γ t = x :=
  (ae_timeMarginal_iff (p := (· = x)) (measurableSet_singleton x)).1
    (h ▸ (ae_dirac_iff (measurableSet_singleton x)).2 rfl)

/-- If the density `w` equals `c` at almost every path lying in `s` at time `t`, then the law at
time `t` of `η` weighted by `w` gives `s` the mass `c * η {γ | γ t ∈ s}`. -/
theorem timeMarginal_withDensity_apply_of_ae_eq {η : Measure C(I, X)} {w : C(I, X) → ℝ≥0∞}
    {c : ℝ≥0∞} {t : I} {s : Set X} (hs : MeasurableSet s) (hw : ∀ᵐ γ ∂η, γ t ∈ s → w γ = c) :
    timeMarginal (η.withDensity w) t s = c * η {γ | γ t ∈ s} := by
  have hS : MeasurableSet {γ : C(I, X) | γ t ∈ s} := ContinuousMap.measurable_eval t hs
  rw [timeMarginal_apply _ t hs, withDensity_apply _ hS, setLIntegral_congr_fun_ae hS hw,
    setLIntegral_const]

section Affine

open TauCeti (segmentPath geodesicPaths isClosed_geodesicPaths segmentPath_mem_geodesicPaths)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Lifting a law of pairs of points to their affine segments gives a plan concentrated on
constant-speed geodesics, without requiring completeness or strict convexity. -/
theorem ae_mem_geodesicPaths_map_segmentPath (π : Measure (E × E)) :
    ∀ᵐ c ∂π.map segmentPath, c ∈ geodesicPaths E :=
  (ae_map_iff segmentPath.continuous.measurable.aemeasurable
    isClosed_geodesicPaths.measurableSet).2 (.of_forall segmentPath_mem_geodesicPaths)

/-- The endpoint law of the affine-segment lift is the original law of pairs of points. -/
@[simp]
theorem endpointLaw_map_segmentPath (π : Measure (E × E)) :
    (π.map segmentPath).endpointLaw = π := by
  rw [endpointLaw_def, map_map ContinuousMap.measurable_endpoints segmentPath.continuous.measurable]
  convert Measure.map_id
  ext z <;> simp

/-- The law at time `t` of the affine-segment lift is affine interpolation of the endpoint law. -/
theorem timeMarginal_map_segmentPath (π : Measure (E × E)) (t : I) :
    (π.map segmentPath).timeMarginal t =
      π.map fun z ↦ (1 - (t : ℝ)) • z.1 + (t : ℝ) • z.2 := by
  rw [timeMarginal_map _ segmentPath.continuous.measurable]
  congr 1
  ext z
  simp [AffineMap.lineMap_apply_module]

end Affine

section Polish

open TauCeti (geodesicPaths isClosed_geodesicPaths isClosed_setOf_mem_geodesicPaths_endpoints)

/-- The space of paths in a Polish space is Polish. The complete metric is chosen inside the proof,
so that this applies to a space with a metric that need not be complete. -/
private theorem polishSpace_path (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    PolishSpace C(I, X) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  infer_instance

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Measurable choice of geodesics.** On a metric space with a Polish topology, relative to an
s-finite law `π` of pairs of points almost all of which are joined by a geodesic path, there is a
Borel map choosing, for `π`-almost every pair `z`, a geodesic path from `z.1` to `z.2`. -/
theorem exists_measurable_ae_mem_geodesicPaths (π : Measure (X × X)) [SFinite π]
    (hπ : ∀ᵐ z ∂π, ∃ γ ∈ geodesicPaths X, γ 0 = z.1 ∧ γ 1 = z.2) :
    ∃ G : X × X → C(I, X), Measurable G ∧
      ∀ᵐ z ∂π, G z ∈ geodesicPaths X ∧ G z 0 = z.1 ∧ G z 1 = z.2 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun z ↦ isEmptyElim z.1, measurable_of_empty _, .of_forall fun z ↦ isEmptyElim z.1⟩
  have : Nonempty C(I, X) := ⟨ContinuousMap.const I x₀⟩
  have := polishSpace_path X
  let R : Set ((X × X) × C(I, X)) := {q | q.2 ∈ geodesicPaths X ∧ (q.2 0, q.2 1) = q.1}
  obtain ⟨G, hG, hGR⟩ :=
    isClosed_setOf_mem_geodesicPaths_endpoints.analyticSet.exists_measurable_ae_uniformization
      (R := R) π
  refine ⟨G, hG, ?_⟩
  filter_upwards [hGR, hπ] with z hz ⟨γ, hγ, hγ0, hγ1⟩
  obtain ⟨hGz, hGe⟩ := hz ⟨(z, γ), ⟨hγ, by rw [hγ0, hγ1]⟩, rfl⟩
  exact ⟨hGz, congr_arg Prod.fst hGe, congr_arg Prod.snd hGe⟩

/-- **Lifting a law of pairs to geodesics.** On a metric space with a Polish topology, every
s-finite law `π` of pairs of points almost all of which are joined by a geodesic path is the
endpoint law of an s-finite dynamic plan concentrated on geodesic paths. -/
theorem exists_ae_mem_geodesicPaths_endpointLaw_eq (π : Measure (X × X)) [SFinite π]
    (hπ : ∀ᵐ z ∂π, ∃ γ ∈ geodesicPaths X, γ 0 = z.1 ∧ γ 1 = z.2) :
    ∃ η : Measure C(I, X), SFinite η ∧ (∀ᵐ γ ∂η, γ ∈ geodesicPaths X) ∧
      endpointLaw η = π := by
  obtain ⟨G, hG, hGπ⟩ := exists_measurable_ae_mem_geodesicPaths π hπ
  refine ⟨π.map G, inferInstance,
    (ae_map_iff hG.aemeasurable isClosed_geodesicPaths.measurableSet).2 ?_, ?_⟩
  · filter_upwards [hGπ] with z hz using hz.1
  · rw [endpointLaw_def, Measure.map_map ContinuousMap.measurable_endpoints hG]
    conv_rhs => rw [← Measure.map_id (μ := π)]
    refine Measure.map_congr ?_
    filter_upwards [hGπ] with z hz
    simp [hz.2.1, hz.2.2]

/-- **The endpoints of a plan on geodesics are joined by geodesics.** On a metric space with a
Polish topology, if an s-finite dynamic plan `η` is concentrated on geodesic paths, then almost
every pair of points under its endpoint law is joined by a geodesic path. -/
theorem ae_exists_mem_geodesicPaths_endpointLaw (η : Measure C(I, X)) [SFinite η]
    (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X) :
    ∀ᵐ z ∂η.endpointLaw, ∃ γ ∈ geodesicPaths X, γ 0 = z.1 ∧ γ 1 = z.2 := by
  -- The pairs of endpoints of geodesic paths form an analytic set `S`, which is null-measurable
  -- for the endpoint law, so the measure of its complement is computed on path space.
  have := polishSpace_path X
  set S := (fun γ : C(I, X) ↦ (γ 0, γ 1)) '' geodesicPaths X
  have hS : AnalyticSet S := isClosed_geodesicPaths.analyticSet.image_of_continuous (by fun_prop)
  have hSc : η.endpointLaw Sᶜ = 0 := by
    rw [endpointLaw_def, Measure.map_apply₀ ContinuousMap.measurable_endpoints.aemeasurable
      (hS.nullMeasurableSet _).compl]
    refine measure_mono_null ?_ (ae_iff.1 hη)
    exact fun γ hγ hγg ↦ hγ ⟨γ, hγg, rfl⟩
  refine measure_mono_null (fun z hz ↦ ?_) hSc
  rintro ⟨γ, hγ, hγz⟩
  exact hz ⟨γ, hγ, congr_arg Prod.fst hγz, congr_arg Prod.snd hγz⟩

/-- **A plan on geodesics is determined by its endpoint law when geodesics are unique.** On a
metric space with a Polish topology, let `η` and `η'` be dynamic plans concentrated on geodesic
paths with the same endpoint law, and suppose that almost every pair of points under this law is
joined by at most one geodesic path. Then `η = η'`. -/
theorem eq_of_endpointLaw_eq_of_ae_subsingleton {η η' : Measure C(I, X)} [SFinite η]
    (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X) (hη' : ∀ᵐ γ ∂η', γ ∈ geodesicPaths X)
    (h : η.endpointLaw = η'.endpointLaw)
    (huniq : ∀ᵐ z ∂η.endpointLaw,
      {γ | γ ∈ geodesicPaths X ∧ γ 0 = z.1 ∧ γ 1 = z.2}.Subsingleton) :
    η = η' := by
  obtain ⟨G, hG, hGπ⟩ := exists_measurable_ae_mem_geodesicPaths η.endpointLaw
    (ae_exists_mem_geodesicPaths_endpointLaw η hη)
  -- Every plan on geodesics with the endpoint law of `η` is its pushforward along `G`.
  have key (ζ : Measure C(I, X)) (hζ : ∀ᵐ γ ∂ζ, γ ∈ geodesicPaths X)
      (hζπ : ζ.endpointLaw = η.endpointLaw) : ζ = η.endpointLaw.map G := by
    have hpair := hGπ.and huniq
    rw [← hζπ, endpointLaw_def] at hpair
    have hGe : ∀ᵐ γ ∂ζ, γ = G (γ 0, γ 1) := by
      filter_upwards [ae_of_ae_map ContinuousMap.measurable_endpoints.aemeasurable hpair, hζ]
        with γ ⟨hGγ, hu⟩ hγ
      exact hu ⟨hγ, rfl, rfl⟩ hGγ
    rw [← hζπ, endpointLaw_def, Measure.map_map hG ContinuousMap.measurable_endpoints]
    conv_lhs => rw [← Measure.map_id (μ := ζ)]
    exact Measure.map_congr hGe
  rw [key η hη rfl, key η' hη' h.symm]

end Polish

section QuadraticOptimal

open TauCeti

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A **quadratic optimal dynamic plan** from `μ₀` to `μ₁`: a measure on path space concentrated
on constant-speed geodesics whose endpoint law is an optimal coupling for the squared-distance
cost. The optimal-coupling field forces the plan to have total mass one when the endpoints are
probability laws. -/
structure IsQuadraticOptimalDynamicPlan (η : Measure C(I, X))
    (μ₀ μ₁ : ProbabilityMeasure X) : Prop where
  /-- Almost every path of the dynamic plan is a constant-speed geodesic. -/
  ae_mem_geodesicPaths : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X
  /-- The joint law of the two endpoints is a quadratic optimal coupling. -/
  endpointLaw_isOptimalCoupling :
    IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) η.endpointLaw
      (μ₀ : Measure X) (μ₁ : Measure X)

/-- The endpoint law of a quadratic optimal dynamic plan couples its prescribed endpoints. -/
theorem IsQuadraticOptimalDynamicPlan.endpointLaw_isCoupling {η : Measure C(I, X)}
    {μ₀ μ₁ : ProbabilityMeasure X} (hη : η.IsQuadraticOptimalDynamicPlan μ₀ μ₁) :
    TauCeti.IsCoupling η.endpointLaw (μ₀ : Measure X) (μ₁ : Measure X) :=
  hη.endpointLaw_isOptimalCoupling.toIsCoupling

variable [BorelSpace X]

/-- The time-zero marginal of a quadratic optimal dynamic plan is its source law. -/
theorem IsQuadraticOptimalDynamicPlan.timeMarginal_zero {η : Measure C(I, X)}
    {μ₀ μ₁ : ProbabilityMeasure X} (hη : η.IsQuadraticOptimalDynamicPlan μ₀ μ₁) :
    η.timeMarginal 0 = (μ₀ : Measure X) := by
  rw [← fst_endpointLaw, hη.endpointLaw_isCoupling.fst_eq]

/-- The time-one marginal of a quadratic optimal dynamic plan is its target law. -/
theorem IsQuadraticOptimalDynamicPlan.timeMarginal_one {η : Measure C(I, X)}
    {μ₀ μ₁ : ProbabilityMeasure X} (hη : η.IsQuadraticOptimalDynamicPlan μ₀ μ₁) :
    η.timeMarginal 1 = (μ₁ : Measure X) := by
  rw [← snd_endpointLaw, hη.endpointLaw_isCoupling.snd_eq]

/-- A quadratic optimal dynamic plan between probability laws is itself a probability measure on
path space. -/
theorem IsQuadraticOptimalDynamicPlan.isProbabilityMeasure {η : Measure C(I, X)}
    {μ₀ μ₁ : ProbabilityMeasure X} (hη : η.IsQuadraticOptimalDynamicPlan μ₀ μ₁) :
    IsProbabilityMeasure η := by
  refine ⟨?_⟩
  have hend : η.endpointLaw univ = 1 := by
    rw [← hη.endpointLaw_isCoupling.measure_univ_left, measure_univ]
  rw [endpointLaw_apply η MeasurableSet.univ] at hend
  simpa using hend

end QuadraticOptimal

end MeasureTheory.Measure

namespace TauCeti

section Carrier

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Geodesic plans stay near their endpoints.** If a dynamic plan `η` concentrated on geodesic
paths has its laws at times `0` and `1` carried by the closed balls of radii `r₀` and `r₁` about
`x`, then its law at time `t` is carried by the closed ball of radius `(1 - t) (r₀ + r₁) + r₁`
about `x`: the point at time `t` is within `1 - t` times the endpoint distance of the endpoint at
time `1`. -/
theorem ae_timeMarginal_mem_closedBall {η : Measure C(I, X)} (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X)
    {x : X} {r₀ r₁ : ℝ} (h₀ : ∀ᵐ y ∂η.timeMarginal 0, y ∈ Metric.closedBall x r₀)
    (h₁ : ∀ᵐ y ∂η.timeMarginal 1, y ∈ Metric.closedBall x r₁) (t : I) :
    ∀ᵐ y ∂η.timeMarginal t, y ∈ Metric.closedBall x ((1 - t) * (r₀ + r₁) + r₁) := by
  refine (Measure.ae_timeMarginal_iff measurableSet_closedBall).2 ?_
  filter_upwards [hη, (Measure.ae_timeMarginal_iff measurableSet_closedBall).1 h₀,
    (Measure.ae_timeMarginal_iff measurableSet_closedBall).1 h₁] with γ hγ hγ₀ hγ₁
  have hγt := mem_geodesicPaths_iff.1 hγ t 1
  rw [Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 t.property.2)] at hγt
  have hd : dist (γ 0) (γ 1) ≤ r₀ + r₁ := by
    linarith [dist_triangle (γ 0) x (γ 1), dist_comm x (γ 1)]
  nlinarith [dist_triangle (γ t) (γ 1) x, mul_le_mul_of_nonneg_left hd (sub_nonneg.2 t.property.2)]

end Carrier

section Displacement

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **The displacement along geodesics.** For a dynamic plan `η` concentrated on geodesic paths,
the `Lᵖ` size of the ground distance under the joint law at times `s` and `t` is `|s - t|` times
its `Lᵖ` size under the endpoint law. -/
theorem eLpNorm_edist_map_eq {η : Measure C(I, X)} (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X)
    (p : ℝ≥0∞) (s t : I) :
    eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (η.map fun γ ↦ (γ s, γ t)) =
      edist s t * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p η.endpointLaw := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist
  have hev (r : I) : Measurable fun γ : C(I, X) ↦ γ r := ContinuousMap.measurable_eval r
  rw [Measure.endpointLaw_def,
    eLpNorm_map_measure hd.aestronglyMeasurable ((hev s).prodMk (hev t)).aemeasurable,
    eLpNorm_map_measure hd.aestronglyMeasurable ((hev 0).prodMk (hev 1)).aemeasurable]
  -- Pass to the real distance, which the geodesic condition scales by the constant `dist s t`.
  have hreal (u v : I) : eLpNorm ((fun z : X × X ↦ edist z.1 z.2) ∘ fun γ ↦ (γ u, γ v)) p η =
      eLpNorm (fun γ : C(I, X) ↦ dist (γ u) (γ v)) p η :=
    eLpNorm_congr_eNorm_ae (hd.comp ((hev u).prodMk (hev v))).aestronglyMeasurable
      ((hev u).dist (hev v)).aestronglyMeasurable
      (.of_forall fun γ ↦ by simp [edist_dist, Real.eNorm_of_nonneg])
  rw [hreal, hreal, edist_dist, ← Real.eNorm_of_nonneg dist_nonneg, ← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hη] with γ hγ
  rw [Pi.smul_apply, smul_eq_mul, mem_geodesicPaths_iff.1 hγ s t, Subtype.dist_eq, Real.dist_eq]

/-- **The displacement bound along geodesics.** For a dynamic plan `η` concentrated on geodesic
paths, the `p`-Wasserstein distance between its laws at times `s` and `t` is at most
`|s - t|` times the `Lᵖ` size of the ground distance under its endpoint law. -/
theorem wassersteinEDist_timeMarginal_le {η : Measure C(I, X)}
    (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X) (p : ℝ≥0∞) (s t : I) :
    wassersteinEDist p (η.timeMarginal s) (η.timeMarginal t) ≤
      edist s t * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p η.endpointLaw :=
  (wassersteinEDist_le (η.isCoupling_map_timeMarginal s t) p).trans_eq
    (eLpNorm_edist_map_eq hη p s t)

end Displacement

section Polish

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Geodesic interpolation of an optimal coupling.** On a geodesic space with a Polish topology,
for every exponent `p`, two finite measures `μ` and `ν` admitting a coupling are the laws at times
`0` and `1` of a finite dynamic plan `η` concentrated on geodesic paths, whose endpoint law is an
optimal coupling of `μ` and `ν` and whose laws at any two times `s` and `t` are within
`|s - t| * W_p (μ, ν)` of each other. -/
theorem exists_ae_mem_geodesicPaths_wassersteinEDist_timeMarginal_le [IsGeodesicSpace X] (p : ℝ≥0∞)
    (μ ν : Measure X) [IsFiniteMeasure μ]
    (hcoup : ∃ π, IsCoupling π μ ν) :
    ∃ η : Measure C(I, X), IsFiniteMeasure η ∧ (∀ᵐ γ ∂η, γ ∈ geodesicPaths X) ∧
      η.timeMarginal 0 = μ ∧ η.timeMarginal 1 = ν ∧
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p η.endpointLaw = wassersteinEDist p μ ν ∧
      ∀ s t : I, wassersteinEDist p (η.timeMarginal s) (η.timeMarginal t) ≤
        edist s t * wassersteinEDist p μ ν := by
  obtain ⟨π, hπ, hπopt⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist p μ ν hcoup
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  obtain ⟨η, -, hη, hηπ⟩ := π.exists_ae_mem_geodesicPaths_endpointLaw_eq
    (.of_forall fun z ↦ IsGeodesicSpace.exists_mem_geodesicPaths z.1 z.2)
  have : IsFiniteMeasure (η.map fun γ ↦ (γ 0, γ 1)) := by
    rw [← Measure.endpointLaw_def, hηπ]
    infer_instance
  refine ⟨η, Measure.isFiniteMeasure_of_map (μ := η) (f := fun γ ↦ (γ 0, γ 1))
    ContinuousMap.measurable_endpoints.aemeasurable,
    hη, ?_, ?_, hηπ ▸ hπopt, fun s t ↦ ?_⟩
  · rw [← Measure.fst_endpointLaw, hηπ, hπ.fst_eq]
  · rw [← Measure.snd_endpointLaw, hηπ, hπ.snd_eq]
  · simpa only [hηπ, hπopt] using wassersteinEDist_timeMarginal_le hη p s t

end Polish

end TauCeti
