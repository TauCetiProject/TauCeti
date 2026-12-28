/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# A manifold carrying a chosen Riemannian metric

The Riemannian API (gradient, volume density, Levi-Civita connection, curvature) is driven by a
`RiemannianBundle` instance on the tangent bundle. Comparing two metrics `g` and `g'` on the same
manifold `M`, for instance a metric and a conformal rescaling of it, would require two
incompatible instances on the same carrier. Instead, `TauCeti.WithMetric g` is a copy of `M`
whose `RiemannianBundle` instance is `g`; different metrics give different copies, and each
copy has exactly one metric instance.

The copy carries the topology, charts and manifold structure of `M`, transported along the
tautological equivalence `ofWithMetric : WithMetric g → M`, and the Borel `σ`-algebra of that
topology. The map `ofWithMetric` is a diffeomorphism of every order, its differential is the
identity of the model space, and the metric of the copy is the pullback of `g` along it. Two
copies of `M` are related by the identity diffeomorphism
`TauCeti.WithMetric.diffeomorphWithMetric`.

## Main definitions

* `TauCeti.WithMetric g`: the manifold `M` with the Riemannian metric `g`, together with the
  conversions `TauCeti.WithMetric.toWithMetric` and `TauCeti.WithMetric.ofWithMetric`.
* `TauCeti.WithMetric.diffeomorph`: the diffeomorphism `WithMetric g ≃ M`.
* `TauCeti.WithMetric.diffeomorphWithMetric`: the identity diffeomorphism between the copies of
  `M` carrying two metrics.
* `TauCeti.WithMetric.metric`: the metric of the copy, the pullback of `g` along `ofWithMetric`,
  installed as its `RiemannianBundle` instance.

## Main results

* `TauCeti.WithMetric.mfderiv_ofWithMetric`: the differential of `ofWithMetric` is the identity.
* `TauCeti.WithMetric.mfderiv_comp_ofWithMetric`: the chain rule for a function read on the copy,
  without a differentiability hypothesis.
* `TauCeti.WithMetric.inner_def`: the inner product of the copy is `g` evaluated on the
  transported tangent vectors.
* `TauCeti.WithMetric.norm_sq_eq_inner`,
  `TauCeti.WithMetric.norm_sq_mfderiv_diffeomorphWithMetric`: the squared norms of a tangent vector
  for the metrics of two copies.
* `TauCeti.WithMetric.seminorm_mfderiv_ofWithMetric`: the norm of a tangent vector of the copy is
  its norm for `g`.
* `TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame`: the chart frames of the copy are
  those of `M`.
-/

public section

open Bundle Set
open scoped Manifold ContDiff NNReal Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The manifold `M` carrying the Riemannian metric `g`: a copy of `M` whose `RiemannianBundle`
instance is `g`. Distinct metrics on `M` give distinct copies, so that two metrics can be compared
without installing two metric instances on one carrier. -/
@[ext]
structure WithMetric (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) where
  /-- The point of `M` regarded as a point of the copy carrying `g`. -/
  toWithMetric (g) ::
  /-- The underlying point of `M`. -/
  ofWithMetric : M

namespace WithMetric

section Charts

variable (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))

/-- The tautological equivalence between the copy of `M` carrying `g` and `M`. -/
def equiv : WithMetric g ≃ M where
  toFun := ofWithMetric
  invFun := toWithMetric g
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : WithMetric g) : equiv g x = x.ofWithMetric :=
  (rfl)

@[simp]
theorem equiv_symm_apply (x : M) : (equiv g).symm x = toWithMetric g x :=
  (rfl)

@[simp]
theorem ofWithMetric_toWithMetric (x : M) : (toWithMetric g x).ofWithMetric = x :=
  (rfl)

@[simp]
theorem toWithMetric_ofWithMetric (x : WithMetric g) : toWithMetric g x.ofWithMetric = x :=
  (rfl)

variable {g} in
theorem ofWithMetric_injective : Function.Injective (ofWithMetric : WithMetric g → M) :=
  (equiv g).injective

theorem toWithMetric_injective : Function.Injective (toWithMetric g) :=
  (equiv g).symm.injective

variable {g} in
@[simp]
theorem ofWithMetric_inj {x y : WithMetric g} : x.ofWithMetric = y.ofWithMetric ↔ x = y :=
  ofWithMetric_injective.eq_iff

/-- Two points of `M` give the same point of the copy only if they are equal. Not tagged
`@[simp]`: `simp` already proves it with the constructor lemma
`TauCeti.WithMetric.toWithMetric.injEq`. -/
theorem toWithMetric_inj {x y : M} : toWithMetric g x = toWithMetric g y ↔ x = y :=
  (toWithMetric_injective g).eq_iff

/-- The copy of `M` carrying `g` has the topology of `M`. -/
instance : TopologicalSpace (WithMetric g) :=
  TopologicalSpace.induced ofWithMetric ‹_›

/-- The tautological homeomorphism between the copy of `M` carrying `g` and `M`. -/
def homeomorph : WithMetric g ≃ₜ M where
  toEquiv := equiv g
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem coe_homeomorph : ⇑(homeomorph g) = ofWithMetric :=
  (rfl)

@[simp]
theorem coe_homeomorph_symm : ⇑(homeomorph g).symm = toWithMetric g :=
  (rfl)

variable {g} in
/-- A compactly supported function remains compactly supported on the copy carrying `g`. -/
theorem _root_.HasCompactSupport.comp_ofWithMetric {A : Type*} [Zero A] {f : M → A}
    (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ (ofWithMetric : WithMetric g → M)) := by
  simpa only [coe_homeomorph] using hf.comp_homeomorph (homeomorph g)

/-- A set of `M` is compact if and only if its preimage in the copy carrying `g` is compact. -/
@[simp]
theorem isCompact_preimage_ofWithMetric {K : Set M} :
    IsCompact (ofWithMetric ⁻¹' K : Set (WithMetric g)) ↔ IsCompact K :=
  (homeomorph g).isCompact_preimage

/-- The copy of a nonempty manifold is nonempty. -/
instance [Nonempty M] : Nonempty (WithMetric g) :=
  (equiv g).nonempty

/-- The copy of a regular manifold is regular. -/
instance [RegularSpace M] : RegularSpace (WithMetric g) :=
  (homeomorph g).isInducing.regularSpace

/-- The copy of a preconnected manifold is preconnected. -/
instance [PreconnectedSpace M] : PreconnectedSpace (WithMetric g) :=
  (homeomorph g).symm.surjective.denseRange.preconnectedSpace (homeomorph g).symm.continuous

/-- The copy of a connected manifold is connected. -/
instance [ConnectedSpace M] : ConnectedSpace (WithMetric g) :=
  (homeomorph g).symm.surjective.connectedSpace (homeomorph g).symm.continuous

/-- The copy of a second-countable manifold is second-countable. -/
instance [SecondCountableTopology M] : SecondCountableTopology (WithMetric g) :=
  (homeomorph g).secondCountableTopology

/-- The copy of a Hausdorff manifold is Hausdorff. -/
instance [T2Space M] : T2Space (WithMetric g) :=
  (homeomorph g).isEmbedding.t2Space

/-- The copy of a regular Hausdorff manifold is regular Hausdorff. -/
instance [T3Space M] : T3Space (WithMetric g) :=
  (homeomorph g).isEmbedding.t3Space

/-- The copy of a compact manifold is compact. -/
instance [CompactSpace M] : CompactSpace (WithMetric g) :=
  (homeomorph g).symm.compactSpace

/-- The copy of a Lindelöf manifold is Lindelöf. -/
instance [LindelofSpace M] : LindelofSpace (WithMetric g) :=
  isLindelof_univ_iff.1 <| by
    simpa only [(homeomorph g).symm.surjective.range_eq] using
      isLindelof_range (homeomorph g).symm.continuous

/-- The copy of `M` carrying `g` is measured on its Borel `σ`-algebra. -/
instance : MeasurableSpace (WithMetric g) := borel _

instance : BorelSpace (WithMetric g) := ⟨rfl⟩

/-- The projection from the metric copy is a measurable embedding for the Borel structures. -/
theorem measurableEmbedding_ofWithMetric [MeasurableSpace M] [BorelSpace M] :
    MeasurableEmbedding (ofWithMetric : WithMetric g → M) :=
  (homeomorph g).measurableEmbedding

/-- The inclusion into the metric copy is a measurable embedding for the Borel structures. -/
theorem measurableEmbedding_toWithMetric [MeasurableSpace M] [BorelSpace M] :
    MeasurableEmbedding (toWithMetric g) :=
  (homeomorph g).symm.measurableEmbedding

/-- The identity map from the copy of `M` carrying `g` to the copy carrying `g'` is a measurable
embedding. -/
theorem measurableEmbedding_toWithMetric_ofWithMetric {n' : ℕ∞ω}
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) :
    MeasurableEmbedding fun x : WithMetric g ↦ toWithMetric g' x.ofWithMetric := by
  have hcoe : ⇑((homeomorph g).trans (homeomorph g').symm) =
      (fun x : WithMetric g ↦ toWithMetric g' x.ofWithMetric) := by
    funext x
    simp only [Homeomorph.trans_apply, coe_homeomorph, coe_homeomorph_symm]
  rw [← hcoe]
  exact ((homeomorph g).trans (homeomorph g').symm).measurableEmbedding

/-- The copy of `M` carrying `g` has the charts of `M`, precomposed with `ofWithMetric`. -/
instance : ChartedSpace H (WithMetric g) :=
  (homeomorph g).pullbackChartedSpace

theorem chartAt_eq (x : WithMetric g) :
    chartAt H x = (homeomorph g).transOpenPartialHomeomorph (chartAt H x.ofWithMetric) :=
  (rfl)

/-- The chart transitions of the copy are those of `M`, so it is a manifold of the same
smoothness. -/
instance {k : ℕ∞ω} [IsManifold I k M] : IsManifold I k (WithMetric g) :=
  (homeomorph g).pullback_isManifold I k

variable {g}

theorem mem_chartAt_source_iff (α x : WithMetric g) :
    x ∈ (chartAt H α).source ↔ x.ofWithMetric ∈ (chartAt H α.ofWithMetric).source :=
  Iff.rfl

theorem extChartAt_apply (α x : WithMetric g) :
    extChartAt I α x = extChartAt I α.ofWithMetric x.ofWithMetric :=
  (rfl)

theorem extChartAt_symm_apply (α : WithMetric g) (z : E) :
    (extChartAt I α).symm z = toWithMetric g ((extChartAt I α.ofWithMetric).symm z) :=
  (rfl)

/-- The preferred extended charts of the copy have the targets of those of `M`. -/
theorem extChartAt_target_ofWithMetric (α : WithMetric g) :
    (extChartAt I α).target = (extChartAt I α.ofWithMetric).target := by
  simp only [extChartAt_target, chartAt_eq, Homeomorph.transOpenPartialHomeomorph_target]

variable (g) in
/-- The preferred extended charts of the copy, read through `toWithMetric`, have the sources of
those of `M`. -/
theorem preimage_toWithMetric_extChartAt_source (α : M) :
    toWithMetric g ⁻¹' (extChartAt I (toWithMetric g α)).source = (extChartAt I α).source := by
  ext x
  simp only [extChartAt_source, mem_preimage, mem_chartAt_source_iff]

/-- The tangent trivializations of the copy read a tangent vector in the same coordinates as
those of `M`. -/
theorem trivializationAt_apply_snd (α x : WithMetric g) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) α ⟨x, v⟩).2 =
      (trivializationAt E (TangentSpace I) α.ofWithMetric ⟨x.ofWithMetric, v⟩).2 :=
  (rfl)

/-- The tangent trivializations of the copy and of `M` have the same inverse on fibres. -/
theorem trivializationAt_linearEquivAt_symm_apply (α x : WithMetric g)
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hx' : x.ofWithMetric ∈ (trivializationAt E (TangentSpace I) α.ofWithMetric).baseSet)
    (z : E) :
    ((trivializationAt E (TangentSpace I) α).linearEquivAt ℝ x hx).symm z =
      ((trivializationAt E (TangentSpace I) α.ofWithMetric).linearEquivAt ℝ x.ofWithMetric
        hx').symm z := by
  apply ((trivializationAt E (TangentSpace I) α).linearEquivAt ℝ x hx).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((trivializationAt_apply_snd α x _).trans
    (Trivialization.linearEquivAt_apply _ _ hx' _).symm |>.trans
      (LinearEquiv.apply_symm_apply _ _)).symm

end Charts

variable {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

section Diffeomorph

variable (g) in
/-- The tautological diffeomorphism, of every order, between the copy of `M` carrying `g` and
`M`. -/
def diffeomorph (k : ℕ∞ω) : WithMetric g ≃ₘ^k⟮I, I⟯ M :=
  (homeomorph g).pullbackDiffeomorph I k

@[simp]
theorem coe_diffeomorph (k : ℕ∞ω) : ⇑(diffeomorph g k) = ofWithMetric :=
  (homeomorph g).coe_pullbackDiffeomorph I k

@[simp]
theorem coe_diffeomorph_symm (k : ℕ∞ω) : ⇑(diffeomorph g k).symm = toWithMetric g :=
  (homeomorph g).coe_pullbackDiffeomorph_symm I k

end Diffeomorph

section Derivatives

theorem continuous_ofWithMetric : Continuous (ofWithMetric : WithMetric g → M) :=
  (homeomorph g).continuous

theorem continuous_toWithMetric : Continuous (toWithMetric g) :=
  (homeomorph g).symm.continuous

/-- In charts, `ofWithMetric` is the identity near the base point. -/
private theorem writtenInExtChartAt_ofWithMetric_eventuallyEq (x : WithMetric g) :
    writtenInExtChartAt I I x ofWithMetric =ᶠ[𝓝[range I] extChartAt I x x] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x.ofWithMetric] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_symm_apply]
  exact (extChartAt I x.ofWithMetric).right_inv hz

/-- In charts, `toWithMetric g` is the identity near the base point. -/
private theorem writtenInExtChartAt_toWithMetric_eventuallyEq (x : M) :
    writtenInExtChartAt I I x (toWithMetric g) =ᶠ[𝓝[range I] extChartAt I x x] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_apply]
  exact (extChartAt I x).right_inv hz

/-- `ofWithMetric` is a diffeomorphism, hence smooth of every order. -/
theorem contMDiff_ofWithMetric {k : ℕ∞ω} :
    ContMDiff I I k (ofWithMetric : WithMetric g → M) :=
  coe_diffeomorph (g := g) k ▸ (diffeomorph g k).contMDiff

/-- `toWithMetric g` is a diffeomorphism, hence smooth of every order. -/
theorem contMDiff_toWithMetric {k : ℕ∞ω} : ContMDiff I I k (toWithMetric g) :=
  coe_diffeomorph_symm (g := g) k ▸ (diffeomorph g k).symm.contMDiff

/-- The differential of `ofWithMetric` is the identity of the model space. -/
theorem hasMFDerivAt_ofWithMetric (x : WithMetric g) :
    HasMFDerivAt I I ofWithMetric x (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  ⟨continuous_ofWithMetric.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (writtenInExtChartAt_ofWithMetric_eventuallyEq x)
    ((writtenInExtChartAt_ofWithMetric_eventuallyEq x).eq_of_nhdsWithin (mem_range_self _))⟩

/-- The differential of `toWithMetric g` is the identity of the model space. -/
theorem hasMFDerivAt_toWithMetric (x : M) :
    HasMFDerivAt I I (toWithMetric g) x (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  ⟨continuous_toWithMetric.continuousAt, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (writtenInExtChartAt_toWithMetric_eventuallyEq x)
    ((writtenInExtChartAt_toWithMetric_eventuallyEq x).eq_of_nhdsWithin (mem_range_self _))⟩

/-! The tangent spaces `TangentSpace I x` of a point `x` of the copy and
`TangentSpace I x.ofWithMetric` of the underlying point of `M` are both, by definition, the model
space `E`. The following lemmas state that the differentials of `ofWithMetric` and `toWithMetric g`
are the identity under this identification; later statements comparing tangent vectors of the copy
with tangent vectors of `M` go through these lemmas rather than through the identification. -/

/-- The differential of `ofWithMetric` is the identity of the model space. -/
theorem mfderiv_ofWithMetric (x : WithMetric g) :
    mfderiv I I ofWithMetric x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  (hasMFDerivAt_ofWithMetric x).mfderiv

/-- The differential of `toWithMetric g` is the identity of the model space. -/
theorem mfderiv_toWithMetric (x : M) :
    mfderiv I I (toWithMetric g) x = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  (hasMFDerivAt_toWithMetric x).mfderiv

/-- The differential of `ofWithMetric` maps a tangent vector to itself. -/
theorem mfderiv_ofWithMetric_apply (x : WithMetric g) (v : TangentSpace I x) :
    mfderiv I I ofWithMetric x v = v :=
  DFunLike.congr_fun (mfderiv_ofWithMetric x) v

/-- The differential of `toWithMetric g` maps a tangent vector to itself. -/
theorem mfderiv_toWithMetric_apply (x : M) (v : TangentSpace I x) :
    mfderiv I I (toWithMetric g) x v = v :=
  DFunLike.congr_fun (mfderiv_toWithMetric x) v

/-- Transporting a tangent vector of `M` to the copy and back gives the vector itself. -/
@[simp]
theorem mfderiv_ofWithMetric_mfderiv_toWithMetric (x : M) (v : TangentSpace I x) :
    mfderiv I I ofWithMetric (toWithMetric g x) (mfderiv I I (toWithMetric g) x v) = v := by
  rw [mfderiv_ofWithMetric_apply, mfderiv_toWithMetric_apply]

/-- Transporting a tangent vector of the copy to `M` and back gives the vector itself. -/
@[simp]
theorem mfderiv_toWithMetric_mfderiv_ofWithMetric (x : WithMetric g) (v : TangentSpace I x) :
    mfderiv I I (toWithMetric g) x.ofWithMetric (mfderiv I I ofWithMetric x v) = v := by
  rw [mfderiv_toWithMetric_apply, mfderiv_ofWithMetric_apply]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map out of `M` is differentiable at a point exactly when it is differentiable as a map out
of the copy of `M`. -/
theorem mdifferentiableAt_comp_ofWithMetric_iff {u : M → M'} {x : WithMetric g} :
    MDifferentiableAt I I' (u ∘ ofWithMetric) x ↔ MDifferentiableAt I I' u x.ofWithMetric := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x (hasMFDerivAt_ofWithMetric x).mdifferentiableAt⟩
  exact h.comp (g := u ∘ ofWithMetric) (f := toWithMetric g) x.ofWithMetric
    (hasMFDerivAt_toWithMetric x.ofWithMetric).mdifferentiableAt

/-- The chain rule along `ofWithMetric`. Since `ofWithMetric` is a diffeomorphism, it holds
without a differentiability hypothesis on `u`. -/
theorem mfderiv_comp_ofWithMetric (u : M → M') (x : WithMetric g) :
    mfderiv I I' (u ∘ ofWithMetric) x =
      (mfderiv I I' u x.ofWithMetric).comp (mfderiv I I ofWithMetric x) := by
  by_cases h : MDifferentiableAt I I' u x.ofWithMetric
  · exact mfderiv_comp x h (hasMFDerivAt_ofWithMetric x).mdifferentiableAt
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.zero_comp,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_comp_ofWithMetric_iff.not.2 h)]

/-- Viewing a map on the copies with specified metrics preserves its differential
on model tangent vectors. -/
theorem mfderiv_toWithMetric_comp_ofWithMetric_apply
    {m : ℕ∞ω} [IsManifold I' 1 M']
    (h : ContMDiffRiemannianMetric I' m E' (fun y : M' ↦ TangentSpace I' y))
    {u : M → M'} (x : WithMetric g)
    (v : TangentSpace I x) :
    mfderiv I I' (toWithMetric h ∘ (u ∘ ofWithMetric)) x v = mfderiv I I' u x.ofWithMetric v := by
  have hcomp := Diffeomorph.mfderiv_diffeomorph_comp (K := I) (diffeomorph h 1).symm
    one_ne_zero (u ∘ ofWithMetric) x
  rw [coe_diffeomorph_symm (g := h) 1] at hcomp
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_comp_ofWithMetric, mfderiv_ofWithMetric_apply,
    mfderiv_toWithMetric_apply]
  -- The tangent spaces over both metric copies are definitionally the model spaces.
  rfl

/-- The differential of a vector-valued function pulls back along `ofWithMetric`, without
any differentiability hypothesis on the function. -/
theorem mvfderiv_comp_ofWithMetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : M → F) (x : WithMetric g) :
    mvfderiv I (u ∘ ofWithMetric) x =
      (mvfderiv I u x.ofWithMetric).comp (mfderiv I I ofWithMetric x) := by
  simp only [mvfderiv, mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_assoc]
  -- The remaining goal only differs by `(u ∘ ofWithMetric) x = u x.ofWithMetric`.
  rfl

/-- The differential of a vector-valued function read on the copy of `M`. -/
theorem mvfderiv_comp_ofWithMetric_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : M → F) (x : WithMetric g) (v : TangentSpace I x) :
    mvfderiv I (u ∘ ofWithMetric) x v =
      mvfderiv I u x.ofWithMetric (mfderiv I I ofWithMetric x v) :=
  DFunLike.congr_fun (mvfderiv_comp_ofWithMetric u x) v

end Derivatives

/-- The derivative of the underlying coordinate of an open subset of a normed space carrying
a chosen Riemannian metric is the identity on the model space. -/
@[simp] theorem mvfderiv_coe_ofWithMetric_apply {Ω : TopologicalSpace.Opens E}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) n E (fun x : Ω ↦ TangentSpace 𝓘(ℝ, E) x)}
    (x : WithMetric g) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y : WithMetric g ↦ (y.ofWithMetric : E)) x v = v := by
  refine (mvfderiv_comp_ofWithMetric_apply (Subtype.val : Ω → E) x v).trans ?_
  rw [TauCeti.Manifold.mvfderiv_subtype_val_apply]
  exact mfderiv_ofWithMetric_apply x v

section DiffeomorphWithMetric

variable {n' n'' : ℕ∞ω}

variable (g) in
/-- The identity diffeomorphism from the copy of `M` carrying `g` to the copy carrying `g'`.
The two metrics may have different regularities. -/
def diffeomorphWithMetric
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω) :
    WithMetric g ≃ₘ^k⟮I, I⟯ WithMetric g' :=
  (diffeomorph g k).trans (diffeomorph g' k).symm

@[simp]
theorem diffeomorphWithMetric_apply
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω)
    (x : WithMetric g) :
    diffeomorphWithMetric g g' k x = toWithMetric g' x.ofWithMetric := by
  simp [diffeomorphWithMetric]

@[simp]
theorem diffeomorphWithMetric_symm
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω) :
    (diffeomorphWithMetric g g' k).symm = diffeomorphWithMetric g' g k :=
  Diffeomorph.ext fun _ ↦ (diffeomorphWithMetric g g' k).injective (by simp)

@[simp]
theorem diffeomorphWithMetric_trans
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))
    (g'' : ContMDiffRiemannianMetric I n'' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω) :
    (diffeomorphWithMetric g g' k).trans (diffeomorphWithMetric g' g'' k) =
      diffeomorphWithMetric g g'' k :=
  Diffeomorph.ext fun _ ↦ by simp

/-- The differential of the identity diffeomorphism between two copies of `M` is the identity of
the model space. -/
theorem mfderiv_diffeomorphWithMetric
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω)
    (x : WithMetric g) :
    mfderiv I I (diffeomorphWithMetric g g' k) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [show ⇑(diffeomorphWithMetric g g' k) = toWithMetric g' ∘ ofWithMetric from
    funext (diffeomorphWithMetric_apply g' k)]
  exact ((hasMFDerivAt_toWithMetric x.ofWithMetric).comp x (hasMFDerivAt_ofWithMetric x)).mfderiv

/-- `ofWithMetric` sends the differential of `diffeomorphWithMetric` back to
`mfderiv I I ofWithMetric`, transported along `(diffeomorphWithMetric g g' k x).ofWithMetric =
x.ofWithMetric`. -/
theorem mfderiv_ofWithMetric_diffeomorphWithMetric
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω) (hk : k ≠ 0)
    (x : WithMetric g) (v : TangentSpace I x) :
    tangentSpaceCast I (diffeomorphWithMetric g g' k x).ofWithMetric x.ofWithMetric
        (mfderiv I I ofWithMetric (diffeomorphWithMetric g g' k x)
          ((diffeomorphWithMetric g g' k).mfderivToContinuousLinearEquiv hk x v)) =
      mfderiv I I ofWithMetric x v := by
  set Φ := diffeomorphWithMetric g g' k
  have hcomp : (ofWithMetric : WithMetric g' → M) ∘ Φ = ofWithMetric := funext fun _ ↦ by simp [Φ]
  have h := DFunLike.congr_fun
    ((Filter.EventuallyEq.of_eq hcomp.symm).mfderiv_eq (I := I) (I' := I) (x := x)) v
  rw [(Φ.isLocalDiffeomorph x).mfderiv_comp hk ofWithMetric, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← Φ.mfderivToContinuousLinearEquiv_apply hk x v] at h
  exact h.symm

/-- Transporting a basepoint-dependent expression along `mfderiv_ofWithMetric_diffeomorphWithMetric`
reduces evaluation at `(diffeomorphWithMetric g g' k x).ofWithMetric` to evaluation at
`x.ofWithMetric`. -/
theorem congr_mfderiv_ofWithMetric_diffeomorphWithMetric {α : Sort*}
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (k : ℕ∞ω) (hk : k ≠ 0)
    (F : ∀ b : M, TangentSpace I b → α) (x : WithMetric g) (v : TangentSpace I x) :
    F (diffeomorphWithMetric g g' k x).ofWithMetric
        (mfderiv I I ofWithMetric (diffeomorphWithMetric g g' k x)
          ((diffeomorphWithMetric g g' k).mfderivToContinuousLinearEquiv hk x v)) =
      F x.ofWithMetric (mfderiv I I ofWithMetric x v) :=
  apply_eq_of_tangentSpaceCast F (by simp)
    (mfderiv_ofWithMetric_diffeomorphWithMetric g' k hk x v)

end DiffeomorphWithMetric

section Metric

variable [FiniteDimensional ℝ E]

variable (g) in
/-- The metric of the copy of `M` carrying `g`: the pullback of `g` along `ofWithMetric`. -/
def metric : ContMDiffRiemannianMetric I n E (fun x : WithMetric g ↦ TangentSpace I x) :=
  g.pullback ofWithMetric contMDiff_ofWithMetric fun x ↦ by
    rw [mfderiv_ofWithMetric]
    exact Function.injective_id

/-- The copy of `M` carrying `g` has the metric `g`. -/
instance : RiemannianBundle (fun x : WithMetric g ↦ TangentSpace I x) :=
  ⟨(metric g).toRiemannianMetric⟩

/-- The metric of the copy of `M` carrying a `C^n` metric is `C^n`. -/
instance : IsContMDiffRiemannianBundle I n E (fun x : WithMetric g ↦ TangentSpace I x) :=
  Bundle.instIsContMDiffRiemannianBundle (metric g)

/-- The metric of the copy of `M` carrying `g` is continuous. -/
instance : IsContinuousRiemannianBundle E (fun x : WithMetric g ↦ TangentSpace I x) :=
  Bundle.instIsContinuousRiemannianBundle (metric g).toContinuousRiemannianMetric

/-- The inner product of two tangent vectors of the copy of `M` carrying `g` is `g` evaluated on
the corresponding tangent vectors of `M`. -/
theorem inner_def (x : WithMetric g) (v w : TangentSpace I x) :
    inner ℝ v w =
      g.inner x.ofWithMetric (mfderiv I I ofWithMetric x v) (mfderiv I I ofWithMetric x w) :=
  ContMDiffRiemannianMetric.pullback_inner _ _ _ _ x v w

/-- Reading a smooth map on the copies carrying a metric and its pullback preserves the
tangent inner products. The differential need only be injective. -/
theorem inner_mfderiv_toWithMetric_comp_ofWithMetric_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
    (h : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (n + 1) f) (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : WithMetric (h.pullback f hf hinj)) (v w : TangentSpace I x) :
    let f' := toWithMetric h ∘ (f ∘ ofWithMetric)
    inner ℝ (mfderiv I J f' x v) (mfderiv I J f' x w) = inner ℝ v w := by
  dsimp only
  rw [inner_def (toWithMetric h (f x.ofWithMetric)), inner_def x]
  rw [mfderiv_ofWithMetric_apply (I := J) (toWithMetric h (f x.ofWithMetric)),
    mfderiv_ofWithMetric_apply (I := J) (toWithMetric h (f x.ofWithMetric))]
  simp only [mfderiv_ofWithMetric_apply, mfderiv_toWithMetric_comp_ofWithMetric_apply]
  exact (h.pullback_inner f hf hinj x.ofWithMetric v w).symm

/-- The squared norm of a tangent vector of the copy of `M` carrying `g` is `g` evaluated on the
corresponding tangent vector of `M`. -/
theorem norm_sq_eq_inner (x : WithMetric g) (v : TangentSpace I x) :
    ‖v‖ ^ 2 =
      g.inner x.ofWithMetric (mfderiv I I ofWithMetric x v) (mfderiv I I ofWithMetric x v) := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

/-- The norm of a tangent vector of the copy of `M` carrying `g` is the norm for `g` of the
corresponding tangent vector of `M`. -/
theorem seminorm_mfderiv_ofWithMetric (x : WithMetric g) (v : TangentSpace I x) :
    g.toRiemannianMetric.seminorm x.ofWithMetric (mfderiv I I ofWithMetric x v) = ‖v‖ := by
  refine (RiemannianMetric.seminorm_apply _ _ _).trans ?_
  exact (congrArg Real.sqrt (norm_sq_eq_inner x v)).symm.trans (Real.sqrt_sq (norm_nonneg v))

/-- The squared norm of the image of a tangent vector under the identity diffeomorphism from the
copy of `M` carrying `g` to the copy carrying `g'` is `g'` evaluated on the corresponding tangent
vector of `M`. The two metrics may have different regularities. -/
theorem norm_sq_mfderiv_diffeomorphWithMetric {n' : ℕ∞ω}
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) {k : ℕ∞ω} (hk : k ≠ 0)
    (x : WithMetric g) (v : TangentSpace I x) :
    ‖mfderiv I I (diffeomorphWithMetric g g' k) x v‖ ^ 2 =
      g'.inner x.ofWithMetric (mfderiv I I ofWithMetric x v) (mfderiv I I ofWithMetric x v) := by
  rw [norm_sq_eq_inner]
  simpa only [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] using
    congr_mfderiv_ofWithMetric_diffeomorphWithMetric g' k hk (fun y w ↦ g'.inner y w w) x v

variable (g) in
/-- The tangent inner product at the copy of `x` in `WithMetric g` is `g.inner x`. -/
@[simp]
theorem inner_toWithMetric (x : M) (v w : TangentSpace I (toWithMetric g x)) :
    inner ℝ v w = g.inner x v w := by
  rw [inner_def, mfderiv_ofWithMetric_apply, mfderiv_ofWithMetric_apply, ofWithMetric_toWithMetric]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A pointwise comparison with `g` bounds the differential of `ofWithMetric` by the same
factor. Only the metric comparison for the given tangent vector is needed. -/
theorem norm_mfderiv_ofWithMetric_le_mul {C : ℝ≥0} {x : WithMetric g}
    {v : TangentSpace I x}
    (hg : ‖mfderiv I I ofWithMetric x v‖ ^ 2 ≤ (C : ℝ) ^ 2 *
      g.inner x.ofWithMetric (mfderiv I I ofWithMetric x v) (mfderiv I I ofWithMetric x v)) :
    ‖mfderiv I I ofWithMetric x v‖ ≤ C * ‖v‖ := by
  rw [← norm_sq_eq_inner, ← mul_pow] at hg
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg C.coe_nonneg (norm_nonneg _))
    two_ne_zero).1 hg

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A pointwise upper bound on `g` by `C²` times the original squared tangent norm bounds the
differential of `toWithMetric` by `C` times the original norm. -/
theorem norm_mfderiv_toWithMetric_le_mul {C : ℝ≥0} {x : M} {v : TangentSpace I x}
    (hg : g.inner x v v ≤ (C : ℝ) ^ 2 * ‖v‖ ^ 2) :
    ‖mfderiv I I (toWithMetric g) x v‖ ≤ C * ‖v‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg C.coe_nonneg (norm_nonneg _)) two_ne_zero).1
  rwa [norm_sq_eq_inner, mfderiv_ofWithMetric_mfderiv_toWithMetric, mul_pow]

/-- The chart frames of the copy of `M` are those of `M`. -/
theorem mfderiv_ofWithMetric_chartLocalFrame (α x : WithMetric g)
    (i : Fin (Module.finrank ℝ E)) :
    mfderiv I I ofWithMetric x (Riemannian.Tensor.chartLocalFrame (I := I) α i x) =
      Riemannian.Tensor.chartLocalFrame (I := I) α.ofWithMetric i x.ofWithMetric := by
  by_cases hx : x ∈ (chartAt H α).source
  · rw [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hx,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α.ofWithMetric
        ((mem_chartAt_source_iff α x).1 hx),
      mfderiv_ofWithMetric_apply]
    simp only [Trivialization.basisAt, Module.Basis.map_apply]
    exact trivializationAt_linearEquivAt_symm_apply α x _ _ _
  · rw [Riemannian.Tensor.chartLocalFrame_def, Riemannian.Tensor.chartLocalFrame_def,
      Trivialization.localFrame_apply_of_notMem _ _
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx),
      Trivialization.localFrame_apply_of_notMem _ _
        (by simpa only [TangentBundle.trivializationAt_baseSet] using
          (mem_chartAt_source_iff α x).not.1 hx),
      map_zero]

open Riemannian.Tensor in
/-- The chart Gram matrix of the copy of `M` carrying `g` is the Gram matrix of `g` in the chart
frame of `M`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.chartGramMatrix_toWithMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (α x : M) :
    chartGramMatrix (I := I) (WithMetric.toWithMetric g α) (WithMetric.toWithMetric g x) =
      Matrix.of fun i j ↦
        g.inner x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x) := by
  ext i j
  rw [chartGramMatrix_apply, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame]
  rfl

end Metric

end WithMetric

end TauCeti
