/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Hyperbolic space in the upper half-space model

For a real inner product space `E`, the upper half-space model `UpperHalfSpace E` of real
hyperbolic space is the open upper half-space `{(x, t) | 0 < t}` of the Euclidean product `E × ℝ`
(that is, `WithLp 2 (E × ℝ)`), with the Riemannian metric `(‖dx‖² + dt²) / t²`: the Euclidean
inner product of two tangent vectors at `(x, t)` divided by `t²`. For `1 ≤ n`, taking
`E = EuclideanSpace ℝ (Fin (n - 1))` gives hyperbolic `n`-space `ℍⁿ`; in particular
`E = EuclideanSpace ℝ (Fin 2)` gives the model space `ℍ³` of hyperbolic three-manifolds.

The metric is the Euclidean metric of `E × ℝ`, restricted to the upper half-space and rescaled by
the analytic positive function `t⁻²`, so it is an analytic Riemannian metric.

For `0 < c`, a linear isometry `A` of `E` and `b ∈ E`, the similarity
`(x, t) ↦ (c • A x + b, c • t)` preserves the upper half-space and scales tangent vectors and the
height `t` by the same factor `c`, so it is a Riemannian isometry. These similarities act
transitively, so the upper half-space model is a homogeneous Riemannian manifold.

Analyticity of the metric and homogeneity are established here. The module
`UpperHalfSpace.Curvature` proves constant curvature `-1`, and `UpperHalfSpace.Metric` combines
this with completeness to construct a `TauCeti.HyperbolicMetric`.

## Main definitions

* `TauCeti.upperHalfSpaceOpens E`: the open upper half-space in `E × ℝ`.
* `TauCeti.UpperHalfSpace E`: the upper half-space as a manifold, with its hyperbolic metric as
  `RiemannianBundle` instance.
* `TauCeti.UpperHalfSpace.height`: the last coordinate `t` of a point.
* `TauCeti.UpperHalfSpace.riemannianMetric`: the analytic hyperbolic metric.
* `TauCeti.UpperHalfSpace.similarity`: the isometry `(x, t) ↦ (c • A x + b, c • t)`.

## Main results

* `TauCeti.UpperHalfSpace.inner_def`: the inner product of tangent vectors at `x` is their
  Euclidean inner product divided by `height x ^ 2` (`TauCeti.UpperHalfSpace.riemannianMetric_inner`
  is the same formula for the bundled metric `riemannianMetric`);
  `TauCeti.UpperHalfSpace.norm_def` and `TauCeti.UpperHalfSpace.eNorm_def` are the corresponding
  norm forms.
* `TauCeti.UpperHalfSpace.finrank_model`: the model space `E × ℝ` has dimension `dim E + 1`.
* `TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff`: a map into the upper half-space is `C^n` iff
  its composite with the inclusion into `E × ℝ` is.
* `TauCeti.UpperHalfSpace.tangentSpaceCastModel_mfderiv` and
  `TauCeti.UpperHalfSpace.tangentSpaceCastModel_curveVelocity`: differentials and curve velocities
  can be computed in the ambient coordinates.
* `TauCeti.UpperHalfSpace.isPretransitive_isom`: the isometry group of the upper half-space model
  acts transitively on it.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 3
  (the upper half-space model of hyperbolic space and its isometries).
* W. P. Thurston, *Three-Dimensional Geometry and Topology, Vol. 1*, Princeton (1997), §2.4 and
  §3.8 (the upper half-space model, and hyperbolic space among the eight model geometries).
-/

public section

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E]

/-- The open upper half-space `{(x, t) | 0 < t}` in the Euclidean product `E × ℝ`. -/
def upperHalfSpaceOpens : Opens (WithLp 2 (E × ℝ)) :=
  ⟨{p | 0 < p.snd}, isOpen_lt continuous_const (WithLp.continuous_snd 2 E ℝ)⟩

variable {E} in
@[simp]
theorem mem_upperHalfSpaceOpens {p : WithLp 2 (E × ℝ)} :
    p ∈ upperHalfSpaceOpens E ↔ 0 < p.snd :=
  Iff.rfl

/-- The upper half-space model of real hyperbolic space: the open upper half-space
`{(x, t) | 0 < t}` of `E × ℝ`, with the hyperbolic metric `(‖dx‖² + dt²) / t²` as its
`RiemannianBundle` instance. For `1 ≤ n` and `E = EuclideanSpace ℝ (Fin (n - 1))` this is
hyperbolic `n`-space. -/
def UpperHalfSpace : Type _ := upperHalfSpaceOpens E

/- `UpperHalfSpace E` is a type synonym for the open subset `upperHalfSpaceOpens E`, so that it
can carry its own `RiemannianBundle` instance; the `show` terms below unfold the synonym to read
the subtype fields. -/

namespace UpperHalfSpace

instance : TopologicalSpace (UpperHalfSpace E) :=
  inferInstanceAs (TopologicalSpace (upperHalfSpaceOpens E))

instance : ChartedSpace (WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  inferInstanceAs (ChartedSpace (WithLp 2 (E × ℝ)) (upperHalfSpaceOpens E))

instance : T3Space (UpperHalfSpace E) :=
  inferInstanceAs (T3Space (upperHalfSpaceOpens E))

/-- The upper half-space over a second-countable space is second countable. -/
instance [SecondCountableTopology E] : SecondCountableTopology (UpperHalfSpace E) :=
  inferInstanceAs (SecondCountableTopology (upperHalfSpaceOpens E))

variable {E}

instance instMeasurableSpace : MeasurableSpace (UpperHalfSpace E) :=
  borel _

instance instBorelSpace : BorelSpace (UpperHalfSpace E) :=
  ⟨rfl⟩

/-- The point of `E × ℝ` represented by a point of the upper half-space. -/
@[coe]
def coe (x : UpperHalfSpace E) : WithLp 2 (E × ℝ) :=
  (show upperHalfSpaceOpens E from x).val

instance : CoeOut (UpperHalfSpace E) (WithLp 2 (E × ℝ)) := ⟨coe⟩

/-- The point of the upper half-space represented by a point of `E × ℝ` with positive last
coordinate. -/
def mk (p : WithLp 2 (E × ℝ)) (hp : 0 < p.snd) : UpperHalfSpace E :=
  (⟨p, hp⟩ : upperHalfSpaceOpens E)

@[simp]
theorem coe_mk (p : WithLp 2 (E × ℝ)) (hp : 0 < p.snd) : (mk p hp : WithLp 2 (E × ℝ)) = p :=
  (rfl)

/-- The horizontal coordinate of `mk p hp` is that of `p`. Not a simp lemma: simp already
reaches the right-hand side through `coe_mk`. -/
theorem fst_mk (p : WithLp 2 (E × ℝ)) (hp : 0 < p.snd) :
    (mk p hp : WithLp 2 (E × ℝ)).fst = p.fst :=
  (rfl)

/-- A point of the upper half-space is determined by the point of `E × ℝ` it represents. -/
theorem coe_injective : Function.Injective (coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  Subtype.val_injective

@[ext]
theorem ext {x y : UpperHalfSpace E} (h : (x : WithLp 2 (E × ℝ)) = y) : x = y :=
  coe_injective h

/-- The height of a point `(x, t)` of the upper half-space: its last coordinate `t`. -/
def height (x : UpperHalfSpace E) : ℝ :=
  (x : WithLp 2 (E × ℝ)).snd

@[simp]
theorem snd_coe (x : UpperHalfSpace E) : (x : WithLp 2 (E × ℝ)).snd = height x :=
  (rfl)

/-- Points of the upper half-space have positive height. -/
theorem height_pos (x : UpperHalfSpace E) : 0 < height x :=
  (show upperHalfSpaceOpens E from x).property

/-- A point of the upper half-space is not a point `(a, 0)` of its boundary hyperplane. -/
theorem coe_ne_toLp (x : UpperHalfSpace E) (a : E) :
    (x : WithLp 2 (E × ℝ)) ≠ WithLp.toLp 2 (a, 0) := fun h ↦
  (height_pos x).ne' (by simpa [← snd_coe] using congrArg WithLp.snd h)

/-- A point of the upper half-space has nonzero last coordinate in `E × ℝ`. -/
theorem snd_coe_ne_zero (x : UpperHalfSpace E) : (x : WithLp 2 (E × ℝ)).snd ≠ 0 := by
  rw [snd_coe]
  exact (height_pos x).ne'

@[simp]
theorem mk_coe (x : UpperHalfSpace E) :
    mk (x : WithLp 2 (E × ℝ)) (by rw [snd_coe]; exact height_pos x) = x :=
  (rfl)

@[simp]
theorem height_mk (p : WithLp 2 (E × ℝ)) (hp : 0 < p.snd) : height (mk p hp) = p.snd :=
  (rfl)

/-- The base point `(0, 1)` of the upper half-space. -/
def basePoint : UpperHalfSpace E :=
  mk (WithLp.toLp 2 (0, 1)) (by simp)

/-- The base point is the point of the upper half-space built from `(0, 1)`. -/
theorem basePoint_def : (basePoint : UpperHalfSpace E) = mk (WithLp.toLp 2 (0, 1)) (by simp) :=
  (rfl)

/-- The base point is `(0, 1)` in `E × ℝ`. -/
@[simp]
theorem coe_basePoint :
    (basePoint : UpperHalfSpace E) = (WithLp.toLp 2 ((0 : E), (1 : ℝ)) : WithLp 2 (E × ℝ)) :=
  coe_mk _ _

/-- The base point has height `1`. -/
@[simp]
theorem height_basePoint : height (basePoint : UpperHalfSpace E) = 1 :=
  height_mk _ _

/-- Two points of the upper half-space with the same horizontal coordinate and the same height
are equal. -/
theorem ext_fst_height {x y : UpperHalfSpace E}
    (hfst : (x : WithLp 2 (E × ℝ)).fst = (y : WithLp 2 (E × ℝ)).fst)
    (hheight : height x = height y) : x = y :=
  ext ((WithLp.ext_iff 2).2 (Prod.ext hfst hheight))

/-- Every chart of the upper half-space is its inclusion in the model space. -/
@[simp]
theorem chartAt_apply (x y : UpperHalfSpace E) :
    chartAt (WithLp 2 (E × ℝ)) x y = (y : WithLp 2 (E × ℝ)) :=
  (rfl)

/-- The charts of the upper half-space do not depend on the base point: each is the restriction
of the identity chart of the model space. -/
theorem chartAt_eq (α x : UpperHalfSpace E) :
    chartAt (WithLp 2 (E × ℝ)) α = chartAt (WithLp 2 (E × ℝ)) x :=
  (rfl)

/-- Every chart of the upper half-space is defined on the whole space. -/
@[simp]
theorem chartAt_source (x : UpperHalfSpace E) :
    (chartAt (WithLp 2 (E × ℝ)) x).source = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ chartAt_eq y x ▸ mem_chart_source (WithLp 2 (E × ℝ)) y

/-- The inclusion of the upper half-space into `E × ℝ` is an open embedding. -/
theorem isOpenEmbedding_coe :
    Topology.IsOpenEmbedding (coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  (upperHalfSpaceOpens E).isOpen.isOpenEmbedding_subtypeVal

/-- The inclusion of the upper half-space into its ambient space is continuous. -/
@[fun_prop]
theorem continuous_coe : Continuous (coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  isOpenEmbedding_coe.continuous

/-- The height function on the upper half-space is continuous. -/
@[fun_prop]
theorem continuous_height : Continuous (height : UpperHalfSpace E → ℝ) :=
  (WithLp.continuous_snd 2 E ℝ).comp continuous_coe

/-- The points of `E × ℝ` coming from the upper half-space are those of positive last
coordinate. -/
@[simp]
theorem range_coe : Set.range (coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) = {p | 0 < p.snd} :=
  Subtype.range_coe

section NormedSpace

variable (E) [NormedSpace ℝ E]

/-- The upper half-space is contractible, by straight-line contraction inside the convex
positive-height half-space. No finite-dimensional or inner-product hypothesis is needed. -/
instance : ContractibleSpace (UpperHalfSpace E) :=
  ((convex_Ioi (0 : ℝ)).linear_preimage (WithLp.sndL 2 ℝ E ℝ).toLinearMap).contractibleSpace
    ⟨WithLp.toLp 2 (0, 1), by simp⟩

instance : IsManifold 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (UpperHalfSpace E) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (upperHalfSpaceOpens E))

variable {E}

/-- The inclusion of the upper half-space into `E × ℝ` is analytic. -/
theorem contMDiff_coe :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ω
      (coe : UpperHalfSpace E → WithLp 2 (E × ℝ)) :=
  contMDiff_subtypeVal (U := upperHalfSpaceOpens E)

variable (E) in
/-- The model space `E × ℝ` of the upper half-space has dimension `dim E + 1`. -/
theorem finrank_model [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  simp

/-- The height function of the upper half-space is analytic. -/
theorem contMDiff_height :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ω (height : UpperHalfSpace E → ℝ) :=
  (WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff.comp contMDiff_coe

/-- The differential of the inclusion of the upper half-space into `E × ℝ` is the identification
of tangent spaces with the model space. -/
theorem mfderiv_coe (x : UpperHalfSpace E) :
    mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (coe : UpperHalfSpace E → _) x =
      ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x).trans
        (NormedSpace.fromTangentSpace (coe x)).symm).toContinuousLinearMap := by
  ext v
  -- Both identifications of tangent vectors with the model space are the identity.
  exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, WithLp 2 (E × ℝ)))
    (U := upperHalfSpaceOpens E) x v

/-- The manifold derivative of a function `h ∘ coe` in the direction of the tangent vector with
model reading `a` is the Fréchet derivative of `h` at `coe x` applied to `a`. No differentiability
is assumed: where `h` is not differentiable, both sides vanish. -/
theorem mvfderiv_comp_coe_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : WithLp 2 (E × ℝ) → F) (x : UpperHalfSpace E) (a : WithLp 2 (E × ℝ)) :
    mvfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) (h ∘ coe) x
        ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x).symm a) =
      fderiv ℝ h (coe x) a := by
  -- `UpperHalfSpace E` is the open subset `upperHalfSpaceOpens E` and `coe` is `Subtype.val`.
  have key : mvfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) (h ∘ coe) x =
      mvfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) h (coe x) :=
    TauCeti.Manifold.mvfderiv_comp_subtype_val (U := upperHalfSpaceOpens E) h x
  rw [key]
  -- On the model space the tangent space cast `tangentSpaceCastModel` is the identity, so
  -- `(tangentSpaceCastModel _ x).symm a` is `a` by definition.
  exact mvfderiv_eq_fderiv_apply h (coe x) _

/-- The differential of the height function is the last coordinate of a tangent vector. -/
theorem mvfderiv_height_apply (x : UpperHalfSpace E)
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    mvfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) height x v =
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v).snd := by
  -- By definition `height x = (coe x).snd`, which is `WithLp.sndL 2 ℝ E ℝ (coe x)`.
  rw [show height = WithLp.sndL 2 ℝ E ℝ ∘ coe from rfl,
    ← (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x).symm_apply_apply v,
    mvfderiv_comp_coe_apply,
    ContinuousLinearMap.fderiv, ContinuousLinearEquiv.apply_symm_apply, WithLp.sndL_apply]

/-- The conformal factor `t⁻²` of the hyperbolic metric is analytic on the upper half-space. -/
theorem contMDiff_inv_height_sq :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ) ω fun x : UpperHalfSpace E ↦ (height x ^ 2)⁻¹ := by
  intro x
  have h : ContDiffAt ℝ ω (fun p : WithLp 2 (E × ℝ) ↦ (p.snd ^ 2)⁻¹) x :=
    (((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt).pow 2).inv
      (pow_ne_zero 2 (height_pos x).ne')
  exact h.contMDiffAt.comp x (contMDiff_coe x)

/-- A map into the upper half-space is `C^n` iff its composite with the inclusion into `E × ℝ`
is. -/
@[simp]
theorem contMDiff_coe_comp_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω} {f : M → UpperHalfSpace E} :
    ContMDiff I 𝓘(ℝ, WithLp 2 (E × ℝ)) n (coe ∘ f) ↔
      ContMDiff I 𝓘(ℝ, WithLp 2 (E × ℝ)) n f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff (upperHalfSpaceOpens E)
    (f : M → upperHalfSpaceOpens E)

/-- The differential of a map from a normed space into upper half-space is the derivative of
its ambient coordinate map. -/
theorem tangentSpaceCastModel_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → UpperHalfSpace E} {x : F} {L : F →L[ℝ] WithLp 2 (E × ℝ)}
    (h : HasFDerivAt (fun y ↦ (f y : WithLp 2 (E × ℝ))) L x) (v : F) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (f x)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × ℝ)) f x v) = L v := by
  have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × ℝ))
      ((Subtype.val : upperHalfSpaceOpens E → WithLp 2 (E × ℝ)) ∘ f) x v =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × ℝ)) f x v :=
    TauCeti.Manifold.mfderiv_subtype_val_comp_apply _
  -- Unfold the composed subtype inclusion to the ambient coercion. simp cannot type-check
  -- h1 at its default transparency because it must also unfold the model tangent spaces.
  change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, WithLp 2 (E × ℝ))
    (fun y ↦ (f y : WithLp 2 (E × ℝ))) x v) = _ at h1
  rw [mfderiv_eq_fderiv, h.fderiv] at h1
  exact h1.symm

/-- The velocity of a curve in upper half-space is the derivative of its ambient coordinate
curve. -/
theorem tangentSpaceCastModel_curveVelocity {γ : ℝ → UpperHalfSpace E} {t : ℝ}
    {v : WithLp 2 (E × ℝ)} (h : HasDerivAt (fun s ↦ (γ s : WithLp 2 (E × ℝ))) v t) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (γ t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, WithLp 2 (E × ℝ)) γ t) = v := by
  rw [TauCeti.Manifold.curveVelocity_apply]
  refine (tangentSpaceCastModel_mfderiv h.hasFDerivAt 1).trans ?_
  simp

/-- The tangent trivializations of the upper half-space do not depend on the base point. -/
theorem trivializationAt_eq (α x : UpperHalfSpace E) :
    trivializationAt (WithLp 2 (E × ℝ)) (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) α =
      trivializationAt (WithLp 2 (E × ℝ)) (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) x := by
  rw [TangentBundle.trivializationAt_eq_localTriv, TangentBundle.trivializationAt_eq_localTriv,
    show achart (WithLp 2 (E × ℝ)) α = achart (WithLp 2 (E × ℝ)) x from
      Subtype.ext (chartAt_eq α x)]

/-- In every chart of the upper half-space, the inverse tangent trivialization is the identity
of `E × ℝ`, read through `tangentSpaceCastModel`. -/
@[simp]
theorem tangentSpaceCastModel_symm_trivializationAt (α x : UpperHalfSpace E)
    (v : WithLp 2 (E × ℝ)) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x
        ((trivializationAt (WithLp 2 (E × ℝ))
          (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) α).symm x v) = v := by
  rw [trivializationAt_eq α x]
  -- `h` is stated for the open subset `upperHalfSpaceOpens E`, of which `UpperHalfSpace E` is a
  -- type synonym. The final `exact` unfolds that synonym, and `tangentSpaceCastModel`, which is
  -- the identity of the model space.
  have h := TauCeti.Manifold.tangentSpaceOpenEquiv_symmL_trivializationAt
    (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (𝕜 := ℝ) (show upperHalfSpaceOpens E from x)
    (show upperHalfSpaceOpens E from x) v
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space,
    Bundle.Trivialization.symmL_apply _ (FiberBundle.mem_baseSet_trivializationAt' _)] at h
  exact h

/-- If a map `f` between upper half-spaces is the restriction of a map `A` from `E × ℝ` to
`F × ℝ` with derivative `L` at `x`, then the differential of `f` at `x` is `L`. -/
theorem tangentSpaceCastModel_mfderiv_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : UpperHalfSpace E → UpperHalfSpace F}
    {A : WithLp 2 (E × ℝ) → WithLp 2 (F × ℝ)} {L : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (F × ℝ)}
    {x : UpperHalfSpace E}
    (hA : HasFDerivAt A L (x : WithLp 2 (E × ℝ))) (hcomp : coe ∘ f = A ∘ coe)
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (F × ℝ)) (f x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (F × ℝ)) f x v) =
      L (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v) := by
  -- Read the base point of `hA` as a point of the open subset, as in the general lemma.
  have hA' : HasFDerivAt A L (show upperHalfSpaceOpens E from x).val := hA
  have h := TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq
    (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (I' := 𝓘(ℝ, WithLp 2 (F × ℝ)))
    (U := upperHalfSpaceOpens E) (V := upperHalfSpaceOpens F) (f := f) hcomp v
  rw [hA'.hasMFDerivAt.mfderiv] at h
  -- `tangentSpaceCastModel` is the identity of the model.
  exact h

/-- The underlying map `(x, t) ↦ (c • A x + b, c • t)` of `similarity c hc A b`. -/
private def similarityMap (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) (x : UpperHalfSpace E) :
    UpperHalfSpace E :=
  mk (c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) (x : WithLp 2 (E × ℝ)) +
    WithLp.toLp 2 (b, 0)) (by simpa using mul_pos hc (height_pos x))

private theorem coe_similarityMap (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) :
    (similarityMap c hc A b x : WithLp 2 (E × ℝ)) =
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) (x : WithLp 2 (E × ℝ)) +
        WithLp.toLp 2 (b, 0) :=
  (rfl)

private theorem height_similarityMap (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) : height (similarityMap c hc A b x) = c * height x := by
  simp [← snd_coe, coe_similarityMap]

/-- The composition law of similarities. -/
private theorem similarityMap_similarityMap (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c')
    (A A' : E ≃ₗᵢ[ℝ] E) (b b' : E) (x : UpperHalfSpace E) :
    similarityMap c hc A b (similarityMap c' hc' A' b' x) =
      similarityMap (c * c') (mul_pos hc hc') (A'.trans A) (c • A b' + b) x :=
  ext_fst_height (by simp [coe_similarityMap, smul_smul, add_assoc])
    (by simp [height_similarityMap, mul_assoc])

/-- The similarity with factor `1`, linear part the identity and translation `0` is the identity.
The factor, linear part and translation are hypotheses rather than literals because `hc` depends
on the factor. -/
private theorem similarityMap_eq_self {c : ℝ} (hc : 0 < c) {A : E ≃ₗᵢ[ℝ] E} {b : E} (hc₁ : c = 1)
    (hA : A = .refl ℝ E) (hb : b = 0) (x : UpperHalfSpace E) : similarityMap c hc A b x = x := by
  subst hc₁ hA hb
  exact ext_fst_height (by simp [coe_similarityMap]) (by simp [height_similarityMap])

private theorem similarityMap_inv_similarityMap (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) :
    similarityMap c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b)) (similarityMap c hc A b x) =
      x := by
  rw [similarityMap_similarityMap]
  exact similarityMap_eq_self _ (inv_mul_cancel₀ hc.ne') A.self_trans_symm
    (add_neg_cancel _) x

private theorem similarityMap_similarityMap_inv (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) :
    similarityMap c hc A b (similarityMap c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b)) x) =
      x := by
  rw [similarityMap_similarityMap]
  exact similarityMap_eq_self _ (mul_inv_cancel₀ hc.ne') A.symm_trans_self
    (by rw [map_neg, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_neg, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul, neg_add_cancel]) x

private theorem contMDiff_similarityMap {n : ℕ∞ω} (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E)
    (b : E) :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) n (similarityMap c hc A b) := by
  refine contMDiff_coe_comp_iff.1 ?_
  have h : ContDiff ℝ n fun p : WithLp 2 (E × ℝ) ↦
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) p + WithLp.toLp 2 (b, 0) :=
    ((LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ)).contDiff.const_smul c).add
      contDiff_const
  exact h.contMDiff.comp (contMDiff_coe.of_le le_top)

private theorem tangentSpaceCastModel_mfderiv_similarityMap (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) (x : UpperHalfSpace E)
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarityMap c hc A b x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarityMap c hc A b) x v) =
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v) := by
  have hA : HasFDerivAt (fun p : WithLp 2 (E × ℝ) ↦
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ) p + WithLp.toLp 2 (b, 0))
      (c • ((LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ)).toContinuousLinearEquiv :
        WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ))) (x : WithLp 2 (E × ℝ)) :=
    ((LinearIsometryEquiv.withLpProdCongr 2 A
      (.refl ℝ ℝ)).toContinuousLinearEquiv.hasFDerivAt.const_smul c).add_const _
  exact tangentSpaceCastModel_mfderiv_apply hA (rfl) v

end NormedSpace

variable [InnerProductSpace ℝ E]

/-- The Euclidean metric of `E × ℝ`, restricted to the upper half-space. -/
private def euclideanMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (WithLp 2 (E × ℝ))
      (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  (riemannianMetricVectorSpace (WithLp 2 (E × ℝ))).restrictOpenTangentSpace
    (upperHalfSpaceOpens E)

private theorem euclideanMetric_inner (x : UpperHalfSpace E)
    (v w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    euclideanMetric.inner x v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x w) := by
  let y : upperHalfSpaceOpens E := x
  have h := Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner
    (riemannianMetricVectorSpace (WithLp 2 (E × ℝ))) (upperHalfSpaceOpens E) y v w
  have ev := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) y v
  have ew := TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) y w
  rw [ev, ew] at h
  exact h

/-- The analytic hyperbolic metric `(‖dx‖² + dt²) / t²` on the upper half-space: the Euclidean
metric of `E × ℝ` multiplied by the positive function `t⁻²`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (WithLp 2 (E × ℝ))
      (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  euclideanMetric.rescale (fun x : UpperHalfSpace E ↦ (height x ^ 2)⁻¹)
    contMDiff_inv_height_sq fun x ↦ inv_pos.mpr (pow_pos (height_pos x) 2)

/-- The upper half-space carries the hyperbolic metric `(‖dx‖² + dt²) / t²`. -/
instance : RiemannianBundle (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The hyperbolic metric is analytic. -/
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (E × ℝ)) ω (WithLp 2 (E × ℝ))
    (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The hyperbolic metric is continuous, as the Riemannian volume construction requires. -/
instance : IsContinuousRiemannianBundle (WithLp 2 (E × ℝ))
    (fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The hyperbolic metric evaluated on two tangent vectors at a point of the upper half-space is
their Euclidean inner product divided by the square of the height. This is the characteristic
lemma of the bundled metric `riemannianMetric`; `inner_def` is its form for the installed
`RiemannianBundle` instance. -/
@[simp]
theorem riemannianMetric_inner (x : UpperHalfSpace E)
    (v w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    riemannianMetric.inner x v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x w) / height x ^ 2 := by
  rw [riemannianMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner, euclideanMetric_inner,
    div_eq_inv_mul]

/-- The metric installed as the `RiemannianBundle` instance of the upper half-space is the
hyperbolic metric `riemannianMetric`. -/
theorem riemannianBundle_g :
    RiemannianBundle.g (E := fun x : UpperHalfSpace E ↦ TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) =
      riemannianMetric.toRiemannianMetric :=
  rfl

/-- The inner product of two tangent vectors at a point of the upper half-space is their
Euclidean inner product divided by the square of the height. -/
@[simp]
theorem inner_def (x : UpperHalfSpace E) (v w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    inner ℝ v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x w) / height x ^ 2 :=
  -- The `RiemannianBundle` instance is `riemannianMetric` (`riemannianBundle_g`), so the inner
  -- product of the instance is `riemannianMetric.inner` by definition.
  riemannianMetric_inner x v w

/-- The norm of a tangent vector at a point of the upper half-space is its Euclidean norm divided
by the height. -/
@[simp]
theorem norm_def (x : UpperHalfSpace E) (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    ‖v‖ = ‖tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v‖ / height x := by
  rw [norm_eq_sqrt_real_inner, inner_def, real_inner_self_eq_norm_sq, ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (height_pos x).le)]

/-- The extended norm of a tangent vector at a point of the upper half-space is its Euclidean
extended norm divided by the height. -/
@[simp]
theorem eNorm_def (x : UpperHalfSpace E) (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    ‖v‖ₑ = ‖tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v‖ₑ / ENNReal.ofReal (height x) := by
  rw [← ofReal_norm, ← ofReal_norm, norm_def,
    ENNReal.ofReal_div_of_pos (height_pos x)]

/-- The similarity `(x, t) ↦ (c • A x + b, c • t)`, for `0 < c` and a linear isometry `A` of
`E`, as an isometry of the upper half-space model: it scales tangent vectors and the height by the
same factor `c`. -/
def similarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) where
  toFun := similarityMap c hc A b
  invFun := similarityMap c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b))
  left_inv := similarityMap_inv_similarityMap c hc A b
  right_inv := similarityMap_similarityMap_inv c hc A b
  contMDiff_toFun := contMDiff_similarityMap c hc A b
  contMDiff_invFun := contMDiff_similarityMap c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b))
  inner_mfderiv' x v w := by
    -- The diffeomorphism under construction is `similarityMap c hc A b` by definition; `change`
    -- states the goal in terms of that function, so that its differential lemma applies.
    change inner ℝ
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarityMap c hc A b) x v)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarityMap c hc A b) x w) =
      inner ℝ v w
    rw [inner_def, inner_def, tangentSpaceCastModel_mfderiv_similarityMap,
      tangentSpaceCastModel_mfderiv_similarityMap, height_similarityMap, real_inner_smul_left,
      real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
    have := (height_pos x).ne'
    field_simp

/-- The coercion of `similarity c hc A b` to a function is `similarityMap c hc A b`: the coercion
of an isometry is the `toFun` field of its underlying equivalence. -/
private theorem coe_similarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    ⇑(similarity c hc A b) = similarityMap c hc A b :=
  (rfl)

/-- The similarity `similarity c hc A b` sends `(x, t)` to `(c • A x + b, c • t)`. -/
@[simp]
theorem coe_similarity_apply (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) :
    (similarity c hc A b x : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 (c • A (x : WithLp 2 (E × ℝ)).fst + b, c * height x) := by
  rw [coe_similarity, coe_similarityMap]
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))

/-- The similarity `similarity c hc A b` multiplies heights by `c`. -/
@[simp]
theorem height_similarity_apply (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) : height (similarity c hc A b x) = c * height x := by
  rw [coe_similarity, height_similarityMap]

/-- The differential of the similarity `similarity c hc A b` is `c` times the linear isometry
`(x, t) ↦ (A x, t)`. -/
theorem tangentSpaceCastModel_mfderiv_similarity (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (x : UpperHalfSpace E) (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarity c hc A b x)
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (similarity c hc A b) x v) =
      c • LinearIsometryEquiv.withLpProdCongr 2 A (.refl ℝ ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) x v) := by
  rw [coe_similarity]
  exact tangentSpaceCastModel_mfderiv_similarityMap c hc A b x v

/-- The similarity with factor `1`, linear part the identity and translation `0` is the identity
isometry. -/
@[simp]
theorem similarity_one : similarity 1 one_pos (.refl ℝ E) 0 = 1 := by
  ext x
  rw [coe_similarity, similarityMap_eq_self one_pos rfl rfl rfl, RiemannianIsometry.one_apply]

/-- Composing similarities multiplies their scale factors and composes their linear parts. -/
@[simp]
theorem similarity_mul_similarity (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (A A' : E ≃ₗᵢ[ℝ] E)
    (b b' : E) :
    similarity c hc A b * similarity c' hc' A' b' =
      similarity (c * c') (mul_pos hc hc') (A'.trans A) (c • A b' + b) := by
  ext x
  rw [RiemannianIsometry.mul_apply, coe_similarity, coe_similarity, coe_similarity,
    similarityMap_similarityMap]

/-- The inverse of a similarity is the similarity with the inverse scale factor and the inverse
linear part. -/
@[simp]
theorem similarity_inv (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    (similarity c hc A b)⁻¹ = similarity c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b)) :=
  inv_eq_iff_mul_eq_one.2 (by
    ext x
    rw [RiemannianIsometry.mul_apply, coe_similarity, coe_similarity,
      similarityMap_similarityMap_inv, RiemannianIsometry.one_apply])

/-- The isometry group of the upper half-space model acts transitively: it is a homogeneous
Riemannian manifold. -/
instance isPretransitive_isom :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E))
      (UpperHalfSpace E) := by
  refine ⟨fun x y ↦ ?_⟩
  -- Scale by `height y / height x`, then translate horizontally to land on `y`.
  have hc : 0 < height y / height x := div_pos (height_pos y) (height_pos x)
  refine ⟨similarity (height y / height x) hc (.refl ℝ E)
    ((y : WithLp 2 (E × ℝ)).fst - (height y / height x) • (x : WithLp 2 (E × ℝ)).fst), ?_⟩
  rw [RiemannianIsometry.smul_def]
  exact ext_fst_height (by simp) (by simp [(height_pos x).ne'])

end UpperHalfSpace

end TauCeti
