/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.Segment.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.FDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Complex.Circle.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import TauCeti.Analysis.Normed.Group.BallSphere
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The stereographic charts of the sphere, and the smooth embeddings of spheres induced by
linear isometries

Mathlib charts the unit sphere of an `(n + 1)`-dimensional real inner product space by
stereographic projection, the preferred chart at `v` projecting from the antipode `-v`
(`EuclideanSpace.instChartedSpaceSphere`). This file records the facts about these charts
that computations in a chart at a chosen point use: which stereographic projection the preferred
chart is, that the extended chart at `v` sends `v` to the origin of the model space, and that the
inverse of a stereographic chart is a smooth embedding of the model space into the sphere. Read in
the ambient space, the inverse of stereographic projection has injective derivative, so it is a
regular parametrization of the sphere minus a point. Stereographic projection from `v` is a
diffeomorphism from the sphere minus `v` onto the model space, and from the sphere minus `v` and
`-v` onto the punctured model space, since it sends exactly `-v` to the origin.

It then uses the charts to show that a linear isometry `ι : F →ₗᵢ[ℝ] E` restricts to a smooth
embedding of unit spheres, `LinearIsometry.unitSphereMap`. Stereographic projection is defined
from inner products and orthogonal projections, both of which `ι` preserves, so `ι` carries the
stereographic chart at `v` to the stereographic chart at `ι v`: in those two charts, `ι` reads as a
linear isometry `LinearIsometry.stereographicModelMap` of the model Euclidean spaces, and a linear
isometry is the inclusion of a factor in a product decomposition
(`LinearIsometry.prodOrthogonalRangeEquiv`). That is the normal form Mathlib's
`Manifold.IsImmersionAt` asks for, and together with the isometric embedding of the spheres it
makes the restriction a smooth embedding. Great circles, the geometric presentation of the unknot,
are the case of a linear isometry `ℂ →ₗᵢ[ℝ] E`. A family of linear isometries depending smoothly on
a parameter likewise acts smoothly on the sphere.

Finally, the covering map `Circle.exp : ℝ → S¹` has injective derivative everywhere, so that a
loop and its lift to `ℝ` have the same tangent lines, and its local inverse, the argument, is smooth
away from `-1`. A differentiable path or loop in a sphere of dimension at least two omits a point,
allowing the entire path or loop to be read in one stereographic chart.

A `C¹` map from the unit sphere into a normed real vector space is Lipschitz for
the chord distance induced by the ambient norm.

## Main results

* `TauCeti.finrank_euclideanSpace_fin_succ_fact`: the dimension of `ℝⁿ⁺¹`, in the form the
  stereographic charts of its unit sphere take it.
* `TauCeti.injective_fderiv_stereoInvFunAux_comp_coe`: the inverse of stereographic projection
  from `v`, as a map from `(ℝ ∙ v)ᗮ` to the ambient space, has injective derivative.
* `TauCeti.coe_stereographic_symm_apply`: the value of the inverse of stereographic projection
  from `v`, read in the ambient space.
* `TauCeti.inner_coe_stereographic_symm_apply`, `TauCeti.inner_coe_stereographic'_symm_apply`:
  the inner product with `v` of the point of the sphere at `w` under the inverse of stereographic
  projection from `v`.
* `TauCeti.fact_finrank_orthogonal_span_singleton_coe_sphere`: the orthogonal complement `v^⊥` of
  a point `v` of `Sⁿ⁺¹` has dimension `n + 1`, so its unit sphere, the sphere of unit tangent
  vectors at `v`, is an `n`-dimensional manifold.
* `LinearIndependent.finCons_mvfderiv_coe_sphere`: a point `u` of the sphere followed by the image
  in the ambient space of a linearly independent family of tangent vectors at `u` is linearly
  independent.
* `TauCeti.exists_mvfderiv_coe_sphere_eq`: a vector orthogonal to a point of the sphere is the
  image in the ambient space of a tangent vector at that point.
* `TauCeti.chartAt_sphere`: the preferred chart at `v` is `stereographic' n (-v)`.
* `ContMDiff.exists_lipschitzWith_of_sphere`: a `C¹` map from the unit sphere into a normed real
  vector space is Lipschitz for chord distance.
* `TauCeti.extChartAt_sphere`: the same identification for the preferred extended chart.
* `TauCeti.extChartAt_sphere_apply_self`: the preferred extended chart at `v` sends `v` to `0`.
* `TauCeti.extChartAt_sphere_apply_neg`: its total extension also sends the pole `-v` to `0`.
* `TauCeti.stereographic'_apply_self`: the total stereographic projection sends its pole to `0`.
* `TauCeti.isSmoothEmbedding_stereographic'_symm`: the inverse of a stereographic chart is a
  smooth embedding of the model space into the sphere.
* `TauCeti.isSmoothEmbedding_coe_sphere`: the inclusion of the sphere into the ambient space is a
  smooth embedding.
* `TauCeti.coe_comp_stereographic'_symm`, `TauCeti.contDiff_coe_comp_stereographic'_symm`,
  `TauCeti.injective_fderiv_coe_comp_stereographic'_symm`: read in the ambient space, the inverse
  of a stereographic chart is `stereoInvFunAux` precomposed with a linear isometry, so it is smooth
  with injective derivative.
* `TauCeti.norm_coe_stereographic'_symm_sub_sq`, `TauCeti.norm_coe_stereographic'_symm_add_sq`:
  in the stereographic chart from `v`, the point at `y` is at squared distance `16 / (‖y‖² + 4)`
  from `v` and `4 ‖y‖² / (‖y‖² + 4)` from `-v`.
* `TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top`: the complements of two antipodal
  points cover the sphere.
* `TauCeti.stereographicDiffeomorph`, `TauCeti.stereographicPuncturedDiffeomorph`: stereographic
  projection from `v` as a diffeomorphism from the sphere minus `v` onto `ℝⁿ`, and from the sphere
  minus `v` and `-v` onto `ℝⁿ \ {0}`.
* `LinearIsometry.stereographic'_unitSphereMap`: the stereographic charts read a linear isometry
  of unit spheres as a linear isometry of the model spaces.
* `LinearIsometry.isSmoothEmbedding_unitSphereMap`: the restriction of a linear isometry to the
  unit spheres is a smooth embedding, at every differentiability order.
* `LinearIsometry.mvfderiv_coe_comp_unitSphereMap`: the differential of that restriction, read in
  the ambient spaces, is the linear isometry itself.
* `TauCeti.contMDiff_unitSphereEquiv_apply`: a smooth family of linear isometries acts smoothly
  on the unit sphere.
* `Circle.instContMDiffSMul`, `Circle.instContMDiffConstSMul`: the circle acts smoothly on every
  complex normed space by scalar multiplication.
* `Circle.instContMDiffSMulSphere`: the circle acts smoothly on the unit sphere of a complex inner
  product space.
* `TauCeti.contMDiff_circleExp_two_pi_mul`: the standard loop `t ↦ exp (2π i t)` of the circle is
  smooth.
* `TauCeti.injective_mfderiv_circleExp`, `TauCeti.surjective_mfderiv_circleExp`: the derivative of
  `Circle.exp : ℝ → S¹` is bijective.
* `TauCeti.mvfderiv_coe_mfderiv_circleExp`: read in `ℂ`, the generator of `t ↦ exp (t i)`, the
  velocity of `Circle.exp` at `0`, is `i`.
* `TauCeti.contMDiffAt_circle_arg`: the argument is smooth on the circle away from `-1`.
* `TauCeti.isLocalDiffeomorphAt_circleExp`: `Circle.exp : ℝ → S¹` is a `Cⁿ` local diffeomorphism
  at every point, for every `n`.
* `TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`: so is the covering `t ↦ exp (2π i t)` of the
  circle by the real line.
* `TauCeti.toSpanSingleton_deriv_comp_circleExp`,
  `TauCeti.toSpanSingleton_deriv_chart_comp_circleExp`: the chain rule for a map of the circle read
  along `Circle.exp`, into a normed space or, through a chart, into a manifold.
* `TauCeti.contDiffOn_chart_comp_circleExp`: a `Cⁿ` map of the circle, read in a chart of the
  maximal atlas along `Circle.exp` on an arc, is `Cⁿ`.
* `TauCeti.deriv_chart_comp_circleExp_eq`, `TauCeti.deriv_chart_comp_circleExp_ne_zero`: two maps
  of the circle agreeing to first order at `exp (t i)` have the same velocity at `t` when read in a
  chart of the maximal atlas along `Circle.exp`, and that velocity is nonzero for an immersion.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq`: two maps of the circle into a normed space
  with the same velocity at `t` along `Circle.exp` have the same derivative at `exp (t i)`.
* `TauCeti.deriv_comp_circleExp_ne_zero_and_range_mfderiv`: lifting along `Circle.exp` a map of
  the circle with injective derivative at `exp (t i)` gives a nonzero derivative at `t` spanning
  its tangent line there.
* `TauCeti.injective_mfderiv_of_deriv_comp_circleExp_ne_zero`: conversely, a map of the circle
  whose lift along `Circle.exp` has nonzero derivative at `t` has injective derivative at
  `exp (t i)`.
* `TauCeti.smul_deriv_coe_comp_circleExp`: the chain rule for a loop in a sphere read along
  `Circle.exp` in the ambient space.
* `TauCeti.inner_deriv_coe_comp_circleExp_eq_zero`,
  `TauCeti.deriv_coe_comp_circleExp_ne_zero`: the velocity of a loop in a sphere, read along
  `Circle.exp` in the ambient space, is tangent to the sphere, and nonzero where the loop is
  immersive.
* `TauCeti.mfderiv_eq_of_deriv_coe_comp_circleExp_eq`,
  `TauCeti.deriv_coe_comp_circleExp_eq_of_mfderiv_eq`: two loops in a sphere through the same point
  have the same derivative there exactly when they have the same velocity, read along
  `Circle.exp`.
* `TauCeti.mfderiv_eq_of_deriv_comp_circleExp_eq_prod`: two maps of `S¹ × ℝ` into `Sⁿ × ℝ` which
  agree on a line `{z₀} × ℝ` have the same derivative at `(z₀, t)` when their slices at time `t`
  have the same velocity at `z₀` along `Circle.exp`.
* `TauCeti.deriv_coe_fst_comp_circleExp_ne_zero`: for such a map which is the line `s ↦ (y, s)`
  over `z₀` and has injective derivative, the sphere component of the slice has nonzero velocity.
* `TauCeti.exists_contMDiff_circle_hasDerivAt`: an arbitrarily small smooth function on the circle
  vanishing at a given point with velocity `1` there along `Circle.exp`.
* `TauCeti.exists_notMem_range_circle_sphere`: a differentiable loop in a sphere of dimension
  at least two omits a point.
* `TauCeti.contMDiff_coe_sphere_compl_zero`, `TauCeti.contMDiff_normalize_sphere`: the inclusion
  of the unit sphere into the punctured space `E \ {0}` and the radial projection
  `x ↦ x / ‖x‖` back onto the sphere are smooth; `TauCeti.contMDiff_normalize_compl_zero` is the
  radial projection read in `E`, `TauCeti.contMDiffAt_sphereDirection` gives the smoothness of the
  total direction map `TauCeti.sphereDirection e` away from the origin, whose derivative kills only
  what the derivative of `x ↦ x / ‖x‖` kills
  (`TauCeti.fderiv_normalize_apply_eq_zero_of_mfderiv_sphereDirection`), and
  `TauCeti.contDiffAt_sphereExtend` pulls back `C^m` regularity along the radial projection to the
  `0`-homogeneous radial extension, and `TauCeti.contDiffAt_sphereCone` to the cone over a map on
  the sphere.
* `TauCeti.norm_sub_le_of_norm_fderiv_sphereExtend_le`: a bound on the derivative of the radial
  extension on the annulus `1 / 2 ≤ ‖y‖ ≤ 1` bounds the differences of a map on short chords.
* `TauCeti.coeSphereMap`, `TauCeti.normalizeSphereMap`: the inclusion of the sphere into `E` and
  the radial projection of the punctured space onto the sphere, as bundled `C^m` maps.
* `TauCeti.conjSphere`, `TauCeti.contMDiff_conjSphere`: complex conjugation on the unit circle
  of `ℂ`, a smooth involution.
* `TauCeti.contMDiff_zpow_sphere`, `TauCeti.mvfderiv_coe_zpow_sphere_apply`: the power maps
  `z ↦ z ^ k` of the unit circle of `ℂ` are smooth, and read in `ℂ` the derivative of `z ↦ z ^ k`
  at `z` is multiplication by `k z ^ (k - 1)`.
-/

public section

noncomputable section

open Function Manifold Metric Module Set TopologicalSpace
open scoped Manifold InnerProductSpace ContDiff

namespace TauCeti

/-- The dimension of `ℝⁿ⁺¹`, in the form `Fact (finrank ℝ E = n + 1)` taken by the stereographic
charts of the unit sphere of `E`. Installed with `attribute [local instance]`, it lets results
stated for the unit sphere of a general `E` apply to the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem finrank_euclideanSpace_fin_succ_fact (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse of stereographic projection from a unit vector `v` has injective derivative at
every point of the hyperplane `(ℝ ∙ v)ᗮ`. -/
theorem injective_fderiv_stereoInvFunAux_comp_coe {v : E} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    Injective (fderiv ℝ (stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)) w) := by
  set ψ := stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)
  have hd : DifferentiableAt ℝ ψ w :=
    (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero w
  -- Stereographic projection is a left inverse of `ψ`, differentiable near `ψ w ≠ v`.
  have hnorm : ‖ψ w‖ = 1 := mem_sphere_zero_iff_norm.1 (stereoInvFunAux_mem hv w.property)
  have hne : innerSL ℝ v (ψ w) ≠ 1 := by
    rw [innerSL_apply_apply, Ne, inner_eq_one_iff_of_norm_eq_one hv hnorm]
    exact fun h => stereoInvFun_ne_north_pole hv w (Subtype.ext h.symm)
  have hst : DifferentiableAt ℝ (stereoToFun v) (ψ w) :=
    ((contDiffOn_stereoToFun (n := 1)).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_ne_fun (innerSL ℝ v).continuous continuous_const).mem_nhds hne)
  have hcomp : fderiv ℝ (stereoToFun v) (ψ w) ∘L fderiv ℝ ψ w = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp w hst hd, show stereoToFun v ∘ ψ = id from funext (stereo_right_inv hv),
      fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ (stereoToFun v) (ψ w)) fun u => by
    simpa using congrArg (fun L => L u) hcomp

/-- Inverse stereographic projection from a unit vector `v` sends a point `w` of the hyperplane
`vᗮ` to `(‖w‖² + 4)⁻¹ • (4 • w + (‖w‖² - 4) • v)`. -/
@[simp]
theorem coe_stereographic_symm_apply {v : E} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ((stereographic hv).symm w : E) =
      (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • (w : E) + (‖w‖ ^ 2 - 4) • v) :=
  -- The inverse of `stereographic` is `stereoInvFun` by definition.
  stereoInvFun_apply hv w

/-- Inverse stereographic projection from a unit vector `v` sends a point `w` of the hyperplane
`vᗮ` to a point of the sphere whose inner product with `v` is `(‖w‖² - 4) / (‖w‖² + 4)`. -/
theorem inner_coe_stereographic_symm_apply {v : E} (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ⟪((stereographic hv).symm w : E), v⟫_ℝ = (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have hw : ⟪(w : E), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property
  have hvv : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  have h4 : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  simp only [coe_stereographic_symm_apply, inner_smul_left, inner_add_left, hw, hvv,
    RCLike.conj_to_real]
  field_simp
  ring

end Stereographic

section OrthogonalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1 + 1)]

/-- The orthogonal complement of a point of the unit sphere of an `(n + 2)`-dimensional space has
dimension `n + 1`, so its own unit sphere is an `n`-dimensional manifold. Through the derivative
of the inclusion, it is the sphere of unit tangent vectors at the point
(`range_mvfderiv_subtypeVal`). -/
instance fact_finrank_orthogonal_span_singleton_coe_sphere (p : sphere (0 : E) 1) :
    Fact (finrank ℝ (ℝ ∙ (p : E))ᗮ = n + 1) :=
  ⟨Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)⟩

end OrthogonalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- A point of the sphere followed by the image of a linearly independent family of tangent
vectors at it is linearly independent in `E`: the derivative of the inclusion is injective with
range `u^⊥`, which does not contain `u`. -/
theorem _root_.LinearIndependent.finCons_mvfderiv_coe_sphere (u : sphere (0 : E) 1)
    {v : Fin n → TangentSpace (𝓡 n) u} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ
      (Fin.cons (u : E) fun i ↦ mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) u (v i)) :=
  LinearIndependent.finCons_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere u)
    (hv.map' _ (LinearMap.ker_eq_bot_of_injective (injective_mvfderiv_subtypeVal_sphere u)))
    fun _ ↦ range_mvfderiv_subtypeVal (n := n) u ▸ LinearMap.mem_range_self _ _

/-- A vector orthogonal to a point `x` of the unit sphere is the image in `E` of a tangent vector
at `x`. -/
theorem exists_mvfderiv_coe_sphere_eq (x : sphere (0 : E) 1) {u : E} (hu : ⟪(x : E), u⟫_ℝ = 0) :
    ∃ v : TangentSpace (𝓡 n) x, mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x v = u := by
  have h : u ∈ (ℝ ∙ (x : E))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
  rw [← range_mvfderiv_subtypeVal (n := n) x] at h
  exact LinearMap.mem_range.1 h

/-- The preferred chart of the sphere at `v` is the stereographic projection from `-v`. -/
theorem chartAt_sphere (v : sphere (0 : E) 1) :
    chartAt (EuclideanSpace ℝ (Fin n)) v = stereographic' n (-v) :=
  rfl

/-- The preferred extended chart of the sphere is stereographic projection from the antipode,
with no additional coordinate rescaling. -/
theorem extChartAt_sphere (v : sphere (0 : E) 1) :
    extChartAt (𝓡 n) v = (stereographic' n (-v)).toPartialEquiv := by
  simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_sphere]

-- Not `@[simp]`: simp unfolds `extChartAt (𝓡 n) v v` to `chartAt _ v v` before this lemma can
-- fire, so it fails `simpNF`.
/-- The preferred extended chart of the sphere at `v` sends `v` to the origin. -/
theorem extChartAt_sphere_apply_self (v : sphere (0 : E) 1) : extChartAt (𝓡 n) v v = 0 := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, id_comp, chartAt_sphere, stereographic',
    OpenPartialHomeomorph.trans_apply, stereographic_neg_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph, map_zero]

/-- The inverse of a stereographic chart is a smooth embedding of the model Euclidean space into
the sphere, onto the complement of the centre of projection: read in that same chart it is the
identity. -/
theorem isSmoothEmbedding_stereographic'_symm (v : sphere (0 : E) 1) {k : ℕ∞ω} :
    IsSmoothEmbedding (𝓡 n) (𝓡 n) k (stereographic' n v).symm := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun w ↦ ?_,
    ((stereographic' n v).symm.isOpenEmbedding (by simp)).isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.prodUnique ℝ _ _)
    (OpenPartialHomeomorph.refl _) (stereographic' n v) (mem_univ w)
    ((stereographic' n v).map_target (by simp))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := k) w)
    (IsManifold.subset_maximalAtlas ⟨v, rfl⟩)
    (fun u _ ↦ (stereographic' n v).map_target (by simp)) fun u _ ↦ ?_
  simp

/-- The inclusion of the unit sphere into the ambient space is a smooth embedding, at every
regularity. -/
theorem isSmoothEmbedding_coe_sphere {k : ℕ∞ω} :
    IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, E) k ((↑) : sphere (0 : E) 1 → E) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by
    rw [(Fact.out : finrank ℝ E = n + 1)]
    omega)
  -- The criterion by the differential needs a positive order, so apply it at order `ω`.
  exact ⟨((contMDiff_coe_sphere (m := ω)).isImmersion_of_injective_mfderiv le_top
    fun x ↦ injective_mvfderiv_iff.1 (injective_mvfderiv_subtypeVal_sphere x)).of_le le_top,
    Topology.IsEmbedding.subtypeVal⟩

/-- Read in the ambient space, the inverse of the stereographic chart `stereographic' n v` is the
inverse `stereoInvFunAux v` of stereographic projection, precomposed with the linear isometry of
`ℝⁿ` onto the hyperplane `(ℝ ∙ v)ᗮ` that the chart uses. -/
theorem coe_comp_stereographic'_symm (v : sphere (0 : E) 1) :
    ((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm =
      stereoInvFunAux (v : E) ∘ ((↑) : (ℝ ∙ (v : E))ᗮ → E) ∘
        (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
          (ne_zero_of_mem_unit_sphere v)).repr.symm := by
  funext y
  simp [stereographic'_symm_apply, smul_add]

/-- In the stereographic chart from `v`, the point of the sphere at `y` has inner product
`(‖y‖² - 4) / (‖y‖² + 4)` with `v`. -/
theorem inner_coe_stereographic'_symm_apply (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪((stereographic' n v).symm y : E), v⟫_ℝ = (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  -- `stereographic' n v` is `stereographic` followed by the linear isometry `U` onto `ℝⁿ`.
  have h : ((stereographic' n v).symm y : E) =
      ((stereographic (norm_eq_of_mem_sphere v)).symm (U.symm y) : E) :=
    congrFun (coe_comp_stereographic'_symm v) y
  rw [h, inner_coe_stereographic_symm_apply, LinearIsometryEquiv.norm_map]

/-- The open hemisphere opposite the pole corresponds to the ball of radius two. -/
theorem inner_coe_stereographic'_symm_apply_neg_iff (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪((stereographic' n v).symm y : E), v⟫_ℝ < 0 ↔ ‖y‖ < 2 := by
  rw [inner_coe_stereographic'_symm_apply, div_lt_iff₀ (by positivity), zero_mul, sub_neg,
    ← sq_lt_sq₀ (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The equator orthogonal to the pole corresponds to the sphere of radius two. -/
theorem inner_coe_stereographic'_symm_apply_eq_zero_iff (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⟪((stereographic' n v).symm y : E), v⟫_ℝ = 0 ↔ ‖y‖ = 2 := by
  rw [inner_coe_stereographic'_symm_apply, div_eq_iff (by positivity), zero_mul, sub_eq_zero,
    ← sq_eq_sq₀ (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- In the stereographic chart from `v`, the point of the sphere at `y` is at squared distance
`16 / (‖y‖² + 4)` from `v`. -/
theorem norm_coe_stereographic'_symm_sub_sq (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖((stereographic' n v).symm y : E) - v‖ ^ 2 = 16 / (‖y‖ ^ 2 + 4) := by
  have h4 : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [norm_sub_sq_real, inner_coe_stereographic'_symm_apply, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere]
  field_simp
  ring

/-- In the stereographic chart from `v`, the point of the sphere at `y` is at squared distance
`4 ‖y‖² / (‖y‖² + 4)` from the antipode `-v`. -/
theorem norm_coe_stereographic'_symm_add_sq (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖((stereographic' n v).symm y : E) + v‖ ^ 2 = 4 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 4) := by
  have h4 : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [norm_add_sq_real, inner_coe_stereographic'_symm_apply, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere]
  field_simp
  ring

/-- Read in the ambient space, the inverse of a stereographic chart is smooth. -/
theorem contDiff_coe_comp_stereographic'_symm (v : sphere (0 : E) 1) {k : ℕ∞ω} :
    ContDiff ℝ k (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) := by
  rw [coe_comp_stereographic'_symm]
  exact contDiff_stereoInvFunAux.comp ((ℝ ∙ (v : E))ᗮ.subtypeL.contDiff.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere v)).repr.symm.toContinuousLinearEquiv.contDiff)

/-- Read in the ambient space, the inverse of a stereographic chart has injective derivative at
every point. -/
theorem injective_fderiv_coe_comp_stereographic'_symm (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    Injective (fderiv ℝ (((↑) : sphere (0 : E) 1 → E) ∘ (stereographic' n v).symm) y) := by
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  rw [coe_comp_stereographic'_symm, ← Function.comp_assoc,
    ← LinearIsometryEquiv.coe_toContinuousLinearEquiv U.symm,
    ContinuousLinearEquiv.comp_right_fderiv]
  exact (injective_fderiv_stereoInvFunAux_comp_coe (norm_eq_of_mem_sphere v) _).comp
    U.symm.injective

/-- Stereographic projection from `v` is a chart in the maximal atlas of the sphere, at every
regularity. -/
theorem stereographic'_mem_maximalAtlas (v : sphere (0 : E) 1) {k : ℕ∞ω} :
    stereographic' n v ∈ IsManifold.maximalAtlas (𝓡 n) k (sphere (0 : E) 1) :=
  IsManifold.subset_maximalAtlas ⟨v, rfl⟩

/-- The total stereographic projection from `v` sends its pole `v`, outside the chart source,
to the origin. -/
@[simp]
theorem stereographic'_apply_self (v : sphere (0 : E) 1) : stereographic' n v v = 0 := by
  simp [stereographic', stereographic_apply,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]

/-- Stereographic projection from `v` sends the antipode `-v` to the origin. -/
@[simp]
theorem stereographic'_apply_neg (v : sphere (0 : E) 1) : stereographic' n v (-v) = 0 := by
  simp [stereographic', stereographic_apply_neg]

/-- The total extension of the preferred sphere chart sends its projection pole `-v`, outside
the chart source, to the origin. -/
theorem extChartAt_sphere_apply_neg (v : sphere (0 : E) 1) : extChartAt (𝓡 n) v (-v) = 0 := by
  rw [extChartAt_sphere, OpenPartialHomeomorph.coe_toPartialEquiv]
  exact stereographic'_apply_self (-v)

/-- Away from the centre `v` of projection, stereographic projection from `v` sends exactly the
antipode `-v` to the origin. -/
theorem stereographic'_eq_zero_iff {v x : sphere (0 : E) 1} (hx : x ≠ v) :
    stereographic' n v x = 0 ↔ x = -v :=
  ⟨fun h ↦ (stereographic' n v).injOn (by simpa using hx)
    (by simpa using (ne_neg_of_mem_unit_sphere ℝ v).symm)
    (h.trans (stereographic'_apply_neg v).symm), fun h ↦ h ▸ stereographic'_apply_neg v⟩

/-- The complements of two antipodal points cover the sphere. -/
theorem compl_singleton_sup_compl_singleton_neg_eq_top (v : sphere (0 : E) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ ⊔ ⟨{-v}ᶜ, isOpen_compl_singleton⟩ :
      Opens (sphere (0 : E) 1)) = ⊤ := by
  have := HasUniqueDiv.of_isTorsionFree ℝ E
  ext1
  simpa using compl_singleton_union_compl_singleton_neg one_ne_zero v

/-- Stereographic projection from `v`, as a smooth diffeomorphism from the sphere minus `v` onto the
model space `ℝⁿ`. -/
def stereographicDiffeomorph (v : sphere (0 : E) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens (sphere (0 : E) 1)) ≃ₘ⟮𝓡 n, 𝓡 n⟯
      EuclideanSpace ℝ (Fin n) where
  toFun x := stereographic' n v x
  invFun y := ⟨(stereographic' n v).symm y, by
    simpa using (stereographic' n v).map_target (x := y) (by simp)⟩
  left_inv x := Subtype.ext ((stereographic' n v).left_inv (by simp))
  right_inv y := (stereographic' n v).right_inv (by simp)
  contMDiff_toFun :=
    (contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas v)).comp_contMDiff
      contMDiff_subtypeVal fun x ↦ by simp
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (isSmoothEmbedding_stereographic'_symm v).contMDiff

/-- The diffeomorphism `TauCeti.stereographicDiffeomorph v` is stereographic projection from `v`. -/
@[simp]
theorem stereographicDiffeomorph_apply (v : sphere (0 : E) 1)
    (x : (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens (sphere (0 : E) 1))) :
    stereographicDiffeomorph v x = stereographic' n v x :=
  (rfl)

/-- The inverse of `TauCeti.stereographicDiffeomorph v` is inverse stereographic projection. -/
@[simp]
theorem coe_stereographicDiffeomorph_symm_apply (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ((stereographicDiffeomorph v).symm y : sphere (0 : E) 1) = (stereographic' n v).symm y :=
  (rfl)

/-- Stereographic projection from `v`, as a smooth diffeomorphism from the sphere minus `v` and `-v`
onto the punctured model space `ℝⁿ \ {0}`. -/
def stereographicPuncturedDiffeomorph (v : sphere (0 : E) 1) :
    sphereWithoutPoles v ≃ₘ⟮𝓡 n, 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      puncturedSpace (EuclideanSpace ℝ (Fin n)) where
  toFun x := ⟨stereographic' n v x, mem_puncturedSpace.mpr fun h ↦
    let hx := mem_sphereWithoutPoles.mp x.property
    hx.2 ((stereographic'_eq_zero_iff hx.1).mp h)⟩
  invFun y := ⟨(stereographic' n v).symm y, by
    have hv : (stereographic' n v).symm y ≠ v := by
      simpa using (stereographic' n v).map_target (x := y) (by simp)
    refine mem_sphereWithoutPoles.mpr ⟨hv, fun h ↦ mem_puncturedSpace.mp y.property ?_⟩
    have := (stereographic'_eq_zero_iff (n := n) hv).mpr h
    rwa [(stereographic' n v).right_inv (by simp)] at this⟩
  left_inv x := Subtype.ext ((stereographic' n v).left_inv
    (by simpa using (mem_sphereWithoutPoles.mp x.property).1))
  right_inv y := Subtype.ext ((stereographic' n v).right_inv (by simp))
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas v)).comp_contMDiff
      contMDiff_subtypeVal fun x ↦ by simpa using (mem_sphereWithoutPoles.mp x.property).1
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((isSmoothEmbedding_stereographic'_symm v).contMDiff.comp contMDiff_subtypeVal)

/-- The diffeomorphism `TauCeti.stereographicPuncturedDiffeomorph v` is stereographic projection
from `v`. -/
@[simp]
theorem coe_stereographicPuncturedDiffeomorph_apply (v : sphere (0 : E) 1)
    (x : sphereWithoutPoles v) :
    (stereographicPuncturedDiffeomorph (n := n) v x : EuclideanSpace ℝ (Fin n)) =
      stereographic' n v x :=
  (rfl)

/-- The inverse of `TauCeti.stereographicPuncturedDiffeomorph v` is inverse stereographic
projection. -/
@[simp]
theorem coe_stereographicPuncturedDiffeomorph_symm_apply (v : sphere (0 : E) 1)
    (y : puncturedSpace (EuclideanSpace ℝ (Fin n))) :
    ((stereographicPuncturedDiffeomorph v).symm y : sphere (0 : E) 1) =
      (stereographic' n v).symm y :=
  (rfl)

end TauCeti

/-! ### Smooth embeddings of spheres induced by linear isometries -/

namespace LinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
  [Fact (finrank ℝ F = m + 1)] (ι : F →ₗᵢ[ℝ] E)

/-- Stereographic projection commutes with a linear isometry `ι`: the projection from `ι v` of the
image of `x` is the image of the projection from `v` of `x`, read in the orthogonal complement
of `ι v` through `LinearIsometry.orthogonalComplementSingletonMap`. -/
theorem stereographic_unitSphereMap (v x : sphere (0 : F) 1) :
    stereographic (norm_eq_of_mem_sphere (ι.unitSphereMap v)) (ι.unitSphereMap x) =
      ι.orthogonalComplementSingletonMap (ι.coe_unitSphereMap_apply v).symm
        (stereographic (norm_eq_of_mem_sphere v) x) := by
  -- `ι` maps the line `ℝ ∙ v` onto the line `ℝ ∙ ι v`, so it commutes with the orthogonal
  -- projections onto the orthogonal complements of these lines.
  have key : (ℝ ∙ (ι v : E))ᗮ.starProjection (ι x) = ι ((ℝ ∙ (v : F))ᗮ.starProjection x) := by
    have h := ι.map_starProjection (ℝ ∙ (v : F)) x
    simp only [Submodule.map_span, Set.image_singleton, coe_toLinearMap] at h
    simp only [Submodule.starProjection_orthogonal_val, map_sub, h]
  apply Subtype.ext
  simp only [stereographic_apply, Submodule.coe_smul, Submodule.coe_orthogonalProjectionOnto_apply,
    coe_unitSphereMap_apply, coe_orthogonalComplementSingletonMap_apply, ι.inner_map_map, key,
    map_smul]

/-- The linear isometry of model Euclidean spaces through which the stereographic charts at `v`
and at `ι v` read the map `ι` of unit spheres: conjugate the restriction of `ι` to the orthogonal
complement of `v` by the orthonormal bases that `stereographic'` uses. -/
def stereographicModelMap (v : sphere (0 : F) 1) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere (ι.unitSphereMap v))).repr.toLinearIsometry.comp
    ((ι.orthogonalComplementSingletonMap (ι.coe_unitSphereMap_apply v).symm).comp
      (OrthonormalBasis.fromOrthogonalSpanSingleton m
        (ne_zero_of_mem_unit_sphere v)).repr.symm.toLinearIsometry)

/-- In the stereographic charts at `v` and at `ι v`, the map of unit spheres induced by `ι` reads
as the linear isometry `LinearIsometry.stereographicModelMap` of the model spaces. -/
theorem stereographic'_unitSphereMap (v x : sphere (0 : F) 1) :
    stereographic' n (ι.unitSphereMap v) (ι.unitSphereMap x) =
      ι.stereographicModelMap v (stereographic' m v x) := by
  simp only [stereographic', stereographicModelMap, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph, coe_comp,
    comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
    stereographic_unitSphereMap]

variable {k : ℕ∞ω}

/-- The restriction of a linear isometry to the unit spheres is an immersion at every point: in
the preferred stereographic charts it is a linear isometry of model spaces, hence the inclusion
of a factor of a product decomposition of the target model. -/
theorem isImmersionAt_unitSphereMap (x : sphere (0 : F) 1) :
    IsImmersionAt (𝓡 m) (𝓡 n) k ι.unitSphereMap x := by
  refine (IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    ι.continuous_unitSphereMap.continuousAt (ι.stereographicModelMap (-x)).prodOrthogonalRangeEquiv
    fun u _ ↦ ?_).isImmersionAt
  simp only [comp_apply, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq, TauCeti.chartAt_sphere, ← ι.unitSphereMap_neg,
    prodOrthogonalRangeEquiv_apply_zero]
  rw [ι.stereographic'_unitSphereMap (m := m), (stereographic' m (-x)).right_inv (by simp)]

/-- The restriction of a linear isometry to the unit spheres is a `C^k` immersion. -/
theorem isImmersion_unitSphereMap : IsImmersion (𝓡 m) (𝓡 n) k ι.unitSphereMap :=
  TauCeti.isImmersion_iff_forall_isImmersionAt.2 (ι.isImmersionAt_unitSphereMap)

/-- The restriction of a linear isometry to the unit spheres is a `C^k` smooth embedding. -/
theorem isSmoothEmbedding_unitSphereMap : IsSmoothEmbedding (𝓡 m) (𝓡 n) k ι.unitSphereMap :=
  ⟨ι.isImmersion_unitSphereMap, ι.isEmbedding_unitSphereMap⟩

/-- The differential of the map of unit spheres induced by a linear isometry `ι`, read in the
ambient spaces through the sphere inclusions, is `ι`. -/
-- Compute the ambient derivative before exposing its tangent-space identification.
@[simp↓]
theorem mvfderiv_coe_comp_unitSphereMap (x : sphere (0 : F) 1) (v : TangentSpace (𝓡 m) x) :
    mvfderiv (𝓡 m) (((↑) : sphere (0 : E) 1 → E) ∘ ι.unitSphereMap) x v =
      ι (mvfderiv (𝓡 m) ((↑) : sphere (0 : F) 1 → F) x v) := by
  have h : ((↑) : sphere (0 : E) 1 → E) ∘ ι.unitSphereMap =
      ι.toContinuousLinearMap ∘ ((↑) : sphere (0 : F) 1 → F) :=
    funext fun y ↦ by simp
  rw [h]
  exact ι.toContinuousLinearMap.mvfderiv_comp_apply
    ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero x) v

end LinearIsometry

/-! ### Smooth families of linear isometries acting on the sphere -/

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ∞ω} [IsManifold J k M]

/-- A family `R` of linear isometries depending smoothly on a real parameter acts smoothly on the
unit sphere: for smooth `t : M → ℝ` and `x : M → Sⁿ`, the map `p ↦ R (t p) (x p)` into the sphere
is smooth. -/
theorem contMDiff_unitSphereEquiv_apply {R : ℝ → E ≃ₗᵢ[ℝ] E}
    (hR : ContDiff ℝ k fun p : ℝ × E => R p.1 p.2) {t : M → ℝ} {x : M → sphere (0 : E) 1}
    (ht : ContMDiff J 𝓘(ℝ) k t) (hx : ContMDiff J (𝓡 n) k x) :
    ContMDiff J (𝓡 n) k fun p => (R (t p)).unitSphereEquiv (x p) := by
  have h : (fun p => (R (t p)).unitSphereEquiv (x p)) =
      Set.codRestrict (fun p => R (t p) (x p)) (sphere (0 : E) 1) fun p => by simp :=
    funext fun p => Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _)
  rw [h]
  exact (hR.contMDiff.comp (ht.prodMk_space (contMDiff_coe_sphere.comp hx))).codRestrict_sphere _

end TauCeti

/-! ### The circle acting on complex normed spaces -/

namespace Circle

attribute [local instance] finrank_real_complex_fact'

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

/-- The circle acts smoothly on every complex normed space by scalar multiplication. -/
instance instContMDiffSMul {n : ℕ∞ω} : ContMDiffSMul (𝓡 1) 𝓘(ℝ, V) n Circle V where
  contMDiff_smul := by
    have hsmul : ContDiff ℝ n fun p : ℂ × V ↦ p.1 • p.2 := contDiff_fst.smul contDiff_snd
    exact (hsmul.comp_contMDiff ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
      contMDiff_snd)).congr fun p ↦ Circle.smul_def p.1 p.2

/-- Each element of the circle acts smoothly on every complex normed space. -/
instance instContMDiffConstSMul {n : ℕ∞ω} : ContMDiffConstSMul 𝓘(ℝ, V) n Circle V :=
  ContMDiffSMul.contMDiffConstSMul (𝓡 1)

/-- The circle acts smoothly, by scalar multiplication, on the unit sphere of a complex normed
space whose norm comes from a real inner product. For `ℂⁿ⁺¹` this is the circle action on
`S²ⁿ⁺¹` whose orbit space is complex projective space. -/
instance instContMDiffSMulSphere {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] {d : ℕ} [Fact (finrank ℝ W = d + 1)] {n : ℕ∞ω} :
    ContMDiffSMul (𝓡 1) (𝓡 d) n Circle (sphere (0 : W) 1) where
  contMDiff_smul := by
    -- The action on the sphere is the restriction of the action on `W`.
    have hcoe (p : Circle × sphere (0 : W) 1) :
        ((p.1 • p.2 : sphere (0 : W) 1) : W) = p.1 • (p.2 : W) :=
      (coe_smul_sphere p.1 p.2).trans (smul_def p.1 (p.2 : W)).symm
    refine (((contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, W))).comp
      (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere
      fun p ↦ ?_).congr fun p ↦ Subtype.ext (hcoe p)
    simp only [comp_apply, ← hcoe p]
    exact (p.1 • p.2).property

end Circle

/-! ### The derivative of the circle exponential -/

namespace TauCeti

/-- The standard loop `t ↦ exp (2π i t)` of the circle is smooth. -/
theorem contMDiff_circleExp_two_pi_mul :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ ↦ Circle.exp (2 * Real.pi * t) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

attribute [local instance] finrank_real_complex_fact'

/-- The derivative of `Circle.exp : ℝ → S¹` is injective at every point. -/
theorem injective_mfderiv_circleExp (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  -- Composed with the inclusion `S¹ → ℂ`, it is the derivative `i exp (t i) ≠ 0` of `exp (t i)`.
  have he0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t ≠ 0 := by
    intro h0
    have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t) :=
      (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp t hcoe
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
    rw [h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hcomp
    have h1 := congrArg (fun L => L (1 : ℝ)) hcomp
    -- `fromTangentSpace` identifies the tangent spaces of `ℝ` and `ℂ` with `ℝ` and `ℂ` by the
    -- identity map, and has no simp lemmas, so `change` unfolds it.
    change fderiv ℝ (fun s : ℝ => ((Circle.exp s : Circle) : ℂ)) t 1 = 0 at h1
    rw [(hasDerivAt_coe_circleExp t).hasFDerivAt.fderiv] at h1
    simp at h1
  set e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hne : e 1 ≠ 0 := fun h0 => he0 (ContinuousLinearMap.ext_ring (by rw [h0]; rfl))
  refine (injective_iff_map_eq_zero e).mpr fun s hs => ?_
  have hs' : s • e 1 = 0 := by rw [← map_smul, smul_eq_mul, mul_one]; exact hs
  exact (smul_eq_zero.mp hs').resolve_right hne

/-- The derivative of `Circle.exp : ℝ → S¹` is surjective at every point, both spaces being
one-dimensional. -/
theorem surjective_mfderiv_circleExp (t : ℝ) :
    Surjective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := ℝ)
    (V₂ := EuclideanSpace ℝ (Fin 1)) (by simp)).mp (injective_mfderiv_circleExp t)

/-- **The generator of the circle exponential.** Read in `ℂ`, the velocity of `Circle.exp` at `0`,
the generator of the rotations `t ↦ exp (t i)`, is `i`. -/
theorem mvfderiv_coe_mfderiv_circleExp :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) =
      Complex.I := by
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hcomp := mvfderiv_comp_apply_of_eq (g := fun z : Circle ↦ (z : ℂ))
    (f := Circle.exp) 0 hcoe
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) Circle.exp_zero (1 : ℝ)
  -- The coercion `Circle → ℂ` is `Subtype.val` through the definition `Circle`, which blocks
  -- rewriting inside `hcomp`; the composite is read off by transitivity instead.
  refine hcomp.symm.trans ((mvfderiv_eq_fderiv_apply
    (fun s : ℝ ↦ ((Circle.exp s : Circle) : ℂ)) 0 (1 : ℝ)).trans ?_)
  rw [(hasDerivAt_coe_circleExp 0).hasFDerivAt.fderiv]
  refine (ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans ?_
  simp

/-- The argument is smooth on the circle away from `-1`. -/
theorem contMDiffAt_circle_arg {n : WithTop ℕ∞} {z : Circle} (hz : |Complex.arg z| < Real.pi) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) n (fun w : Circle => Complex.arg w) z := by
  have hslit : (z : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨fun h => by simp [h, abs_of_pos Real.pi_pos] at hz,
      Circle.coe_ne_zero z⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
  exact (Complex.contDiffAt_arg hslit).contMDiffAt.comp z hc.contMDiffAt

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `Circle.exp : ℝ → S¹` is a `C^n` local diffeomorphism at every point, for every regularity `n`
(for `n = 0` this says that it is a local homeomorphism). -/
theorem isLocalDiffeomorphAt_circleExp {n : WithTop ℕ∞} (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) n Circle.exp t :=
  (isLocalDiffeomorphAt_of_injective_mfderiv (n := max 1 n)
    (contMDiff_circleExp (m := max 1 n)).contMDiffOn isOpen_univ (Set.mem_univ t)
    BoundarylessManifold.isInteriorPoint (le_max_left _ _) (injective_mfderiv_circleExp t)
    (by simp)).of_le (le_max_right _ _)

/-- The covering `t ↦ e^{2πit}` of the circle by the real line is a `C^n` local diffeomorphism,
for every regularity `n`: it is `Circle.exp` after the linear isomorphism `t ↦ 2πt` of `ℝ`. -/
theorem isLocalDiffeomorph_circleExp_two_pi_mul {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) n fun t : ℝ ↦ Circle.exp (2 * Real.pi * t) := by
  let L : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi) (by positivity)).toContinuousLinearEquiv
  have hL : ⇑(L.toContDiffDiffeomorph n) = fun t ↦ 2 * Real.pi * t := by
    ext; simp [L]
  intro t
  have h := IsLocalDiffeomorphAt.comp (hf := (L.toContDiffDiffeomorph n).isLocalDiffeomorph t)
    (hg := isLocalDiffeomorphAt_circleExp (L.toContDiffDiffeomorph n t))
  rwa [hL, Function.comp_def] at h

/-- The chain rule for a map `f` of the circle read along `Circle.exp`: the derivative of
`s ↦ f (exp (s i))` at `t`, as a map out of `ℝ`, is the derivative of `f` at `exp (t i)` after that
of `Circle.exp` at `t`. -/
theorem toSpanSingleton_deriv_comp_circleExp {f : Circle → V} {t : ℝ} :
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (f ∘ Circle.exp) t) =
      (mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t) : EuclideanSpace ℝ (Fin 1) →L[ℝ] V).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  rw [toSpanSingleton_deriv]
  exact (mfderiv_eq_fderiv (f := f ∘ Circle.exp) (x := t)).symm.trans
    ((isLocalDiffeomorphAt_circleExp (n := 1) t).mfderiv_comp one_ne_zero f)

/-- The chain rule for a map `f` of the circle into a manifold, read along `Circle.exp` in a chart
`φ` of the maximal atlas at `f (exp (t i))`: the derivative of `s ↦ φ (f (exp (s i)))` at `t`, as a
map out of `ℝ`, is the derivative of `Circle.exp` at `t`, followed by those of `f` and of `φ`. -/
theorem toSpanSingleton_deriv_chart_comp_circleExp {M : Type*} [TopologicalSpace M]
    [ChartedSpace V M] {n : WithTop ℕ∞} (hn : n ≠ 0) {f : Circle → M} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t)) {φ : OpenPartialHomeomorph M V}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) n M) (hft : f (Circle.exp t) ∈ φ.source) :
    ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s => φ (f (Circle.exp s))) t) =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ (f (Circle.exp t))).comp
        ((mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)) := by
  have hφd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ (f (Circle.exp t)) :=
    (contMDiffAt_of_mem_maximalAtlas hφ hft).mdifferentiableAt hn
  have h := toSpanSingleton_deriv_comp_circleExp (f := φ ∘ f) (t := t)
  rw [mfderiv_comp _ hφd hf] at h
  exact h

section ChartAlongCircleExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {n : WithTop ℕ∞}

/-- A `Cⁿ` map of the circle, read in a chart `φ` of the maximal atlas along `Circle.exp` on an arc
mapped into `φ.source`, is `Cⁿ`. -/
theorem contDiffOn_chart_comp_circleExp {f : Circle → M} {r : ℝ} {φ : OpenPartialHomeomorph M E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) n f)
    (hfφ : ∀ t, |t| < r → f (Circle.exp t) ∈ φ.source) :
    ContDiffOn ℝ n (fun t => φ (f (Circle.exp t))) (Ioo (-r) r) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp
    (hf.comp contMDiff_circleExp).contMDiffOn fun t ht => hfφ t (abs_lt.2 ht))

/-- If two maps `K` and `L` of the circle, differentiable at `Circle.exp t`, agree to first order
there, then read in a chart `φ` of the maximal atlas around `K (Circle.exp t)` along `Circle.exp`
they have the same velocity at `t`. -/
theorem deriv_chart_comp_circleExp_eq (hn : n ≠ 0) {K L : Circle → M} {t : ℝ}
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hK₀ : K (Circle.exp t) ∈ φ.source) (hK : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) K (Circle.exp t))
    (hL : MDifferentiableAt (𝓡 1) 𝓘(ℝ, E) L (Circle.exp t))
    (h₀ : K (Circle.exp t) = L (Circle.exp t))
    (h₁ : mfderiv (𝓡 1) 𝓘(ℝ, E) K (Circle.exp t) = mfderiv (𝓡 1) 𝓘(ℝ, E) L (Circle.exp t)) :
    deriv (fun s => φ (K (Circle.exp s))) t = deriv (fun s => φ (L (Circle.exp s))) t := by
  have hvK := toSpanSingleton_deriv_chart_comp_circleExp hn hK hφ hK₀
  have hvL := toSpanSingleton_deriv_chart_comp_circleExp hn hL hφ (h₀ ▸ hK₀)
  rw [← h₁, ← h₀] at hvL
  simpa using congrArg (fun T => T 1) (hvK.trans hvL.symm)

/-- A map of the circle which is an immersion at `Circle.exp t`, read in a chart `φ` of the maximal
atlas around its value there along `Circle.exp`, has nonzero velocity at `t`. -/
theorem deriv_chart_comp_circleExp_ne_zero (hn : n ≠ 0) {f : Circle → M} {t : ℝ}
    {φ : OpenPartialHomeomorph M E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hft : f (Circle.exp t) ∈ φ.source) (hf : IsImmersionAt (𝓡 1) 𝓘(ℝ, E) n f (Circle.exp t)) :
    deriv (fun s => φ (f (Circle.exp s))) t ≠ 0 := fun h0 => by
  have hv := toSpanSingleton_deriv_chart_comp_circleExp hn
    (hf.contMDiffAt.mdifferentiableAt hn) hφ hft
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (f (Circle.exp t))
      (mfderiv (𝓡 1) 𝓘(ℝ, E) f (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ))) =
        0 := by
    have h := (congrArg (fun T => T 1) hv).symm
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
    exact h.trans h0
  have hφi := (φ.isLocalDiffeomorphAt_of_mem_maximalAtlas hφ hft).isDiffImmersionAt
    hn |>.mfderiv_injective
  have hfi := hf.mfderiv_injective hn
  exact one_ne_zero (α := ℝ) (injective_mfderiv_circleExp t
    ((hfi ((hφi (h1.trans (map_zero _).symm)).trans (map_zero _).symm)).trans
      (map_zero _).symm))

end ChartAlongCircleExp

/-- For a map `f` of the circle whose derivative is injective at `exp (t i)`, the derivative of
`s ↦ f (exp (s i))` at `t` is nonzero and spans the range of the derivative of `f` there. -/
theorem deriv_comp_circleExp_ne_zero_and_range_mfderiv {f : Circle → V} {t : ℝ}
    (hinj : Injective (mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t))) :
    deriv (f ∘ Circle.exp) t ≠ 0 ∧
      (mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t) : EuclideanSpace ℝ (Fin 1) →L[ℝ] V).range =
        ℝ ∙ deriv (f ∘ Circle.exp) t := by
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] V := mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t)
  set e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have he_inj : Injective e := injective_mfderiv_circleExp t
  have he_surj : Surjective e := surjective_mfderiv_circleExp t
  have hD_inj : Injective D := hinj
  have hD : ContinuousLinearMap.toSpanSingleton ℝ (deriv (f ∘ Circle.exp) t) = D.comp e :=
    toSpanSingleton_deriv_comp_circleExp
  have hDe : D (e 1) = deriv (f ∘ Circle.exp) t := by
    simpa using (congrArg (fun L => L 1) hD).symm
  refine ⟨fun h0 => one_ne_zero (he_inj (hD_inj (by rw [hDe, h0, map_zero, map_zero]))), ?_⟩
  rw [← LinearMap.range_toSpanSingleton]
  have := congrArg (fun L : ℝ →L[ℝ] V => (L : ℝ →ₗ[ℝ] V).range) hD
  simp only [ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr he_surj)] at this
  exact this.symm

/-- **The velocity along `Circle.exp` determines the derivative**, for maps of the circle into a
real normed space. -/
theorem mfderiv_eq_of_deriv_comp_circleExp_eq {f g : Circle → V} {t : ℝ}
    (h : deriv (f ∘ Circle.exp) t = deriv (g ∘ Circle.exp) t) :
    mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t) = mfderiv (𝓡 1) 𝓘(ℝ, V) g (Circle.exp t) := by
  have hD := (toSpanSingleton_deriv_comp_circleExp (f := f) (t := t)).symm.trans
    (h ▸ toSpanSingleton_deriv_comp_circleExp (f := g) (t := t))
  refine ContinuousLinearMap.ext fun τ => ?_
  obtain ⟨s, rfl⟩ := surjective_mfderiv_circleExp t τ
  exact congrArg (fun L : ℝ →L[ℝ] V => L s) hD

/-- A map `f` of the circle has injective derivative at `exp (t i)` as soon
as the curve `s ↦ f (exp (s i))` has nonzero derivative at `t`. -/
theorem injective_mfderiv_of_deriv_comp_circleExp_ne_zero {f : Circle → V} {t : ℝ}
    (ht : deriv (f ∘ Circle.exp) t ≠ 0) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t)) := by
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] V := mfderiv (𝓡 1) 𝓘(ℝ, V) f (Circle.exp t)
  set e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hD : ContinuousLinearMap.toSpanSingleton ℝ (deriv (f ∘ Circle.exp) t) = D.comp e :=
    toSpanSingleton_deriv_comp_circleExp
  refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
  -- Every tangent vector at `exp (t i)` is `e s` for some `s : ℝ`, and the chain rule sends it to
  -- `s` times the derivative of the curve.
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, e s = v := surjective_mfderiv_circleExp t v
  have hs : s • deriv (f ∘ Circle.exp) t = 0 := by
    simpa [hv] using congrArg (fun L : ℝ →L[ℝ] V => L s) hD
  rw [(smul_eq_zero.mp hs).resolve_right ht, map_zero]

/-! ### Loops in a sphere read along `Circle.exp` -/

section SphereLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {f g : Circle → sphere (0 : E) 1} {t : ℝ}

/-- The chain rule for a loop `f` in a sphere read along `Circle.exp` and in the ambient space:
`s` times the derivative of `r ↦ f (exp (r i))` at `t` is the derivative of `f` at `exp (t i)`
applied to the derivative of `Circle.exp` at `t` in the direction `s`, read in the ambient space
through the inclusion of the sphere. -/
theorem smul_deriv_coe_comp_circleExp
    (hf : MDifferentiableAt (𝓡 1) (𝓡 n) f (Circle.exp t)) (s : ℝ) :
    s • deriv (fun r => (f (Circle.exp r) : E)) t =
      mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (f (Circle.exp t))
        (mfderiv (𝓡 1) (𝓡 n) f (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t s)) := by
  have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (f (Circle.exp t)) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have h := DFunLike.congr_fun (toSpanSingleton_deriv_comp_circleExp
    (f := ((↑) : sphere (0 : E) 1 → E) ∘ f) (t := t)) s
  rw [ContinuousLinearMap.toSpanSingleton_apply] at h
  refine h.trans ?_
  rw [← mvfderiv_comp_apply _ hc hf, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- Both sides apply the derivative of `(↑) ∘ f` to the same tangent vector.
  rfl

/-- The velocity of a loop in a sphere, read along `Circle.exp` in the ambient space, is tangent to
the sphere: it is orthogonal to the point of the loop. -/
theorem inner_deriv_coe_comp_circleExp_eq_zero :
    ⟪(f (Circle.exp t) : E), deriv (fun s => (f (Circle.exp s) : E)) t⟫_ℝ = 0 := by
  have hext : IsLocalExtr (fun s => ‖(f (Circle.exp s) : E)‖) t :=
    isLocalExtr_const.congr (.of_forall fun s => (norm_eq_of_mem_sphere (f (Circle.exp s))).symm)
  simpa [fderiv_apply_one_eq_deriv] using hext.inner_fderiv_eq_zero 1

/-- A loop in a sphere with injective derivative at `exp (t i)`, read along `Circle.exp` in the
ambient space, has nonzero velocity at `t`. -/
theorem deriv_coe_comp_circleExp_ne_zero
    (hinj : Injective (mfderiv (𝓡 1) (𝓡 n) f (Circle.exp t))) :
    deriv (fun s => (f (Circle.exp s) : E)) t ≠ 0 := by
  intro h0
  have hf : MDifferentiableAt (𝓡 1) (𝓡 n) f (Circle.exp t) :=
    mdifferentiableAt_of_mfderiv_injective hinj
  have h := smul_deriv_coe_comp_circleExp hf 1
  rw [h0, smul_zero] at h
  -- The derivatives of the inclusion, of `f` and of `Circle.exp` are injective, so the
  -- composite cannot kill `1`.
  have h₁ := injective_mvfderiv_subtypeVal_sphere _ (h.symm.trans (map_zero _).symm)
  have h₂ := hinj (h₁.trans (map_zero _).symm)
  have h₃ : (1 : ℝ) = 0 := injective_mfderiv_circleExp t (h₂.trans (map_zero _).symm)
  exact one_ne_zero h₃

/-- **The velocity along `Circle.exp` determines the derivative.** Two loops in a sphere which take
the same value at `exp (t i)`, and whose velocities at `t` read along `Circle.exp` in the ambient
space agree, have the same derivative at `exp (t i)`. -/
theorem mfderiv_eq_of_deriv_coe_comp_circleExp_eq
    (hf : MDifferentiableAt (𝓡 1) (𝓡 n) f (Circle.exp t))
    (hg : MDifferentiableAt (𝓡 1) (𝓡 n) g (Circle.exp t))
    (h₀ : f (Circle.exp t) = g (Circle.exp t))
    (h₁ : deriv (fun s => (f (Circle.exp s) : E)) t = deriv (fun s => (g (Circle.exp s) : E)) t) :
    mfderiv (𝓡 1) (𝓡 n) f (Circle.exp t) = mfderiv (𝓡 1) (𝓡 n) g (Circle.exp t) := by
  -- Every tangent vector at `exp (t i)` is the derivative of `Circle.exp` at `t` in some
  -- direction `s`.
  refine ContinuousLinearMap.ext fun τ => ?_
  obtain ⟨s, rfl⟩ : ∃ s : ℝ,
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) s = τ :=
    surjective_mfderiv_circleExp t τ
  have h := (smul_deriv_coe_comp_circleExp hf s).symm.trans
    ((congrArg (s • ·) h₁).trans (smul_deriv_coe_comp_circleExp hg s))
  rw [← h₀] at h
  exact injective_mvfderiv_subtypeVal_sphere _ h

/-- **The derivative determines the velocity along `Circle.exp`.** Two loops in a sphere which take
the same value and have the same derivative at `exp (t i)` have the same velocity at `t`, read along
`Circle.exp` in the ambient space. This is the converse of
`TauCeti.mfderiv_eq_of_deriv_coe_comp_circleExp_eq`. -/
theorem deriv_coe_comp_circleExp_eq_of_mfderiv_eq
    (hf : MDifferentiableAt (𝓡 1) (𝓡 n) f (Circle.exp t))
    (hg : MDifferentiableAt (𝓡 1) (𝓡 n) g (Circle.exp t))
    (h₀ : f (Circle.exp t) = g (Circle.exp t))
    (h₁ : mfderiv (𝓡 1) (𝓡 n) f (Circle.exp t) = mfderiv (𝓡 1) (𝓡 n) g (Circle.exp t)) :
    deriv (fun s => (f (Circle.exp s) : E)) t = deriv (fun s => (g (Circle.exp s) : E)) t := by
  have e₁ := smul_deriv_coe_comp_circleExp hf 1
  have e₂ := smul_deriv_coe_comp_circleExp hg 1
  rw [one_smul] at e₁ e₂
  rw [e₁, e₂]
  congr 1
  · rw [h₀]
  · exact DFunLike.congr_fun h₁ _

end SphereLoop

/-! ### Maps of the cylinder over the circle, read along `Circle.exp` -/

section CircleCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **The first order of a map of the cylinder along a line.** Two maps `f` and `g` of the
cylinder `S¹ × ℝ` into `Sⁿ × ℝ`, differentiable at `(exp (θ i), t)`, which agree on the whole line
`{exp (θ i)} × ℝ`, and whose slices `θ' ↦ f (exp (θ' i), t)` and `θ' ↦ g (exp (θ' i), t)` have the
same velocity at `θ` in `E × ℝ`, have the same derivative at `(exp (θ i), t)`. -/
theorem mfderiv_eq_of_deriv_comp_circleExp_eq_prod {f g : Circle × ℝ → sphere (0 : E) 1 × ℝ}
    {θ t : ℝ} (hf : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) f (Circle.exp θ, t))
    (hg : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) g (Circle.exp θ, t))
    (hline : ∀ s, f (Circle.exp θ, s) = g (Circle.exp θ, s))
    (h₁ : deriv (fun θ' => ((f (Circle.exp θ', t)).1 : E)) θ =
      deriv (fun θ' => ((g (Circle.exp θ', t)).1 : E)) θ)
    (h₂ : deriv (fun θ' => (f (Circle.exp θ', t)).2) θ =
      deriv (fun θ' => (g (Circle.exp θ', t)).2) θ) :
    mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) f (Circle.exp θ, t) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) g (Circle.exp θ, t) := by
  have hslice {k : Circle × ℝ → sphere (0 : E) 1 × ℝ}
      (hk : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) k (Circle.exp θ, t)) :
      MDifferentiableAt (𝓡 1) ((𝓡 n).prod 𝓘(ℝ)) (fun z => k (z, t)) (Circle.exp θ) :=
    hk.comp (Circle.exp θ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hf₁ := hslice hf
  have hg₁ := hslice hg
  rw [mfderiv_prod_eq_add_comp hf, mfderiv_prod_eq_add_comp hg]
  congr 2
  · -- The slices at time `t` agree to first order: compare their two components.
    change mfderiv (𝓡 1) ((𝓡 n).prod 𝓘(ℝ)) (fun z => ((f (z, t)).1, (f (z, t)).2)) _ =
      mfderiv (𝓡 1) ((𝓡 n).prod 𝓘(ℝ)) (fun z => ((g (z, t)).1, (g (z, t)).2)) _
    rw [mfderiv_prodMk hf₁.fst hf₁.snd, mfderiv_prodMk hg₁.fst hg₁.snd]
    congr 1
    · exact mfderiv_eq_of_deriv_coe_comp_circleExp_eq hf₁.fst hg₁.fst
        (congrArg Prod.fst (hline t)) h₁
    · exact mfderiv_eq_of_deriv_comp_circleExp_eq h₂
  · -- On the line `{exp (θ i)} × ℝ` the two maps agree.
    rw [show (fun z : ℝ => f (Circle.exp θ, z)) = fun z => g (Circle.exp θ, z) from funext hline]

/-- A map `Γ` of the cylinder `S¹ × ℝ` into `Sⁿ × ℝ` which is the line `s ↦ (y, s)` over
`exp (θ i)`, and has injective derivative at `(exp (θ i), t)`, has a slice
`θ' ↦ Γ (exp (θ' i), t)` whose sphere component has nonzero velocity at `θ`. Otherwise the
derivative of `Γ` would kill a vector `(u, -c)`, with `u` tangent to the circle and `c` the time
component of the slice velocity. -/
theorem deriv_coe_fst_comp_circleExp_ne_zero {Γ : Circle × ℝ → sphere (0 : E) 1 × ℝ}
    {θ t : ℝ} {y : sphere (0 : E) 1}
    (hinj : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) Γ (Circle.exp θ, t)))
    (hline : ∀ s, Γ (Circle.exp θ, s) = (y, s)) :
    deriv (fun θ' => ((Γ (Circle.exp θ', t)).1 : E)) θ ≠ 0 := by
  intro h0
  have hΓ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) Γ (Circle.exp θ, t) :=
    mdifferentiableAt_of_mfderiv_injective hinj
  set u : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ (1 : ℝ)
  have hu : u ≠ 0 := fun h =>
    one_ne_zero (show (1 : ℝ) = 0 from injective_mfderiv_circleExp θ (h.trans (map_zero _).symm))
  have hΓ₁ : MDifferentiableAt (𝓡 1) ((𝓡 n).prod 𝓘(ℝ)) (fun z => Γ (z, t)) (Circle.exp θ) :=
    hΓ.comp (Circle.exp θ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  -- The sphere component of the slice has zero derivative in the direction `u`.
  have h₁ : mfderiv (𝓡 1) (𝓡 n) (fun z => (Γ (z, t)).1) (Circle.exp θ) u = 0 := by
    have h := smul_deriv_coe_comp_circleExp hΓ₁.fst 1
    rw [h0, smul_zero] at h
    exact injective_mvfderiv_subtypeVal_sphere _ (h.symm.trans (map_zero _).symm)
  set c : ℝ := mfderiv (𝓡 1) 𝓘(ℝ) (fun z => (Γ (z, t)).2) (Circle.exp θ) u
  set w : TangentSpace ((𝓡 1).prod 𝓘(ℝ)) (Circle.exp θ, t) := (u, -c)
  -- The two components of the derivative of `Γ` in the direction `w` vanish.
  have ha : mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 n) (fun q => (Γ q).1) (Circle.exp θ, t) w = 0 := by
    rw [mfderiv_prod_eq_add_apply hΓ.fst]
    have hs : (fun s : ℝ => (Γ (Circle.exp θ, s)).1) = fun _ => y :=
      funext fun s => by rw [hline]
    rw [hs, mfderiv_const]
    exact (add_zero _).trans h₁
  have hb : mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) (fun q => (Γ q).2) (Circle.exp θ, t) w = 0 := by
    rw [mfderiv_prod_eq_add_apply hΓ.snd]
    have hs : (fun s : ℝ => (Γ (Circle.exp θ, s)).2) = fun s => s :=
      funext fun s => by rw [hline]
    have hid : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => (Γ (Circle.exp θ, s)).2) t =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [hs]
      exact mfderiv_id
    rw [hid]
    exact add_neg_cancel c
  have hkey : mfderiv ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) Γ (Circle.exp θ, t) w = 0 := by
    have hdecomp := mfderiv_prodMk hΓ.fst hΓ.snd
    rw [hdecomp]
    exact Prod.ext ha hb
  exact hu (congrArg Prod.fst (hinj (hkey.trans (map_zero _).symm)) :)

/-- A smooth real function on the circle, of absolute value at most `δ`, which vanishes at
`exp (θ₀ i)` and has velocity `1` there along `Circle.exp`: `κ arctan (sin (θ - θ₀) / κ)` with
`κ = δ / 2`. -/
theorem exists_contMDiff_circle_hasDerivAt (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h ∧ h (Circle.exp θ₀) = 0 ∧
      HasDerivAt (fun θ => h (Circle.exp θ)) 1 θ₀ ∧ ∀ z, |h z| ≤ δ := by
  set κ := δ / 2
  have hκ : 0 < κ := half_pos hδ
  set g : ℂ → ℝ := fun w => κ * Real.arctan (w.im / κ)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul (Real.contDiff_arctan.comp (Complex.imCLM.contDiff.div_const κ))
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (((Circle.exp θ₀)⁻¹ * z : Circle) : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_mul_left
  have he (θ : ℝ) : g (((Circle.exp θ₀)⁻¹ * Circle.exp θ : Circle) : ℂ) =
      κ * Real.arctan (Real.sin (θ - θ₀) / κ) := by
    simp only [g, inv_mul_eq_div, ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun z => g (((Circle.exp θ₀)⁻¹ * z : Circle) : ℂ), hg.contMDiff.comp hc, ?_, ?_,
    fun z => ?_⟩
  · simp [g]
  · have hs : HasDerivAt (fun θ => Real.sin (θ - θ₀) / κ) (Real.cos (θ₀ - θ₀) * 1 / κ) θ₀ :=
      ((Real.hasDerivAt_sin _).comp θ₀ ((hasDerivAt_id θ₀).sub_const θ₀)).div_const κ
    have hd : HasDerivAt (fun θ => κ * Real.arctan (Real.sin (θ - θ₀) / κ)) 1 θ₀ := by
      convert ((Real.hasDerivAt_arctan _).comp θ₀ hs).const_mul κ using 1
      · rfl
      · rw [sub_self, Real.sin_zero, Real.cos_zero]
        field_simp
        ring
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)
  · set x := (((Circle.exp θ₀)⁻¹ * z : Circle) : ℂ).im / κ
    have hx : |Real.arctan x| ≤ 2 := (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x,
      Real.arctan_lt_pi_div_two x⟩).le.trans (by linarith [Real.pi_le_four])
    calc |g (((Circle.exp θ₀)⁻¹ * z : Circle) : ℂ)| = κ * |Real.arctan x| := by
          simp only [g, abs_mul, abs_of_pos hκ, x]
      _ ≤ κ * 2 := mul_le_mul_of_nonneg_left hx hκ.le
      _ = δ := by simp only [κ]; ring

end CircleCylinder

/-! ### Points omitted by differentiable loops -/

/-- A differentiable path `ℝ → Sⁿ` in a sphere of dimension at least two omits a point.
No immersion or injectivity assumption is needed. -/
theorem exists_notMem_range_real_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 ≤ n)
    {f : ℝ → sphere (0 : E) 1} (hf : MDifferentiable 𝓘(ℝ) (𝓡 n) f) :
    ∃ p : sphere (0 : E) 1, p ∉ range f := by
  -- The cone over the path is the image of a differentiable map from a plane.
  have hγ : Differentiable ℝ (fun t => (f t : E)) :=
    mdifferentiable_iff_differentiable.mp <|
      ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero).comp hf
  let F : ℝ × ℝ → E := fun q => q.1 • (f q.2 : E)
  have hF : Differentiable ℝ F := differentiable_fst.smul (hγ.comp differentiable_snd)
  obtain ⟨a, ha⟩ := (hF.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_self, (Fact.out : finrank ℝ E = n + 1)]
    omega)).nonempty
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨(0, 0), by simp [F]⟩
  have hnorm : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm ha0
  refine ⟨⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
  rintro ⟨t, ht⟩
  refine ha ⟨(‖a‖, t), ?_⟩
  simp only [F, ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]

/-- A differentiable loop in a sphere of dimension at least two omits a point.
No immersion or injectivity assumption is needed. -/
theorem exists_notMem_range_circle_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : 2 ≤ n)
    {f : Circle → sphere (0 : E) 1} (hf : MDifferentiable (𝓡 1) (𝓡 n) f) :
    ∃ p : sphere (0 : E) 1, p ∉ range f := by
  obtain ⟨p, hp⟩ := exists_notMem_range_real_sphere hn
    (hf.comp ((contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero))
  rw [range_comp, Circle.exp_surjective.range_eq, image_univ] at hp
  exact ⟨p, hp⟩

/-! ### The unit sphere in the punctured space -/

section Punctured

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ∞ω}

/-- The radial projection `x ↦ x / ‖x‖` is smooth on the punctured space `E \ {0}`, an open subset
of `E`. -/
theorem contMDiff_normalize_compl_zero :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) m
      (fun x : puncturedSpace E ↦ NormedSpace.normalize (x : E)) := by
  simp only [NormedSpace.normalize]
  intro x
  have hx := mem_puncturedSpace.mp x.property
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt).smul contMDiff_subtypeVal.contMDiffAt

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The inclusion of the unit sphere of `E` into the punctured space `E \ {0}`, an open subset of
`E`, is smooth. -/
theorem contMDiff_coe_sphere_compl_zero :
    ContMDiff (𝓡 n) 𝓘(ℝ, E) m (fun x : sphere (0 : E) 1 ↦
      (⟨x, mem_puncturedSpace.mpr (ne_zero_of_mem_unit_sphere x)⟩ : puncturedSpace E)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  exact contMDiff_coe_sphere

/-- The radial projection `x ↦ x / ‖x‖` of the punctured space `E \ {0}`, an open subset of `E`,
onto the unit sphere is smooth. -/
theorem contMDiff_normalize_sphere :
    ContMDiff 𝓘(ℝ, E) (𝓡 n) m (fun x : puncturedSpace E ↦
      (⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.2
        (NormedSpace.norm_normalize_eq_one_iff.2 (mem_puncturedSpace.mp x.property))⟩ :
          sphere (0 : E) 1)) :=
  contMDiff_normalize_compl_zero.codRestrict_sphere _

/-- The direction map `sphereDirection e`, which is `x ↦ x / ‖x‖` away from the origin, is smooth
at every nonzero vector. -/
theorem contMDiffAt_sphereDirection (e : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 n) m (sphereDirection e) x := by
  have hxU : x ∈ puncturedSpace E := mem_puncturedSpace.mpr hx
  have hcomp : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) m (fun y : puncturedSpace E ↦ sphereDirection e y)
      ⟨x, hxU⟩ :=
    (contMDiff_normalize_sphere ⟨x, hxU⟩).congr_of_eventuallyEq <| .of_forall fun y ↦
      Subtype.ext (coe_sphereDirection_of_ne_zero e (mem_puncturedSpace.mp y.property))
  exact contMDiffAt_subtype_iff.mp hcomp

/-- A direction killed by the manifold derivative of `sphereDirection e` at `x` is killed by the
derivative of `v ↦ v / ‖v‖` at `x`. -/
theorem fderiv_normalize_apply_eq_zero_of_mfderiv_sphereDirection (e : sphere (0 : E) 1)
    {x h : E} (hh : mfderiv 𝓘(ℝ, E) (𝓡 n) (sphereDirection e) x h = 0) :
    fderiv ℝ NormedSpace.normalize x h = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have heq : ((↑) : sphere (0 : E) 1 → E) ∘ sphereDirection e =ᶠ[nhds x] NormedSpace.normalize :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun v hv ↦ coe_sphereDirection_of_ne_zero e hv
  have h1 := mfderiv_apply_mfderiv_of_eventuallyEq_comp heq
    ((contMDiff_coe_sphere (m := 1) (n := n)).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_sphereDirection (m := 1) e hx).mdifferentiableAt one_ne_zero) h
  have hN : HasFDerivAt NormedSpace.normalize (fderiv ℝ NormedSpace.normalize x) x :=
    ((NormedSpace.contDiffAt_normalize (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt
  rw [hh, map_zero, hN.hasMFDerivAt.mfderiv] at h1
  exact h1.symm

/-- Away from the origin, `sphereExtend f` inherits `C^m` regularity from `f` at `x / ‖x‖`. -/
theorem contDiffAt_sphereExtend {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : sphere (0 : E) 1 → G} {x : E} (hx : x ≠ 0)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, G) m f
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩) :
    ContDiffAt ℝ m (sphereExtend f) x := by
  let xU : puncturedSpace E := ⟨x, mem_puncturedSpace.mpr hx⟩
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, G) m
      (sphereExtend f ∘ (Subtype.val : puncturedSpace E → E)) xU := by
    refine (hf.comp xU (contMDiff_normalize_sphere xU)).congr_of_eventuallyEq ?_
    exact .of_forall fun y ↦ sphereExtend_of_ne_zero f (mem_puncturedSpace.mp y.property)
  exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hcomp)

/-- Away from the origin, the cone `sphereCone f` over a map `f` on the sphere inherits `C^m`
regularity from `f` at `x / ‖x‖`. -/
theorem contDiffAt_sphereCone {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : sphere (0 : E) 1 → G} {x : E} (hx : x ≠ 0)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, G) m f
      ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx)⟩) :
    ContDiffAt ℝ m (sphereCone f) x :=
  ((contDiffAt_norm ℝ hx).smul (contDiffAt_sphereExtend hx hf)).congr_of_eventuallyEq
    (.of_forall fun z ↦ sphereCone_eq_norm_smul_sphereExtend f z)

/-- **The mean value theorem on short chords of the sphere.** If the derivative of the
`0`-homogeneous extension of a `C^m` map `g` on the sphere, `1 ≤ m`, is bounded by `c` on the
closed annulus `1 / 2 ≤ ‖y‖ ≤ 1`, then `‖g p - g q‖ ≤ c ‖p - q‖` whenever `‖p - q‖ ≤ 1`: the
chord from `q` to `p` stays in the annulus (`TauCeti.norm_mem_Icc_of_mem_segment`). -/
theorem norm_sub_le_of_norm_fderiv_sphereExtend_le (hm : 1 ≤ m) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : sphere (0 : E) 1 → G} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, G) m g) {c : ℝ}
    (hc : ∀ y : E, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 1 → ‖fderiv ℝ (sphereExtend g) y‖ ≤ c)
    {p q : sphere (0 : E) 1} (hpq : ‖(p : E) - q‖ ≤ 1) : ‖g p - g q‖ ≤ c * ‖(p : E) - q‖ := by
  have hmem {z : E} (hz : z ∈ segment ℝ (q : E) p) : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 :=
    norm_mem_Icc_of_mem_segment (norm_eq_of_mem_sphere q) (norm_eq_of_mem_sphere p)
      (by rwa [norm_sub_rev]) hz
  have hne {z : E} (hz : z ∈ segment ℝ (q : E) p) : z ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hmem hz).1)
  rw [← sphereExtend_coe g p, ← sphereExtend_coe g q]
  exact (convex_segment (q : E) p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ (contDiffAt_sphereExtend (hne hz) (hg _)).differentiableAt
      (zero_lt_one.trans_le hm).ne')
    (fun z hz ↦ hc z (hmem hz).1 (hmem hz).2) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

/-- The inclusion of the unit sphere into `E`, as a `C^m` map. -/
def coeSphereMap : C^m⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯ :=
  ⟨_, contMDiff_coe_sphere⟩

@[simp]
theorem coeSphereMap_apply (x : sphere (0 : E) 1) : coeSphereMap (m := m) (n := n) x = (x : E) :=
  (rfl)

/-- The radial projection `x ↦ x / ‖x‖` of the punctured space `E \ {0}` onto the unit sphere, as
a `C^m` map. -/
def normalizeSphereMap :
    C^m⟮𝓘(ℝ, E), puncturedSpace E; 𝓡 n, sphere (0 : E) 1⟯ :=
  ⟨_, contMDiff_normalize_sphere⟩

@[simp]
theorem coe_normalizeSphereMap_apply (x : puncturedSpace E) :
    (normalizeSphereMap (m := m) (n := n) x : E) = NormedSpace.normalize (x : E) :=
  (rfl)

end Punctured

/-- A `C¹` map on a unit sphere is Lipschitz for chord distance, including in dimension zero. -/
theorem _root_.ContMDiff.exists_lipschitzWith_of_sphere
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {f : sphere (0 : E) 1 → G} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, G) 1 f) :
    ∃ L, LipschitzWith L f := by
  have hl : LocallyLipschitz f := by
    intro z
    obtain ⟨K, s, hs, hK⟩ := (contDiffAt_sphereExtend
      (ne_zero_of_mem_unit_sphere z) (hf _)).exists_lipschitzOnWith
    refine ⟨K, Subtype.val ⁻¹' s, continuous_subtypeVal.continuousAt.preimage_mem_nhds hs, ?_⟩
    intro x hx y hy
    have h := hK hx hy
    rwa [sphereExtend_coe, sphereExtend_coe] at h
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨K, hK⟩ := hl.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨K, lipschitzOnWith_univ.1 hK⟩

/-! ### Complex conjugation and powers on the unit circle -/

section ComplexCircle

/-- Complex conjugation, restricted to the unit circle of `ℂ`. -/
def conjSphere (z : sphere (0 : ℂ) 1) : sphere (0 : ℂ) 1 :=
  ⟨(starRingEnd ℂ) (z : ℂ), by simp⟩

@[simp]
theorem coe_conjSphere (z : sphere (0 : ℂ) 1) : (conjSphere z : ℂ) = (starRingEnd ℂ) (z : ℂ) :=
  (rfl)

@[simp]
theorem conjSphere_conjSphere (z : sphere (0 : ℂ) 1) : conjSphere (conjSphere z) = z :=
  Subtype.ext (by simp)

attribute [local instance] finrank_real_complex_fact'

/-- Complex conjugation on the unit circle is smooth. -/
theorem contMDiff_conjSphere {m : ℕ∞ω} : ContMDiff (𝓡 1) (𝓡 1) m conjSphere :=
  ContMDiff.codRestrict_sphere ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp contMDiff_coe_sphere)
    fun z ↦ (conjSphere z).property

/-- The power maps `z ↦ z ^ k` of the unit circle of `ℂ`, for `k : ℤ`, are smooth. -/
theorem contMDiff_zpow_sphere (k : ℤ) {m : ℕ∞ω} :
    ContMDiff (𝓡 1) (𝓡 1) m fun z : sphere (0 : ℂ) 1 ↦ z ^ k := by
  refine ContMDiff.codRestrict_sphere (f := fun z : sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ k)
    (fun z ↦ ?_) fun z ↦ by simp
  exact ((analyticAt_id.zpow (ne_zero_of_mem_unit_sphere z)).contDiffAt.contMDiffAt.comp z
    (contMDiff_coe_sphere z))

/-- **The derivative of a power map of the circle.** Read in `ℂ` through the derivative of the
inclusion, the derivative of `z ↦ z ^ k` at `z` is multiplication by `k z ^ (k - 1)`. -/
theorem mvfderiv_coe_zpow_sphere_apply (k : ℤ) (z : sphere (0 : ℂ) 1)
    (v : TangentSpace (𝓡 1) z) :
    mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) (z ^ k)
        (mfderiv (𝓡 1) (𝓡 1) (fun w : sphere (0 : ℂ) 1 ↦ w ^ k) z v) =
      (k * (z : ℂ) ^ (k - 1)) * mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) z v := by
  have hι (w : sphere (0 : ℂ) 1) := (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)
    w).mdifferentiableAt one_ne_zero
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ k) (k * (z : ℂ) ^ (k - 1)) (z : ℂ) :=
    hasDerivAt_zpow k (z : ℂ) (Or.inl (ne_zero_of_mem_unit_sphere z))
  rw [← mvfderiv_comp_apply (f := fun w : sphere (0 : ℂ) 1 ↦ w ^ k) z (hι _)
    (((contMDiff_zpow_sphere k (m := 1)) z).mdifferentiableAt one_ne_zero)]
  -- Read in `ℂ`, the power map of the circle is the power map of `ℂ` after the inclusion.
  rw [show ((↑) ∘ fun w : sphere (0 : ℂ) 1 ↦ w ^ k) =
      (fun w : ℂ ↦ w ^ k) ∘ ((↑) : sphere (0 : ℂ) 1 → ℂ) from
        funext fun w ↦ by simp,
    mvfderiv_comp_apply z (hpow.differentiableAt.restrictScalars ℝ).mdifferentiableAt (hι z),
    mvfderiv_eq_fderiv, (hpow.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mvfderiv, mul_comm]

end ComplexCircle

end TauCeti
