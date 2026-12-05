/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Differentiating along a curve in a manifold

A curve `γ : 𝕜 → M` in a manifold has a one-dimensional parameter, so a function on `M`
restricted along it has an honest `HasDerivWithinAt` derivative rather than only a manifold
differential.  Mathlib's composition lemmas for `mvfderiv` are stated for a manifold source, and
its `deriv` composition lemmas for a normed-space source, so neither directly produces that
derivative.  This file records the resulting chain rule, and the special case of reading the
curve in the extended chart centred at the current point, where the derivative is the velocity
itself.

Following Mathlib's `IsMIntegralCurveOn`, the velocity `w : TangentSpace I (γ t)` is presented
through `HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)`, since
`TangentSpace 𝓘(𝕜, 𝕜) t` carries no `One` instance and `mfderivWithin ... 1` therefore does not
elaborate.

The velocity itself is named here: `TauCeti.Manifold.curveVelocityWithin` reads the derivative
within a parameter set on the unit tangent vector, so that a statement about the velocity of a
curve need not carry a `HasMFDerivWithinAt` witness for it.

## Main definitions and results

* `TauCeti.Manifold.hasDerivWithinAt_comp_curve`: the chain rule
  `(g ∘ γ)' (t) = d g (γ t) (γ' t)` for a function `g` from the manifold to a normed space,
  with `TauCeti.Manifold.hasDerivAt_comp_curve` its unrestricted case.
* `TauCeti.Manifold.hasMFDerivWithinAt_curve_iff`: a curve has a given velocity within a
  parameter set exactly when it is continuous there and its reading in the chart centred at the
  current point has that velocity as its derivative, with
  `TauCeti.Manifold.hasMFDerivAt_curve_iff` its unrestricted case.
* `TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq`: every tangent vector on a
  manifold interior point is realized by a curve of the given regularity at the given parameter.
* `TauCeti.Manifold.fromTangentSpace_curveVelocityWithin`: the velocity of a curve in an open
  subset of a real normed space is the within derivative of its coordinate curve.
* `TauCeti.Manifold.curveVelocityWithin` and `TauCeti.Manifold.curveVelocity`: the velocity of a
  curve within a parameter set and its unrestricted case, computed by
  `TauCeti.Manifold.curveVelocityWithin_apply` and `TauCeti.Manifold.curveVelocity_apply` and
  related by `TauCeti.Manifold.curveVelocityWithin_univ`; for a curve in a normed space they are
  its derivatives (`TauCeti.Manifold.curveVelocityWithin_eq_derivWithin`).  Where the derivative
  within `s` is not unique the velocity is `0`
  (`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), and
  `TauCeti.Manifold.curveVelocityWithin_map` is the chain rule for the velocity of an image curve.
* `TauCeti.Manifold.tangentSpaceProdEquiv_curveVelocityWithin_prod`: the velocity of a product
  curve within a set is the pair of factor velocities under `tangentSpaceProdEquiv`.
* `TauCeti.Manifold.curveVelocityLiftWithin` and `TauCeti.Manifold.curveVelocityLift`: the
  corresponding curves in the tangent bundle, together with their projection and fibre formulas.
  By `Filter.EventuallyEq.curveVelocityLiftWithin_eq`, the velocity lift within `s` at `t`
  depends only on the germ of the curve within `s` at `t` and on its value at `t`.
* `TauCeti.Manifold.tangentMap_curveVelocityLiftWithin`: tangent maps carry velocity lifts to
  velocity lifts, with `TauCeti.Manifold.tangentMap_curveVelocityLift` as its unrestricted form.
* `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a curve in the tangent
  bundle whose velocity projects to the curve itself is the velocity lift of its base curve, as
  along integral curves of second-order vector fields, with
  `TauCeti.Manifold.eq_curveVelocityLift_of_hasMFDerivAt` as its unrestricted form.
* `ContMDiffOn.contMDiffOn_curveVelocityLiftWithin`: the within-domain velocity lift of a
  `C^(m + 1)` curve is `C^m` on a unique-differentiability domain, and
  `ContMDiffOn.continuousOn_curveVelocityLiftWithin` is its continuous case, with open-domain and
  unrestricted forms for `curveVelocityLift`.
* `ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin` and
  `ContMDiffAt.contMDiffAt_curveVelocityLift`: regularity of the velocity lift at a parameter.
* `TauCeti.Manifold.contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin`: conversely, a
  differentiable curve whose velocity lift is `C^n` is `C^(n + 1)`, so that a curve is `C^(n + 1)`
  exactly when it is differentiable with `C^n` velocity lift. This is the bootstrapping step for
  curves solving a first-order equation on the tangent bundle, such as geodesics.
* `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin` and
  `TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt`: the two directions relating the
  named velocity to a `HasMFDerivWithinAt` witness.
* `TauCeti.Manifold.injective_mfderiv_iff_curveVelocity_ne_zero`: the derivative of a curve is
  injective exactly when its velocity is nonzero.
* `TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq`: a curve is an integral curve of a
  vector field exactly when it is differentiable with velocity given by the field at every time.
* `TauCeti.Manifold.curveVelocityWithin_subset`,
  `TauCeti.Manifold.curveVelocityWithin_Icc_eq_of_subset`, and
  `TauCeti.Manifold.curveVelocityWithin_comp`: velocity is unchanged by restriction (in particular
  between a subinterval `[c, d] ⊆ [a, b]` and `[a, b]` for a curve differentiable on `(a, b)`)
  and obeys the
  chain rule under reparametrization, with `MDifferentiableAt.curveVelocity_comp_mfderiv` for a
  curve through a normed space and `TauCeti.Manifold.curveVelocity_comp` for scalar
  reparametrizations. `MDifferentiableAt.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero` is the
  velocity of a family `f : F → M → N` along a curve of parameters at a fixed point.
* `Filter.EventuallyEq.curveVelocity_eq`: the velocity of a curve depends only on its germ.
* `Function.Periodic.curveVelocity_add`: the velocity of a periodic curve is periodic.
* `TauCeti.Manifold.curveVelocity_eq_mfderiv_snd` and
  `TauCeti.Manifold.curveVelocity_eq_mfderiv_fst`: the two partial velocities of a two-parameter
  family `f : 𝕜 → 𝕜 → M` are the differential of the uncurried family in the coordinate
  directions, and `TauCeti.Manifold.hasMFDerivAt_apply_fst` gives the corresponding derivative
  of the curve `q ↦ w (q, t)` of a map `w : 𝕜 × 𝕜 → M`.
* `TauCeti.Manifold.curveVelocity_apply_curve`: the velocity of a curve `u ↦ f u (γ u)` carried by
  a moving family is the velocity of the family plus the image of the velocity of `γ`.
* `TauCeti.Manifold.mfderiv_comp_snd_apply_one_zero` and
  `TauCeti.Manifold.mfderiv_comp_snd_apply_zero_one`: the coordinate derivatives of a map
  `(a, b) ↦ x b` are `0` and the velocity of `x`.
* `TauCeti.Manifold.mfderiv_comp_fst_apply_one_zero` and
  `TauCeti.Manifold.mfderiv_comp_fst_apply_zero_one`: the coordinate derivatives of a map
  `(a, b) ↦ x a` are the velocity of `x` and `0`.
* `TauCeti.Manifold.mfderiv_apply_one_zero_eq_zero_of_apply_eq` and
  `TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero`: a map of the plane is constant
  along a horizontal line exactly when its derivative in the first coordinate direction vanishes
  there.
* `HasMFDerivAt.fst_curve` and `HasMFDerivAt.snd_curve`:
  the components of a curve in a product move with the components of its velocity, and
  `HasMFDerivAt.prodMk_curve` and `HasMFDerivWithinAt.prodMk_curve` are the converse.
* `HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp` and
  `HasMFDerivAt.hasDerivAt_extChartAt_comp`: a curve read in any fixed extended chart containing
  its value has the coordinate expression of its velocity as velocity.
* `TauCeti.Manifold.extChartAt_tangent_curveVelocityLift`: the velocity lift of a curve has
  coordinates `(ψ ∘ c, (ψ ∘ c)')` in a tangent-bundle chart.
* `TauCeti.Manifold.variationField`: the variation field `V(t) = ∂F/∂s (0, t)` of a two-parameter
  family `F : 𝕜 → 𝕜 → M`, the transverse velocity at `s = 0`; it vanishes where the curves near
  `s = 0` share a point (`TauCeti.Manifold.variationField_eq_zero`) and is the differential of the
  uncurried family in the first coordinate direction (`TauCeti.Manifold.variationField_eq_mfderiv`).
* `TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve`: reading the curve in the chart
  centred at the current point differentiates it to the velocity itself, with
  `TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve` its unrestricted case and
  `TauCeti.Manifold.derivWithin_extChartAt_comp_curve` its form for the named velocity.
* `TauCeti.Manifold.curveVelocity_chartInverse_eq`: a model-space curve through the chart centre
  retains its velocity when carried back through the inverse chart.
* `TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve`: for a `C²` curve, the
  second within-derivative of its reading in the chart at `γ t` is a genuine derivative of the
  first one.
* `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Iic` and
  `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Ici`: a real curve constant on a closed half-line has
  zero manifold derivative in the interior of that half-line.
* `TauCeti.Manifold.hasMFDerivAt_if_le`: curves meeting at an endpoint glue differentiably when
  their derivatives follow the same dependent family of continuous linear maps.
* `TauCeti.Manifold.curveVelocityLift_eq_of_mdifferentiableAt_if_le`: two real curves meeting at
  `c`, whose concatenation at `c` is differentiable there, have the same velocity at `c`.
* `TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp`: the chain rule for the inverse
  extended chart along a curve in the model space, with
  `TauCeti.Manifold.hasMFDerivAt_extChartAt_symm_add_smul` its unrestricted case for a straight
  segment.
-/

public section

open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

/-- **The chain rule along a curve.** If `g` is a normed-space-valued function which is
differentiable at `γ t`, and the curve `γ` has velocity `w` at `t` within the parameter set `s`,
then `g ∘ γ` has derivative `d g (γ t) w` there.  The velocity is presented as in Mathlib's
integral-curve API, as the value of the manifold derivative on the unit tangent vector. -/
theorem hasDerivWithinAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (g ∘ γ) (mvfderiv I g (γ t) w) s t := by
  have hmf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (g ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I 𝓘(𝕜, F) g (γ t) w)) :=
    (hg.hasMFDerivAt.comp_hasMFDerivWithinAt t hγ).congr_mfderiv
      (ContinuousLinearMap.comp_toSpanSingleton (mfderiv I 𝓘(𝕜, F) g (γ t)) w)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hmf.hasFDerivWithinAt

/-- The unrestricted case of `TauCeti.Manifold.hasDerivWithinAt_comp_curve`. -/
theorem hasDerivAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (g ∘ γ) (mvfderiv I g (γ t) w) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_comp_curve hg hγ.hasMFDerivWithinAt

/-- **The manifold derivative of a curve, read in a chart.**  A curve has the velocity `w` within
the parameter set `s` at `t` exactly when it is continuous there and its reading in the extended
chart centred at `γ t` has the derivative `w`.  This is the definition of `HasMFDerivWithinAt`
once the extended chart of the parameter line is recognised as the identity. -/
theorem hasMFDerivWithinAt_curve_iff :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) ↔
      ContinuousWithinAt γ s t ∧ HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t := by
  unfold HasMFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Set.preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
    Set.inter_univ, Function.comp_id]
  -- `HasDerivWithinAt` is by definition `HasFDerivWithinAt` with the derivative
  -- `(1 : 𝕜 →L[𝕜] 𝕜).smulRight w`, and `tangentSpaceCastModel` is the identity of the model
  -- spaces, so the two sides agree.
  rfl

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_curve_iff`. -/
theorem hasMFDerivAt_curve_iff :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w) ↔
      ContinuousAt γ t ∧ HasDerivAt (extChartAt I (γ t) ∘ γ) w t := by
  refine hasMFDerivWithinAt_univ.symm.trans ?_
  rw [hasMFDerivWithinAt_curve_iff, continuousWithinAt_univ]
  -- `w` lives in `TangentSpace I (γ t)`, so `rw` cannot match `hasDerivWithinAt_univ`, whose
  -- derivative lives in `E`; the two types agree up to unfolding.
  exact and_congr_right' hasDerivWithinAt_univ

/-! ### The velocity of a curve -/

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, taken within the parameter set `s`: the
value at the unit tangent vector of the manifold derivative of `γ` within `s`.  Where `γ` is not
differentiable within `s` at `t`, or where the derivative within `s` is not unique there
(`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), this carries Mathlib's
junk value `0`. -/
def curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜)

variable (I) in
/-- The velocity of the curve `γ` at the parameter `t`, with unrestricted derivative.  This is the
`s = Set.univ` case of `TauCeti.Manifold.curveVelocityWithin`. -/
def curveVelocity (γ : 𝕜 → M) (t : 𝕜) : TangentSpace I (γ t) :=
  curveVelocityWithin I γ Set.univ t

@[simp]
theorem curveVelocityWithin_univ : curveVelocityWithin I γ Set.univ = curveVelocity I γ :=
  (rfl)

/-- The velocity within `s` is the derivative within `s` evaluated at the unit tangent vector.
This restates the definition, whose body is not exposed across the module boundary. -/
theorem curveVelocityWithin_apply :
    curveVelocityWithin I γ s t = mfderivWithin 𝓘(𝕜, 𝕜) I γ s t (1 : 𝕜) :=
  (rfl)

/-- Where the derivative within `s` is not unique, the velocity within `s` is Mathlib's junk
value `0`. -/
theorem curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt
    (hu : ¬ UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = 0 := by
  have h : mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = 0 := by
    by_cases hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
    · have hf : fderivWithin 𝕜 (writtenInExtChartAt 𝓘(𝕜, 𝕜) I t γ)
          ((extChartAt 𝓘(𝕜, 𝕜) t).symm ⁻¹' s ∩ Set.range 𝓘(𝕜, 𝕜)) ((extChartAt 𝓘(𝕜, 𝕜) t) t) = 0 :=
        fderivWithin_zero_of_not_uniqueDiffWithinAt (by simpa using hu)
      rw [hγ.mfderivWithin, hf]
      simp
    · exact mfderivWithin_zero_of_not_mdifferentiableWithinAt hγ
  rw [curveVelocityWithin_apply, h]
  exact zero_apply _

/-- The unrestricted velocity is the unrestricted derivative evaluated at the unit tangent
vector. -/
theorem curveVelocity_apply : curveVelocity I γ t = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ]

/-- The derivative of a curve sends a scalar `c` to `c` times the velocity. -/
theorem mfderiv_apply_eq_smul_curveVelocity (c : 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜) I γ t c = c • curveVelocity I γ t := by
  rw [curveVelocity_apply]
  -- On the tangent space `𝕜`, the scalar action is multiplication, so `c • 1 = c`.
  exact (congrArg _ (mul_one c).symm).trans ((mfderiv 𝓘(𝕜, 𝕜) I γ t).map_smul c (1 : 𝕜))

/-- The derivative of a curve is injective exactly when its velocity is nonzero. -/
theorem injective_mfderiv_iff_curveVelocity_ne_zero :
    Function.Injective (mfderiv 𝓘(𝕜, 𝕜) I γ t) ↔ curveVelocity I γ t ≠ 0 := by
  -- The tangent space `TangentSpace 𝓘(𝕜, 𝕜) t` is `𝕜` by definition, so its vectors are scalars.
  refine ⟨fun h h0 ↦ one_ne_zero (α := 𝕜) (h (a₁ := (1 : 𝕜)) (a₂ := (0 : 𝕜)) ?_),
    fun h (c₁ c₂ : 𝕜) hc ↦ ?_⟩
  · rw [mfderiv_apply_eq_smul_curveVelocity, mfderiv_apply_eq_smul_curveVelocity, h0, smul_zero,
      smul_zero]
  · rw [mfderiv_apply_eq_smul_curveVelocity c₁, mfderiv_apply_eq_smul_curveVelocity c₂] at hc
    exact smul_left_injective 𝕜 h hc

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve. The derivative within the parameter set is uniquely
determined at `t`. -/
theorem curveVelocityWithin_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t))
    (hs : UniqueDiffWithinAt 𝕜 s t)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin J (f ∘ γ) s t =
      mfderiv I J f (γ t) (curveVelocityWithin I γ s t) := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply]
  rw [mfderiv_comp_mfderivWithin t hf hγ hs.uniqueMDiffWithinAt]
  rfl

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve: the `s = Set.univ` case of `curveVelocityWithin_map`. -/
theorem curveVelocity_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t)) (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
  simpa only [curveVelocityWithin_univ] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt

/-- A continuous linear map out of the scalar model is determined by its value at `1`; this is the
shape in which Mathlib's integral-curve API presents the velocity of a curve. -/
private theorem mfderivWithin_eq_smulRight_curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = (1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t) :=
  -- Reducing to the value at `1` needs `TangentSpace 𝓘(𝕜, 𝕜) t` to unfold to `𝕜`.
  ContinuousLinearMap.ext_ring (one_smul 𝕜 _).symm

/-- A curve differentiable within `s` at `t` has `TauCeti.Manifold.curveVelocityWithin` as its
velocity there. -/
theorem hasMFDerivWithinAt_curveVelocityWithin (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t)) :=
  hγ.hasMFDerivWithinAt.congr_mfderiv (mfderivWithin_eq_smulRight_curveVelocityWithin γ s t)

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin`. -/
theorem hasMFDerivAt_curveVelocity (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t)) :=
  hasMFDerivWithinAt_univ.mp (hasMFDerivWithinAt_curveVelocityWithin hγ.mdifferentiableWithinAt)

/-- A velocity witnessed by a `HasMFDerivWithinAt` statement is *the* velocity, as soon as the
derivative within the parameter set is unique. -/
theorem curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hs : UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = w := by
  rw [curveVelocityWithin_apply,
    hγ.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)]
  exact one_smul 𝕜 w

/-- Restricting the parameter set does not change the velocity of a differentiable curve when
the smaller set has a unique derivative at the parameter. -/
theorem curveVelocityWithin_subset {u : Set 𝕜} (hus : u ⊆ s)
    (hu : UniqueDiffWithinAt 𝕜 u t) (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin I γ u t = curveVelocityWithin I γ s t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
    mfderivWithin_subset hus hu.uniqueMDiffWithinAt hγ]

open Set in
/-- On a nondegenerate subinterval `[c, d] ⊆ [a, b]`, the velocity of a curve within `[c, d]`
agrees at every point of `[c, d]` with its velocity within `[a, b]`, provided the curve is
differentiable at all interior points of `(a, b)`. -/
theorem curveVelocityWithin_Icc_eq_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {a b c d x : ℝ}
    (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) (hx : x ∈ Icc c d)
    (hγ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    curveVelocityWithin I γ (Icc c d) x = curveVelocityWithin I γ (Icc a b) x := by
  have hxab : x ∈ Icc a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  by_cases hxo : x ∈ Ioo a b
  · rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hcd _ hx)
        (hγ _ hxo).mdifferentiableWithinAt,
      curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc (hac.trans_lt (hcd.trans_le hdb)) _ hxab)
        (hγ _ hxo).mdifferentiableWithinAt]
  · have hset : Icc c d =ᶠ[𝓝 x] Icc a b := by
      rcases hxab.1.eq_or_lt with hax | hax
      · have hca : c = a := le_antisymm (hax ▸ hx.1) hac
        rw [← hax, hca]
        filter_upwards [Iio_mem_nhds (hca ▸ hcd)] with t ht
        exact ⟨fun h ↦ ⟨h.1, ht.le.trans hdb⟩, fun h ↦ ⟨h.1, ht.le⟩⟩
      · have hxb : x = b := hxab.2.eq_or_lt.resolve_right fun hlt ↦ hxo ⟨hax, hlt⟩
        have hdb' : d = b := le_antisymm hdb (hxb ▸ hx.2)
        rw [hxb, hdb']
        filter_upwards [Ioi_mem_nhds (hdb' ▸ hcd)] with t ht
        exact ⟨fun h ↦ ⟨hac.trans ht.le, h.2⟩, fun h ↦ ⟨ht.le, h.2⟩⟩
    simp only [curveVelocityWithin_apply, mfderivWithin_congr_set hset]

/-- The velocity within `s` of a curve in a normed space, read in its own model, is its derivative
within `s`. -/
@[simp]
theorem curveVelocityWithin_eq_derivWithin {γ : 𝕜 → F} :
    curveVelocityWithin 𝓘(𝕜, F) γ s t = derivWithin γ s t := by
  rw [curveVelocityWithin_apply, mfderivWithin_eq_fderivWithin]
  exact fderivWithin_derivWithin (f := γ) (s := s) (x := t)

/-- The velocity of a curve in a normed space, read in its own model, is its derivative. -/
@[simp]
theorem curveVelocity_eq_deriv {γ : 𝕜 → F} : curveVelocity 𝓘(𝕜, F) γ t = deriv γ t := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_eq_derivWithin, derivWithin_univ]

/-- Reading the curve in the extended chart centred at the *current* point differentiates it to
the velocity itself: the derivative of that chart at its own centre is the identity. -/
theorem hasDerivWithinAt_extChartAt_comp_curve
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (extChartAt I (γ t) ∘ γ) w s t :=
  (hasMFDerivWithinAt_curve_iff.1 hγ).2

/-- The unrestricted case of `TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve`. -/
theorem hasDerivAt_extChartAt_comp_curve
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivAt (extChartAt I (γ t) ∘ γ) w t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_extChartAt_comp_curve hγ.hasMFDerivWithinAt)

/-- A model-space curve through the centre of an extended chart has the same velocity after
composition with the inverse chart, provided the chart target is a neighbourhood of the centre. -/
theorem curveVelocity_chartInverse_eq
    (x : M) {γ : 𝕜 → E} {v : E}
    (htarget : (extChartAt I x).target ∈ nhds (extChartAt I x x))
    (hγt : γ t = extChartAt I x x) (hγ : HasDerivAt γ v t) :
    curveVelocity I ((extChartAt I x).symm ∘ γ) t = v := by
  have hc : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm (γ t) := by
    rw [hγt]
    exact ((contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt htarget).mdifferentiableAt
      one_ne_zero
  have hdiff := hc.comp t hγ.differentiableAt.mdifferentiableAt
  have hbase : ((extChartAt I x).symm ∘ γ) t = x := by simp [Function.comp_def, hγt]
  have heq : (extChartAt I x) ∘ ((extChartAt I x).symm ∘ γ) =ᶠ[nhds t] γ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hγt.symm ▸ htarget)] with s hs
    exact (extChartAt I x).right_inv hs
  have hvel := hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hdiff)
  rw [hbase] at hvel
  exact hvel.unique (hγ.congr_of_eventuallyEq heq)

/-- The derivative within `s` of a curve continuous within `s` at `t`, read in the chart centred
at the current point, is its velocity within `s`.  Where the curve is not differentiable within `s`
at `t`, or where the derivative within `s` is not unique, both sides are Mathlib's junk value
`0`. -/
theorem derivWithin_extChartAt_comp_curve (hγ : ContinuousWithinAt γ s t) :
    derivWithin (extChartAt I (γ t) ∘ γ) s t = curveVelocityWithin I γ s t := by
  by_cases hd : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t
  · by_cases hs : UniqueDiffWithinAt 𝕜 s t
    · exact (hasDerivWithinAt_extChartAt_comp_curve
        (hasMFDerivWithinAt_curveVelocityWithin hd)).derivWithin hs
    · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hs,
        curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs]
      -- The zero of `E` and the zero of `TangentSpace I (γ t)` agree by definition.
      rfl
  · -- A continuous curve whose chart reading is differentiable is differentiable as a curve.
    have hchart : ¬ DifferentiableWithinAt 𝕜 (extChartAt I (γ t) ∘ γ) s t := fun h ↦
      hd (hasMFDerivWithinAt_curve_iff.2 ⟨hγ, h.hasDerivWithinAt⟩).mdifferentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hchart, curveVelocityWithin_apply,
      mfderivWithin_zero_of_not_mdifferentiableWithinAt hd]
    rfl

/-- For a `C²` manifold-valued curve, the second within-derivative of its reading in the chart at
`γ t` is a genuine derivative of the first within-derivative.  This is the regularity needed to
read a second-order equation in coordinates without either `derivWithin` taking its junk value. -/
theorem hasDerivWithinAt_derivWithin_extChartAt_comp_curve
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I 2 γ s t) (hs : UniqueDiffOn 𝕜 s) (ht : t ∈ s) :
    HasDerivWithinAt (derivWithin (extChartAt I (γ t) ∘ γ) s)
      (derivWithin (derivWithin (extChartAt I (γ t) ∘ γ) s) s t) s t := by
  have hchart : ContDiffWithinAt 𝕜 2 (extChartAt I (γ t) ∘ γ) s t :=
    ((contMDiffWithinAt_iff_target.mp hγ).2).contDiffWithinAt
  have hderiv : ContDiffWithinAt 𝕜 1 (derivWithin (extChartAt I (γ t) ∘ γ) s) s t :=
    hchart.derivWithin hs (by norm_num) ht
  exact hderiv.differentiableWithinAt (by norm_num) |>.hasDerivWithinAt

end TauCeti.Manifold

namespace MDifferentiableAt

open Bundle TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {t : 𝕜}

/-- **The manifold chain rule for the velocity of a curve.** If `g` is a curve through a normed
space with velocity `w`, then the velocity of `f ∘ g` is the manifold differential of `f`
applied to `w`. -/
theorem curveVelocity_comp_mfderiv {f : F → M} {g : 𝕜 → F} {w : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F) I f (g t)) (hg : HasDerivAt g w t) :
    curveVelocity I (f ∘ g) t = mfderiv 𝓘(𝕜, F) I f (g t) w := by
  simpa only [curveVelocityWithin_univ, curveVelocity_eq_deriv, hg.deriv] using
    curveVelocityWithin_map hf uniqueDiffWithinAt_univ
      hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt

/-- **The velocity of a family along a curve of parameters.** If `g` is a curve through a normed
space of parameters with velocity `w`, and the uncurried family `(q, y) ↦ f q y` is differentiable
at `(g t, y)`, then the velocity of `s ↦ f (g s) y` is the differential of the uncurried family
applied to `(w, 0)`. -/
theorem curveVelocity_eq_mfderiv_uncurry_apply_mk_zero
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {f : F → M → N} {g : 𝕜 → F} {w : F} {y : M}
    (hf : MDifferentiableAt (𝓘(𝕜, F).prod I) I' (Function.uncurry f) (g t, y))
    (hg : HasDerivAt g w t) :
    curveVelocity I' (fun s ↦ f (g s) y) t =
      mfderiv (𝓘(𝕜, F).prod I) I' (Function.uncurry f) (g t, y) (w, 0) := by
  have hc : HasMFDerivAt 𝓘(𝕜, 𝕜) (𝓘(𝕜, F).prod I) (fun s ↦ (g s, y)) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight ((w, (0 : E)) : TangentSpace (𝓘(𝕜, F).prod I) (g t, y))) :=
    -- Both derivatives are determined by their value at `1`, which agree up to `1 • 0 = 0`.
    ((hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt).prodMk (hasMFDerivAt_const y t)).congr_mfderiv
      (ContinuousLinearMap.ext_ring (Prod.ext rfl (smul_zero _).symm))
  have h := curveVelocityWithin_map (s := Set.univ) hf uniqueDiffWithinAt_univ
    hc.mdifferentiableAt.mdifferentiableWithinAt
  rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hc.hasMFDerivWithinAt
    uniqueDiffWithinAt_univ, curveVelocityWithin_univ] at h
  exact h

end MDifferentiableAt

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {w : TangentSpace I (γ t)}

section Surface

variable {u : 𝕜}

/-- **The velocity of a curve in a family.** The velocity of the curve `f u` of a
family `f : F → 𝕜 → M` is the differential of the uncurried family in the direction of the
curve parameter. -/
theorem curveVelocity_eq_mfderiv_snd {f : F → 𝕜 → M} {u : F}
    (hf : MDifferentiableAt 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (f u) t =
      mfderiv 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ f z.1 z.2) (u, t) ((0 : F), (1 : 𝕜)) :=
  hf.curveVelocity_comp_mfderiv (g := fun r : 𝕜 ↦ (u, r))
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

/-- **The velocity in the first parameter of a family.** The velocity of the curve
`q ↦ f q t` of a family `f : 𝕜 → F → M` is the differential of the uncurried family in the
direction of the first parameter. -/
theorem curveVelocity_eq_mfderiv_fst {f : 𝕜 → F → M} {t : F}
    (hf : MDifferentiableAt 𝓘(𝕜, 𝕜 × F) I (fun z : 𝕜 × F ↦ f z.1 z.2) (u, t)) :
    curveVelocity I (fun q ↦ f q t) u =
      mfderiv 𝓘(𝕜, 𝕜 × F) I (fun z : 𝕜 × F ↦ f z.1 z.2) (u, t) ((1 : 𝕜), (0 : F)) :=
  hf.curveVelocity_comp_mfderiv (g := fun q : 𝕜 ↦ (q, t))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))

/-- The curve `q ↦ w (q, t)` of a map `w` of the plane has velocity `∂_s w (u, t)`, the
differential of `w` in the direction of the first coordinate. -/
theorem hasMFDerivAt_apply_fst {w : 𝕜 × 𝕜 → M}
    (hw : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I w (u, t)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun q ↦ w (q, t)) u
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I w (u, t) (1, 0))) := by
  have hc : MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun q ↦ w (q, t)) u :=
    hw.comp u (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have h := hasMFDerivAt_curveVelocity hc
  rwa [curveVelocity_eq_mfderiv_fst (f := fun a b ↦ w (a, b)) hw] at h

end Surface

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : 𝕜 → M → N}

/-- **The velocity of a curve carried by a moving family.** If the uncurried family
`(u, x) ↦ f u x` is differentiable at `(t, γ t)` and the curve `γ` is differentiable at `t`, then
the velocity of `u ↦ f u (γ u)` at `t` is the velocity of the family at the fixed point `γ t` plus
the image of the velocity of `γ` under the differential of `f t`. -/
theorem curveVelocity_apply_curve
    (hf : MDifferentiableAt (𝓘(𝕜, 𝕜).prod I) I' (fun p : 𝕜 × M ↦ f p.1 p.2) (t, γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    curveVelocity I' (fun u ↦ f u (γ u)) t =
      curveVelocity I' (fun u ↦ f u (γ t)) t +
        mfderiv I I' (f t) (γ t) (curveVelocity I γ t) := by
  have h : HasMFDerivAt 𝓘(𝕜, 𝕜) I' (fun u ↦ f u (γ u)) t
      ((mfderiv (𝓘(𝕜, 𝕜).prod I) I' (fun p : 𝕜 × M ↦ f p.1 p.2) (t, γ t)).comp
        ((ContinuousLinearMap.id 𝕜 𝕜).prod
          ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t)))) :=
    hf.hasMFDerivAt.comp t ((hasMFDerivAt_id t).prodMk (hasMFDerivAt_curveVelocity hγ))
  have hv : ((ContinuousLinearMap.id 𝕜 𝕜).prod
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t)) : 𝕜 →L[𝕜] 𝕜 × E) (1 : 𝕜) =
        ((1 : 𝕜), (curveVelocity I γ t : E)) :=
    Prod.ext rfl (one_smul 𝕜 (curveVelocity I γ t : E))
  calc curveVelocity I' (fun u ↦ f u (γ u)) t
      = mfderiv (𝓘(𝕜, 𝕜).prod I) I' (fun p : 𝕜 × M ↦ f p.1 p.2) (t, γ t)
          ((1 : 𝕜), curveVelocity I γ t) := by
        rw [curveVelocity_apply, h.mfderiv]
        exact congrArg _ hv
    _ = _ := mfderiv_prod_eq_add_apply hf
    _ = _ := by rw [curveVelocity_apply (γ := fun u ↦ f u (γ t))]

end Family

/-- The velocity of a reparametrized curve is the velocity of the original curve multiplied by
the derivative of the reparametrization. -/
theorem curveVelocityWithin_comp {φ : 𝕜 → 𝕜} {u : Set 𝕜} {c : 𝕜}
    (hφ : HasDerivWithinAt φ c u t) (hmaps : Set.MapsTo φ u s)
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s (φ t))
    (hu : UniqueDiffWithinAt 𝕜 u t) :
    curveVelocityWithin I (γ ∘ φ) u t = c • curveVelocityWithin I γ s (φ t) := by
  apply curveVelocityWithin_eq_of_hasMFDerivWithinAt _ hu
  have hcomp := (hasMFDerivWithinAt_curveVelocityWithin hγ).comp t
    hφ.hasFDerivWithinAt.hasMFDerivWithinAt hmaps
  apply hcomp.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  -- The tangent space of the scalar model is definitionally `𝕜`, but exposing that
  -- identification is needed before the two `smulRight` applications can reduce.
  change ((show 𝕜 from z) * c) • curveVelocityWithin I γ s (φ t) =
    (show 𝕜 from z) • (c • curveVelocityWithin I γ s (φ t))
  rw [mul_smul]

/-- The velocity of a reparametrized curve is the velocity of the original curve multiplied by
the derivative of the reparametrization. -/
theorem curveVelocity_comp {φ : 𝕜 → 𝕜} {c : 𝕜} (hφ : HasDerivAt φ c t)
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (φ t)) :
    curveVelocity I (γ ∘ φ) t = c • curveVelocity I γ (φ t) := by
  simpa only [← curveVelocityWithin_univ] using
    curveVelocityWithin_comp (s := Set.univ) (u := Set.univ) hφ.hasDerivWithinAt
      (Set.mapsTo_univ φ Set.univ) hγ.mdifferentiableWithinAt
      (uniqueDiffOn_univ t (Set.mem_univ t))

/-- Translating a curve's parameter preserves differentiability at the corresponding point. -/
theorem mdifferentiableAt_comp_add_right_iff {c : 𝕜} :
    MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun s ↦ γ (s + c)) t ↔
      MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (t + c) := by
  constructor
  · intro ht
    have hc := ht.comp_of_eq (x := t + c)
      (differentiableAt_fun_id.sub_const c).mdifferentiableAt (add_sub_cancel_right t c)
    simpa only [Function.comp_def, sub_add_cancel] using hc
  · intro ht
    simpa only [Function.comp_def] using
      ht.comp t (differentiableAt_fun_id.add_const c).mdifferentiableAt

variable (I) in
/-- Translating the parameter translates the velocity, including at points where the curve is
not differentiable. -/
theorem curveVelocity_comp_add_right (γ : 𝕜 → M) (t c : 𝕜) :
    curveVelocity I (fun s ↦ γ (s + c)) t = curveVelocity I γ (t + c) := by
  by_cases hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (t + c)
  · simpa only [Function.comp_def, one_smul] using
      curveVelocity_comp (c := 1) ((hasDerivAt_id' t).add_const c) hγ
  have hshift := mt mdifferentiableAt_comp_add_right_iff.mp hγ
  rw [curveVelocity_apply, curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hshift,
    mfderiv_zero_of_not_mdifferentiableAt hγ]
  rfl

variable (I) in
/-- Dividing the parameter by `c` scales the velocity by `c⁻¹`, also at nondifferentiable
points and when `c = 0`. -/
theorem curveVelocity_comp_div (γ : 𝕜 → M) (c t : 𝕜) :
    curveVelocity I (fun s ↦ γ (s / c)) t = c⁻¹ • curveVelocity I γ (t / c) := by
  have harg (s : 𝕜) : 0 + c⁻¹ • s = s / c := by
    rw [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hcurve : (fun s : 𝕜 ↦ γ (0 + c⁻¹ • s)) = fun s ↦ γ (s / c) :=
    funext fun s ↦ congrArg γ (harg s)
  -- Both tangent fibres are definitionally the model space, so the curve rewrite
  -- can use a fixed target type.
  change (curveVelocity I (fun s ↦ γ (s / c)) t : E) =
    (c⁻¹ • curveVelocity I γ (t / c) : E)
  rw [← hcurve, ← harg t]
  simpa only [curveVelocity_apply] using
    (mfderiv_comp_const_add_smul_apply (I := I) γ 0 t c⁻¹ (1 : 𝕜))

/-- Reflecting the parameter negates the velocity, including at nondifferentiable points. -/
theorem curveVelocity_comp_const_sub (γ : 𝕜 → M) (d t : 𝕜) :
    curveVelocity I (fun r ↦ γ (d - r)) t = -curveVelocity I γ (d - t) := by
  by_cases hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (d - t)
  · simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using
      curveVelocity_comp ((hasDerivAt_id t).const_sub d) hγ
  · have hγ' : ¬MDifferentiableAt 𝓘(𝕜, 𝕜) I (fun r ↦ γ (d - r)) t := fun h ↦ hγ <| by
      simpa only [Function.comp_def, sub_sub_cancel, id_eq] using h.comp_of_eq (d - t)
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_sub d))
        (sub_sub_cancel d t)
    rw [curveVelocity_apply, curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hγ,
      mfderiv_zero_of_not_mdifferentiableAt hγ']
    exact neg_zero.symm

/-- Differentiability of a periodic curve is unchanged by shifting by a period. -/
theorem _root_.Function.Periodic.mdifferentiableAt_add {c : 𝕜} (h : Function.Periodic γ c) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) I γ (t + c) ↔ MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t := by
  simpa only [h.funext] using
    (mdifferentiableAt_comp_add_right_iff (I := I) (γ := γ) (t := t) (c := c)).symm

/-- The velocity of a `c`-periodic curve is `c`-periodic: its velocity at `t + c` is its velocity
at `t`. Both vanish when the curve is not differentiable at these points. -/
theorem _root_.Function.Periodic.curveVelocity_add {c : 𝕜} (h : Function.Periodic γ c) :
    curveVelocity I γ (t + c) = curveVelocity I γ t := by
  -- Tangent spaces at different base points are definitionally the model vector space `E`.
  rw [← curveVelocity_comp_add_right, h.funext]

/-- On a parameter set which is a neighbourhood of `t`, the restricted velocity is the
unrestricted one. -/
theorem curveVelocityWithin_of_mem_nhds (hs : s ∈ 𝓝 t) :
    curveVelocityWithin I γ s t = curveVelocity I γ t := by
  rw [curveVelocityWithin_apply, curveVelocity_apply, mfderivWithin_of_mem_nhds hs]

/-- Curves which agree near `t` have the same velocity at `t`. -/
theorem _root_.Filter.EventuallyEq.curveVelocity_eq {γ' : 𝕜 → M} (h : γ =ᶠ[𝓝 t] γ') :
    curveVelocity I γ t = curveVelocity I γ' t := by
  rw [curveVelocity_apply, curveVelocity_apply, h.mfderiv_eq]
  rfl

/-- A constant curve has zero velocity within any parameter set. -/
@[simp]
theorem curveVelocityWithin_const (x : M) : curveVelocityWithin I (fun _ : 𝕜 ↦ x) s t = 0 := by
  rw [curveVelocityWithin_apply, mfderivWithin_const]
  exact zero_apply _

/-- A constant curve has zero velocity.  This is the unrestricted case of
`TauCeti.Manifold.curveVelocityWithin_const`, which `TauCeti.Manifold.curveVelocityWithin_univ`
would otherwise keep `simp` from reaching. -/
@[simp]
theorem curveVelocity_const (x : M) : curveVelocity I (fun _ : 𝕜 ↦ x) t = 0 := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_const]

/-- A map `(a, b) ↦ x b` of the plane, which depends only on the second coordinate, has zero
differential in the direction of the first coordinate. -/
@[simp]
theorem mfderiv_comp_snd_apply_one_zero {x : 𝕜 → M} {p : 𝕜 × 𝕜} :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ x z.2) p (1, 0) = 0 := by
  -- Read the plane as the product of two lines, where `TauCeti.mfderiv_comp_snd` applies.
  have h := TauCeti.mfderiv_comp_snd (I := 𝓘(𝕜, 𝕜)) (J := 𝓘(𝕜, 𝕜)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.snd, h]
  -- The composite acts on `TangentSpace 𝓘(𝕜, 𝕜) p.1 × TangentSpace 𝓘(𝕜, 𝕜) p.2`, the vector is in
  -- `TangentSpace 𝓘(𝕜, 𝕜 × 𝕜) p`: the same type only up to the `TangentSpace` synonym, so
  -- `ContinuousLinearMap.comp_apply` does not rewrite and the evaluation is closed by unfolding.
  exact map_zero (mfderiv 𝓘(𝕜, 𝕜) I x p.2)

/-- The differential of a map `(a, b) ↦ x b` of the plane in the direction of the second
coordinate is the velocity of `x`. -/
@[simp]
theorem mfderiv_comp_snd_apply_zero_one {x : 𝕜 → M} {p : 𝕜 × 𝕜} :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ x z.2) p (0, 1) = curveVelocity I x p.2 := by
  -- Read the plane as the product of two lines, where `TauCeti.mfderiv_comp_snd` applies.
  have h := TauCeti.mfderiv_comp_snd (I := 𝓘(𝕜, 𝕜)) (J := 𝓘(𝕜, 𝕜)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.snd, h, curveVelocity_apply]
  -- The composite acts on `TangentSpace 𝓘(𝕜, 𝕜) p.1 × TangentSpace 𝓘(𝕜, 𝕜) p.2`, the vector is in
  -- `TangentSpace 𝓘(𝕜, 𝕜 × 𝕜) p`: the same type only up to the `TangentSpace` synonym, so
  -- `ContinuousLinearMap.comp_apply` does not rewrite and the evaluation is closed by unfolding.
  rfl

/-- The differential of a map `(a, b) ↦ x a` of the plane in the direction of the first
coordinate is the velocity of `x`. -/
@[simp]
theorem mfderiv_comp_fst_apply_one_zero {x : 𝕜 → M} {p : 𝕜 × 𝕜} :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ x z.1) p (1, 0) = curveVelocity I x p.1 := by
  -- Read the plane as the product of two lines, where `TauCeti.mfderiv_comp_fst` applies.
  have h := TauCeti.mfderiv_comp_fst (I := 𝓘(𝕜, 𝕜)) (J := 𝓘(𝕜, 𝕜)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.fst, h, curveVelocity_apply]
  -- As in `mfderiv_comp_snd_apply_one_zero`, the evaluation is closed up to the `TangentSpace`
  -- synonym.
  rfl

/-- A map `(a, b) ↦ x a` of the plane, which depends only on the first coordinate, has zero
differential in the direction of the second coordinate. -/
@[simp]
theorem mfderiv_comp_fst_apply_zero_one {x : 𝕜 → M} {p : 𝕜 × 𝕜} :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ x z.1) p (0, 1) = 0 := by
  -- Read the plane as the product of two lines, where `TauCeti.mfderiv_comp_fst` applies.
  have h := TauCeti.mfderiv_comp_fst (I := 𝓘(𝕜, 𝕜)) (J := 𝓘(𝕜, 𝕜)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.fst, h]
  -- As in `mfderiv_comp_snd_apply_one_zero`, the evaluation is closed up to the `TangentSpace`
  -- synonym.
  exact map_zero (mfderiv 𝓘(𝕜, 𝕜) I x p.1)

/-- A map `w` of the plane that is constant along the line at height `t` has zero differential
at `(u, t)` in the direction of the first coordinate. -/
theorem mfderiv_apply_one_zero_eq_zero_of_apply_eq {w : 𝕜 × 𝕜 → M} {u : 𝕜} {p : M}
    (hw : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I w (u, t)) (h : ∀ q, w (q, t) = p) :
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I w (u, t) (1, 0) = 0 := by
  have h1 := curveVelocity_eq_mfderiv_fst (f := fun a b ↦ w (a, b)) hw
  rw [funext h, curveVelocity_const] at h1
  exact h1.symm

/-- A map `w` of the real plane, differentiable along the line at height `t`, whose differential
in the direction of the first coordinate vanishes along that line, is constant along that line. -/
theorem apply_eq_of_mfderiv_apply_one_zero_eq_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {w : ℝ × ℝ → M} {t : ℝ}
    (hw : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w (s, t))
    (h : ∀ s, mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s, t) (1, 0) = 0) (s s' : ℝ) :
    w (s, t) = w (s', t) := by
  have hline (r : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun q ↦ w (q, t)) r 0 := by
    have hr := hasMFDerivAt_apply_fst (hw r)
    rwa [h r, ContinuousLinearMap.smulRight_zero] at hr
  exact MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun r ↦ (hline r).mdifferentiableAt)
    (fun r ↦ (hline r).mfderiv) s s'

/-! ### The variation field of a two-parameter family -/

section Variation

variable {F : 𝕜 → 𝕜 → M}

variable (I) in
/-- The **variation field** of a two-parameter family `F : 𝕜 → 𝕜 → M`: the velocity at `s = 0` of
the transverse curve `s ↦ F s t`, a tangent vector at `F 0 t`.  In the classical notation it is
`V(t) = ∂F/∂s (0, t)`. -/
def variationField (F : 𝕜 → 𝕜 → M) (t : 𝕜) : TangentSpace I (F 0 t) :=
  curveVelocity I (fun s ↦ F s t) 0

/-- The defining formula for the variation field. -/
theorem variationField_apply (F : 𝕜 → 𝕜 → M) (t : 𝕜) :
    variationField I F t = curveVelocity I (fun s ↦ F s t) 0 :=
  (rfl)

/-- The variation field as a function of the curve parameter: the unapplied form of
`variationField_apply`. -/
theorem variationField_def (F : 𝕜 → 𝕜 → M) :
    variationField I F = fun t ↦ curveVelocity I (fun s ↦ F s t) 0 :=
  (rfl)

/-- At a parameter where the curves of the family near `s = 0` all pass through the same point,
the variation field vanishes. -/
@[simp]
theorem variationField_eq_zero {t : 𝕜} (h : ∀ᶠ s in 𝓝 (0 : 𝕜), F s t = F 0 t) :
    variationField I F t = 0 := by
  rw [variationField_apply, curveVelocity_apply,
    Filter.EventuallyEq.mfderiv_eq (f := fun _ ↦ F 0 t) h, mfderiv_const]
  exact zero_apply _

/-- The variation field is the differential of the uncurried family in the direction of the
first parameter. -/
theorem variationField_eq_mfderiv {t : 𝕜}
    (hf : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, t)) :
    variationField I F t =
      mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, t) ((1 : 𝕜), (0 : 𝕜)) := by
  rw [variationField_apply, curveVelocity_eq_mfderiv_fst hf]

end Variation

/-! ### The velocity lift of a curve -/

variable (I) in
/-- **The velocity lift** of a curve to the tangent bundle: the curve `t ↦ (γ t, γ' t)`, with the
velocity taken within the parameter set `s`. It inherits the junk values of
`TauCeti.Manifold.curveVelocityWithin` where `γ` is not differentiable within `s`. -/
def curveVelocityLiftWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)

variable (I) in
/-- The velocity lift of a curve, with unrestricted velocity. This is the `s = Set.univ` case of
`TauCeti.Manifold.curveVelocityLiftWithin`. -/
def curveVelocityLift (γ : 𝕜 → M) : 𝕜 → TangentBundle I M :=
  curveVelocityLiftWithin I γ Set.univ

/-- The defining formula for the velocity lift. -/
theorem curveVelocityLiftWithin_apply (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    curveVelocityLiftWithin I γ s t =
      TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t) := (rfl)

/-- The defining formula for the unrestricted velocity lift. -/
theorem curveVelocityLift_apply (γ : 𝕜 → M) (t : 𝕜) :
    curveVelocityLift I γ t = TotalSpace.mk' E (γ t) (curveVelocity I γ t) := (rfl)

/-- The velocity lift taken within the whole parameter space is the unrestricted lift. -/
@[simp]
theorem curveVelocityLiftWithin_univ (γ : 𝕜 → M) :
    curveVelocityLiftWithin I γ Set.univ = curveVelocityLift I γ := (rfl)

/-- The velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLiftWithin_proj (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).proj = γ t := (rfl)

/-- The fibre component of the velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLiftWithin_snd (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).snd = curveVelocityWithin I γ s t := (rfl)

/-- The unrestricted velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLift_proj (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).proj = γ t := (rfl)

/-- The fibre component of the unrestricted velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLift_snd (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).snd = curveVelocity I γ t := (rfl)

/-- Two curves which agree within `s` near `t`, and at `t`, have the same velocity lift within
`s` at `t`. No differentiability is assumed; the velocities are compared as points of the tangent
bundle, since the two curves pass through `t` at propositionally equal points. -/
theorem _root_.Filter.EventuallyEq.curveVelocityLiftWithin_eq {δ : 𝕜 → M}
    (h : γ =ᶠ[𝓝[s] t] δ) (ht : γ t = δ t) :
    curveVelocityLiftWithin I γ s t = curveVelocityLiftWithin I δ s t := by
  have hv : curveVelocityWithin I γ s t =
      tangentSpaceCast I (δ t) (γ t) (curveVelocityWithin I δ s t) := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply, h.mfderivWithin_eq ht]
    rfl
  refine TotalSpace.ext ht ?_
  rw [curveVelocityLiftWithin_snd, curveVelocityLiftWithin_snd, hv]
  exact TauCeti.heq_tangentSpaceCast ht.symm _

variable
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 G H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {u : Set 𝕜}

/-- Applying the tangent map of a curve to the canonical unit tangent vector of its parameter
space gives its velocity lift. -/
theorem tangentMapWithin_unit_eq_curveVelocityLiftWithin {u : Set 𝕜} (t : 𝕜) :
    tangentMapWithin 𝓘(𝕜, 𝕜) I γ u
        (TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)) =
      curveVelocityLiftWithin I γ u t := by
  rw [curveVelocityLiftWithin_apply, curveVelocityWithin_apply]
  ext <;> simp only [tangentMapWithin_proj, tangentMapWithin_snd, heq_eq_eq]
  rw [NormedSpace.fromTangentSpace_symm_apply]

/-- Tangent maps carry the velocity lift within a parameter set to the velocity lift of the
image curve. This is the tangent-bundle form of the within-domain chain rule. -/
theorem tangentMap_curveVelocityLiftWithin
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ u t) :
    tangentMap I J f (curveVelocityLiftWithin I γ u t) =
      curveVelocityLiftWithin J (f ∘ γ) u t := by
  by_cases hu : UniqueMDiffWithinAt 𝓘(𝕜, 𝕜) u t
  · rw [← tangentMapWithin_unit_eq_curveVelocityLiftWithin,
      ← tangentMapWithin_unit_eq_curveVelocityLiftWithin, ← tangentMapWithin_univ,
      ← tangentMapWithin_comp_at _ hf.mdifferentiableWithinAt hγ
        (fun _ _ ↦ Set.mem_univ _) hu]
  · -- Without unique derivatives both velocities are the junk value `0`.
    have hu' : ¬ UniqueDiffWithinAt 𝕜 u t := fun h ↦ hu h.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu',
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu']
    exact TotalSpace.ext rfl (heq_of_eq (map_zero _))

/-- Tangent maps carry the unrestricted velocity lift of a differentiable curve to the velocity
lift of its image. -/
theorem tangentMap_curveVelocityLift
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    tangentMap I J f (curveVelocityLift I γ t) =
      curveVelocityLift J (f ∘ γ) t := by
  simpa only [curveVelocityLiftWithin_univ] using
    tangentMap_curveVelocityLiftWithin (u := Set.univ) hf hγ.mdifferentiableWithinAt

section IsManifold

variable [IsManifold I 1 M]

/-- **A curve in `TM` over the velocity of its base curve is a velocity lift.** If the velocity `w`
of a curve `z` in the tangent bundle at `t`, within a parameter set `s` with unique derivatives at
`t`, projects under the derivative of the bundle projection to the point `z t` itself, then `z t`
is the velocity within `s` of the base curve `r ↦ (z r).proj` at `t`. This holds along every
integral curve of a second-order vector field on `TM`. -/
theorem eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt {z : 𝕜 → TangentBundle I M} {s : Set 𝕜}
    {t : 𝕜} {w : TangentSpace I.tangent (z t)} (hs : UniqueDiffWithinAt 𝕜 s t)
    (hz : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I.tangent z s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLiftWithin I (fun r ↦ (z r).proj) s t := by
  have hvel : curveVelocityWithin I (fun r ↦ (z r).proj) s t = (z t).snd := by
    refine (curveVelocityWithin_map (f := π E (TangentSpace I))
      ((contMDiff_proj (TangentSpace I) (z t)).mdifferentiableAt (n := 1) one_ne_zero)
      hs hz.mdifferentiableWithinAt).trans ?_
    rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt hz hs, hw]
  rw [curveVelocityLiftWithin_apply, hvel]

/-- The all-time case of `TauCeti.Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt`: a
curve in `TM` whose velocity at `t` projects to `z t` is the velocity lift of its base curve at
`t`. -/
theorem eq_curveVelocityLift_of_hasMFDerivAt {z : 𝕜 → TangentBundle I M} {t : 𝕜}
    {w : TangentSpace I.tangent (z t)}
    (hz : HasMFDerivAt 𝓘(𝕜, 𝕜) I.tangent z t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hw : mfderiv I.tangent I (π E (TangentSpace I)) (z t) w = (z t).snd) :
    z t = curveVelocityLift I (fun s ↦ (z s).proj) t := by
  rw [← curveVelocityLiftWithin_univ]
  exact eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt uniqueDiffWithinAt_univ
    hz.hasMFDerivWithinAt hw

/-- The within-domain velocity lift of a curve that is `C^n` within a set with unique
manifold derivatives is `C^m` there when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin
    {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I n γ u t) (ht : t ∈ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffWithinAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u t := by
  let ι : 𝕜 → TangentBundle 𝓘(𝕜, 𝕜) 𝕜 := fun r ↦
    TotalSpace.mk' 𝕜 r ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) r).symm 1)
  have hι : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m ι t := by
    simp only [ι, NormedSpace.fromTangentSpace_symm_apply]
    exact contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have hcomp := (hγ.contMDiffWithinAt_tangentMapWithin (x₀ := ι t) ht hmn hu).comp t
    hι.contMDiffWithinAt (fun _ hr ↦ hr)
  exact hcomp.congr (fun r _ ↦
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) r).symm)
    (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) t).symm

/-- The within-domain velocity lift of a `C^n` curve is `C^m` on a domain with unique manifold
derivatives, when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.contMDiffOn_curveVelocityLiftWithin {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I n γ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u :=
  fun t ht ↦ (hγ t ht).contMDiffWithinAt_curveVelocityLiftWithin ht hmn hu

/-- The velocity lift of a curve that is `C^n` at a parameter is `C^m` there when
`m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) t := by
  simpa only [contMDiffWithinAt_univ, curveVelocityLiftWithin_univ] using
    hγ.contMDiffWithinAt.contMDiffWithinAt_curveVelocityLiftWithin (Set.mem_univ t) hmn
      uniqueMDiffOn_univ

/-- The velocity lift of a `C^n` curve is `C^m` when `m + 1 ≤ n`. -/
theorem _root_.ContMDiff.contMDiff_curveVelocityLift {m n : ℕ∞ω}
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I n γ) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLift I γ) :=
  fun _ ↦ hγ.contMDiffAt.contMDiffAt_curveVelocityLift hmn

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp) hu).continuousOn

/-- The velocity lift of a `C¹` curve is continuous on an open parameter set. The openness
ensures that the unrestricted velocity in `curveVelocityLift` agrees with the derivative within
the parameter set. -/
theorem _root_.ContMDiffOn.continuousOn_curveVelocityLift {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u) (hu : IsOpen u) :
    ContinuousOn (curveVelocityLift I γ) u := by
  refine (ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ hu.uniqueMDiffOn).congr
    fun t ht ↦ ?_
  rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
    curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht)]

/-- The unrestricted case of `ContMDiffOn.continuousOn_curveVelocityLift`. -/
theorem _root_.ContMDiff.continuous_curveVelocityLift
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I 1 γ) : Continuous (curveVelocityLift I γ) := by
  rw [← continuousOn_univ, ← curveVelocityLiftWithin_univ]
  exact ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ.contMDiffOn uniqueMDiffOn_univ

/-- **A curve gains one derivative over its velocity lift.**  A curve which is differentiable on
a parameter set with unique derivatives, and whose velocity lift within that set is `C^n` there,
is `C^(n + 1)` there. -/
theorem contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin {n : ℕ}
    [IsManifold I (n + 1) M] (hs : UniqueDiffOn 𝕜 s) (hγ : MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s)
    (hlift : ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s := by
  -- In the chart at `γ t₀`, the derivative of the chart reading of the curve is the fibre
  -- coordinate of its velocity lift in the tangent-bundle trivialization at `γ t₀`.
  intro t₀ ht₀
  let c := chartAt H (γ t₀)
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  let f := extChartAt I (γ t₀) ∘ γ
  -- the parameters of `s` at which the curve is still in the chart at `γ t₀`
  let s' := s ∩ γ ⁻¹' c.source
  have hnhds : ∀ r ∈ s', γ ⁻¹' c.source ∈ 𝓝[s] r := fun r hr ↦
    (hγ r hr.1).continuousWithinAt.preimage_mem_nhdsWithin (c.open_source.mem_nhds hr.2)
  have hs' : UniqueDiffOn 𝕜 s' := fun r hr ↦ (hs r hr.1).inter' (hnhds r hr)
  have hbase : ∀ r ∈ s', γ r ∈ e.baseSet := fun r hr ↦ by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hr.2
  -- the derivative of the chart reading is the fibre coordinate of the velocity lift
  have hderiv : ∀ r ∈ s',
      HasDerivWithinAt f (e (curveVelocityLiftWithin I γ s r)).2 s' r := by
    intro r hr
    rw [curveVelocityLiftWithin_apply,
      ← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) e (hbase r hr),
      TangentBundle.continuousLinearMapAt_trivializationAt hr.2]
    exact (hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hr.2)
      (hasMFDerivWithinAt_curveVelocityWithin (hγ r hr.1))).mono Set.inter_subset_left
  have hfibre : ContDiffOn 𝕜 n (fun r ↦ (e (curveVelocityLiftWithin I γ s r)).2) s' := by
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    intro r hr
    have hsource : curveVelocityLiftWithin I γ s r ∈ e.source :=
      e.mem_source.2 (hbase r hr)
    exact ((e.contMDiffWithinAt_iff hsource).1 (hlift r hr.1)).2.contDiffWithinAt.mono
      Set.inter_subset_left
  have hf : ContDiffOn 𝕜 (n + 1) f s' :=
    (contDiffOn_succ_iff_derivWithin hs').2 ⟨fun r hr ↦ (hderiv r hr).differentiableWithinAt,
      by simp, hfibre.congr fun r hr ↦ (hderiv r hr).derivWithin (hs' r hr)⟩
  rw [contMDiffWithinAt_iff_target_of_mem_source (mem_chart_source H (γ t₀))]
  refine ⟨(hγ t₀ ht₀).continuousWithinAt, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  exact (contDiffWithinAt_inter' (hnhds t₀ ⟨ht₀, mem_chart_source H (γ t₀)⟩)).1
    (hf t₀ ⟨ht₀, mem_chart_source H (γ t₀)⟩)

/-- **Regularity of a curve through its velocity lift.**  On a parameter set with unique
derivatives, a curve is `C^(n + 1)` exactly when it is differentiable and its velocity lift is
`C^n`. -/
theorem contMDiffOn_succ_iff_contMDiffOn_curveVelocityLiftWithin {n : ℕ}
    [IsManifold I (n + 1) M] (hs : UniqueDiffOn 𝕜 s) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I (n + 1) γ s ↔
      MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s ∧
        ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent n (curveVelocityLiftWithin I γ s) s :=
  ⟨fun hγ ↦ ⟨hγ.mdifferentiableOn (by simp),
      hγ.contMDiffOn_curveVelocityLiftWithin le_rfl hs.uniqueMDiffOn⟩,
    fun h ↦ contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin hs h.1 h.2⟩

end IsManifold

end TauCeti.Manifold

namespace TauCeti.Manifold

open Set

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {γ : ℝ → N} {p : N} {a t : ℝ}

/-- A real curve that is constant on the half-line `Iic a` has zero manifold derivative at every
time before `a`. -/
theorem mfderiv_eq_zero_of_eqOn_Iic (h : EqOn γ (fun _ => p) (Iic a)) (ht : t < a) :
    mfderiv 𝓘(ℝ, ℝ) I γ t = 0 :=
  ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) p t).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds ht] with s hs using h (mem_Iic.2 hs.le))).mfderiv

/-- A real curve that is constant on the half-line `Ici a` has zero manifold derivative at every
time after `a`. -/
theorem mfderiv_eq_zero_of_eqOn_Ici (h : EqOn γ (fun _ => p) (Ici a)) (ht : a < t) :
    mfderiv 𝓘(ℝ, ℝ) I γ t = 0 :=
  ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) p t).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs using h (mem_Ici.2 hs.le))).mfderiv

/-- Glue real curves meeting at `c` whose derivatives follow the same dependent family of
continuous linear maps. No equation of motion or separation hypothesis is needed. -/
theorem hasMFDerivAt_if_le {f g : ℝ → N} {c u : ℝ}
    {L : (r : ℝ) → (y : N) → TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace I y}
    (hfg : f c = g c)
    (hf : u ≤ c → HasMFDerivAt 𝓘(ℝ, ℝ) I f u (L u (f u)))
    (hg : c ≤ u → HasMFDerivAt 𝓘(ℝ, ℝ) I g u (L u (g u))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ if r ≤ c then f r else g r) u
      (L u (if u ≤ c then f u else g u)) := by
  have hcast (r : ℝ) {p q : N} (hpq : p = q) :
      (tangentSpaceCast I p q : TangentSpace I p →L[ℝ] TangentSpace I q) ∘L L r p =
        L r q := by
    subst q
    rfl
  rcases lt_trichotomy u c with h | h | h
  · exact ((hf h.le).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun r hr ↦ ite_eq_left hr.le)).congr_mfderiv
        (hcast u (ite_eq_left h.le).symm)
  · subst u
    have h₁ := (hf le_rfl).hasMFDerivWithinAt (s := Iic c)
    have h₂ := (hg le_rfl).hasMFDerivWithinAt (s := Ici c)
    have h₁' := h₁.congr_mono (f₁ := fun r ↦ if r ≤ c then f r else g r) (t := Iic c)
      (fun r hr ↦ ite_eq_left hr) (ite_eq_left le_rfl) Subset.rfl
    have h₂' := h₂.congr_mono (f₁ := fun r ↦ if r ≤ c then f r else g r) (t := Ici c)
      (fun r hr ↦ by
        split_ifs with h
        · exact (le_antisymm h hr) ▸ hfg
        · rfl)
      ((ite_eq_left le_rfl).trans hfg) Subset.rfl
    have hleft := h₁'.congr_mfderiv (hcast c (ite_eq_left le_rfl).symm)
    have hright := h₂'.congr_mfderiv
      (hcast c ((ite_eq_left le_rfl).trans hfg).symm)
    exact (hleft.union hright).hasMFDerivAt
      (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · exact ((hg h.le).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun r hr ↦ ite_eq_right (not_le.mpr hr))).congr_mfderiv
        (hcast u (ite_eq_right (not_le.mpr h)).symm)

/-- **Velocities at a differentiable junction.** Let `δ` and `γ` be real curves which meet at the
parameter `c` and are differentiable there. If the curve which follows `δ` up to `c` and `γ`
after `c` is differentiable at `c`, then `δ` and `γ` have the same velocity at `c`: their
velocity lifts at `c` are the same point of the tangent bundle. -/
theorem curveVelocityLift_eq_of_mdifferentiableAt_if_le {δ : ℝ → N} {c : ℝ}
    (hjoin : δ c = γ c) (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) I δ c)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ c)
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ if t ≤ c then δ t else γ t) c) :
    curveVelocityLift I δ c = curveVelocityLift I γ c := by
  set η : ℝ → N := fun t ↦ if t ≤ c then δ t else γ t
  have hηc : η c = δ c := ite_eq_left le_rfl
  have hL : η =ᶠ[𝓝[Iic c] c] δ := eventually_nhdsWithin_of_forall fun _ ht ↦ ite_eq_left ht
  have hR : η =ᶠ[𝓝[Ici c] c] γ := eventually_nhdsWithin_of_forall fun t ht ↦ by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | hlt
    · exact hηc.trans hjoin
    · exact ite_eq_right hlt.not_ge
  have hlift {β : ℝ → N} {u : Set ℝ} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) I β c)
      (hu : UniqueDiffWithinAt ℝ u c) :
      curveVelocityLiftWithin I β u c = curveVelocityLift I β c := by
    rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
      curveVelocityWithin_subset (subset_univ u) hu hβ.mdifferentiableWithinAt,
      curveVelocityWithin_univ]
  calc curveVelocityLift I δ c = curveVelocityLiftWithin I δ (Iic c) c :=
        (hlift hδ (uniqueDiffWithinAt_Iic c)).symm
    _ = curveVelocityLiftWithin I η (Iic c) c := (hL.curveVelocityLiftWithin_eq hηc).symm
    _ = curveVelocityLiftWithin I η (Ici c) c := by
        rw [hlift hη (uniqueDiffWithinAt_Iic c), hlift hη (uniqueDiffWithinAt_Ici c)]
    _ = curveVelocityLiftWithin I γ (Ici c) c := hR.curveVelocityLiftWithin_eq (hηc.trans hjoin)
    _ = curveVelocityLift I γ c := hlift hγ (uniqueDiffWithinAt_Ici c)

end TauCeti.Manifold

end

namespace HasMFDerivWithinAt

open TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

/-- Reading a curve in a fixed extended chart converts its within-set velocity to its
coordinate expression. This includes derivatives at interval endpoints. -/
theorem hasDerivWithinAt_extChartAt_comp
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivWithinAt ((extChartAt I x) ∘ γ)
      (tangentCoordChange I (γ t) x (γ t) w) s t := by
  replace hsrc := extChartAt_source I x ▸ hsrc
  have hderiv := TauCeti.Manifold.hasDerivWithinAt_comp_curve
    (mdifferentiableAt_extChartAt (I := I) hsrc) hγ
  convert hderiv using 1
  simp only [mvfderiv]
  rw [(hasMFDerivAt_extChartAt (I := I) hsrc).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

end HasMFDerivWithinAt

namespace HasMFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {t : 𝕜}

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {c : 𝕜 → M × M'}
  {v : TangentSpace (I.prod I') (c t)}

/-- The first component of a curve in a product moves with the first component of its
velocity. -/
theorem fst_curve
    (hc : HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod I') c t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I (Prod.fst ∘ c) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1) :=
  -- Both derivatives send `r` to `r • v.1`, read in `E`.
  ((hasMFDerivAt_fst (c t)).comp t hc).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- The second component of a curve in a product moves with the second component of its
velocity. -/
theorem snd_curve
    (hc : HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod I') c t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I' (Prod.snd ∘ c) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2) :=
  -- Both derivatives send `r` to `r • v.2`, read in `E'`.
  ((hasMFDerivAt_snd (c t)).comp t hc).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- A curve in a product whose components move with the two components of `v` within `s` moves
with velocity `v` within `s`. -/
theorem _root_.HasMFDerivWithinAt.prodMk_curve {f : 𝕜 → M} {g : 𝕜 → M'} {s : Set 𝕜}
    {v : TangentSpace (I.prod I') (f t, g t)}
    (hf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I f s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1))
    (hg : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I' g s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2)) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (I.prod I') (fun u ↦ (f u, g u)) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v) :=
  -- Both derivatives send `r` to `r • v`, read componentwise in `E × E'`.
  (hf.prodMk hg).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- A curve in a product whose components move with the two components of `v` moves with
velocity `v`. -/
theorem prodMk_curve {f : 𝕜 → M} {g : 𝕜 → M'} {v : TangentSpace (I.prod I') (f t, g t)}
    (hf : HasMFDerivAt 𝓘(𝕜, 𝕜) I f t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1))
    (hg : HasMFDerivAt 𝓘(𝕜, 𝕜) I' g t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod I') (fun s ↦ (f s, g s)) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v) :=
  -- Both derivatives send `r` to `r • v`, read componentwise in `E × E'`.
  (hf.prodMk hg).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

end Prod

/-- A curve with velocity `w` at time `t`, read in any fixed extended chart containing its value,
has velocity the coordinate expression of `w` in that chart. For an integral curve this says
that, read in the chart, it solves the coordinate equation of the field. -/
theorem hasDerivAt_extChartAt_comp [IsManifold I 1 M] {γ : 𝕜 → M} {x : M}
    {w : TangentSpace I (γ t)} (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivAt ((extChartAt I x) ∘ γ) (tangentCoordChange I (γ t) x (γ t) w) t :=
  (hγ.hasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp hsrc).hasDerivAt Filter.univ_mem

end HasMFDerivAt

namespace TauCeti.Manifold

open Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- Every tangent vector at an interior point is the velocity of a curve which is `C^n`
near the prescribed parameter, for every `n`, including `n = 0`: the curve is a line read
through the inverse chart at `p`. No completeness or metric is required. -/
theorem exists_contMDiffAt_curveVelocity_eq (p : M) (hp : I.IsInteriorPoint p)
    (v : TangentSpace I p) (t : 𝕜) :
    ∃ γ : 𝕜 → M, γ t = p ∧ ContMDiffAt 𝓘(𝕜, 𝕜) I n γ t ∧
      curveVelocity I γ t = v := by
  let c := extChartAt I p
  have htarget : c.target ∈ 𝓝 (c p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp)
  -- Use the model-space instances for the chart line, rather than the fibre instances.
  let v' : E := v
  let l : 𝕜 → E := fun r ↦ c p + (r - t) • v'
  have hl (m : ℕ∞ω) : ContDiff 𝕜 m l := contDiff_const.add ((contDiff_id.sub contDiff_const).smul
    contDiff_const)
  have hlt : l t = c p := by simp [l]
  -- The curve is `C^m` for every `m`; `m = n` is the claim and `m = 1` gives its velocity.
  have hγ (m : ℕ∞ω) : ContMDiffAt 𝓘(𝕜, 𝕜) I m (c.symm ∘ l) t :=
    (hlt ▸ (contMDiffWithinAt_extChartAt_symm_target_self p).contMDiffAt htarget).comp t
      (hl m).contMDiff.contMDiffAt
  have hγt : (c.symm ∘ l) t = p := by simp [Function.comp_apply, hlt, c]
  refine ⟨c.symm ∘ l, hγt, hγ n, ?_⟩
  have heq : c ∘ (c.symm ∘ l) =ᶠ[𝓝 t] l := by
    filter_upwards [(hl 0).continuous.continuousAt.preimage_mem_nhds
      (hlt ▸ htarget)] with r hr
    exact c.right_inv hr
  have hderiv : HasDerivAt l v' t := by
    simpa only [l, Pi.add_apply, id_eq, zero_add, one_smul] using
      (hasDerivAt_const t (c p)).fun_add
      (((hasDerivAt_id t).sub_const t).smul_const v')
  have hchart := hasDerivAt_extChartAt_comp_curve
    (hasMFDerivAt_curveVelocity ((hγ 1).mdifferentiableAt one_ne_zero))
  rw [hγt] at hchart
  exact hchart.unique (hderiv.congr_of_eventuallyEq heq)

/-- **The velocity lift in a tangent-bundle chart.** A curve `c` differentiable at `t`, with `c t`
in the source of the extended chart `ψ` at `w₀.proj`, has velocity lift with coordinates
`(ψ (c t), (ψ ∘ c)'(t))` in the tangent-bundle chart at `w₀`. -/
theorem extChartAt_tangent_curveVelocityLift [IsManifold I 1 M] {c : 𝕜 → M} {t : 𝕜}
    (hc : MDifferentiableAt 𝓘(𝕜, 𝕜) I c t) (w₀ : TangentBundle I M)
    (hsrc : c t ∈ (extChartAt I w₀.proj).source) :
    extChartAt I.tangent w₀ (curveVelocityLift I c t) =
      (extChartAt I w₀.proj (c t), deriv (extChartAt I w₀.proj ∘ c) t) := by
  rw [((hasMFDerivAt_curveVelocity hc).hasDerivAt_extChartAt_comp hsrc).deriv]
  refine Prod.ext ?_ ?_
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_fst,
      TangentBundle.coe_chartAt_fst, curveVelocityLift_proj]
  · simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
      modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd, curveVelocityLift_proj,
      curveVelocityLift_snd]

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Integral curves through their velocity.** A curve is an integral curve of `v` exactly when
it is differentiable at every time `t` with velocity `v (γ t)`. -/
theorem isMIntegralCurve_iff_curveVelocity_eq {γ : ℝ → M} {v : (x : M) → TangentSpace I x} :
    IsMIntegralCurve γ v ↔ ∀ t, MDifferentiableAt 𝓘(ℝ) I γ t ∧ curveVelocity I γ t = v (γ t) := by
  refine ⟨fun hγ t ↦ ⟨(hγ t).mdifferentiableAt, ?_⟩, fun h t ↦ ?_⟩
  · simpa only [curveVelocityWithin_univ] using
      curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t).hasMFDerivWithinAt
        uniqueDiffWithinAt_univ
  · rw [← (h t).2]
    exact hasMFDerivAt_curveVelocity (h t).1

section ExtChartAtSymm

variable [IsManifold I 1 M] {x : M}

/-- **The chain rule for the inverse extended chart along a curve.** A curve `γ` in the model space
which has derivative `d` at `t` within `J`, passes through the target of the extended chart at `x`
at time `t` and lies in the range of the model eventually within `J`, is carried by the inverse
chart to a curve in `M` whose velocity at `t` within `J` is the image of `d` under the derivative
of the inverse chart. -/
theorem hasMFDerivWithinAt_extChartAt_symm_comp {γ : ℝ → E} {d : E} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ (extChartAt I x).target) (hrange : ∀ᶠ s in 𝓝[J] t, γ s ∈ Set.range I)
    (hγ : HasDerivWithinAt γ d J t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s ↦ (extChartAt I x).symm (γ s)) J t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (γ t) d)) := by
  refine (hasMFDerivWithinAt_inter' hrange).1 ?_
  have hγ' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (J ∩ {s | γ s ∈ Set.range I}) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight d) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (hγ.hasFDerivWithinAt.mono Set.inter_subset_left)
  exact ((mdifferentiableWithinAt_extChartAt_symm ht).hasMFDerivWithinAt.comp t hγ'
    fun _ hs ↦ hs.2).congr_mfderiv
    (ContinuousLinearMap.comp_toSpanSingleton
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (γ t)) d)

/-- A straight segment `s ↦ c + s • d` in the chart, at a time `t` at which it is in the interior
of the chart target, is differentiable in the manifold with derivative the image of `d` under the
derivative of the inverse chart. This is the unrestricted case of
`TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp` for the segment. -/
theorem hasMFDerivAt_extChartAt_symm_add_smul {c d : E} {t : ℝ}
    (ht : (extChartAt I x).target ∈ 𝓝 (c + t • d)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ (extChartAt I x).symm (c + s • d)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (c + t • d) d)) := by
  have hseg : HasDerivAt (fun s : ℝ ↦ c + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add c
  refine hasMFDerivWithinAt_univ.1 ?_
  exact hasMFDerivWithinAt_extChartAt_symm_comp (mem_of_mem_nhds ht)
    (eventually_nhdsWithin_of_eventually_nhds
      ((hseg.continuousAt.eventually_mem ht).mono fun _ hs ↦ extChartAt_target_subset_range x hs))
    hseg.hasDerivWithinAt

end ExtChartAtSymm

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E}

/-- The native velocity of a curve in an open subset, read in ambient tangent coordinates,
is the ordinary within derivative of its coordinate curve. -/
theorem fromTangentSpace_curveVelocityWithin {γ : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, E) γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    NormedSpace.fromTangentSpace (γ t).val
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) (γ t) (curveVelocityWithin 𝓘(ℝ, E) γ s t)) =
        derivWithin (fun r ↦ (γ r).val) s t := by
  have h := curveVelocityWithin_map (f := (Subtype.val : U → E))
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hs hγ
  rw [curveVelocityWithin_eq_derivWithin, mfderiv_subtype_val] at h
  exact congrArg (NormedSpace.fromTangentSpace (γ t).val) h.symm

section ProductVelocityWithin

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

/-- The velocity of a product curve is the pair of the velocities within the same parameter set. -/
theorem tangentSpaceProdEquiv_curveVelocityWithin_prod
    {γ : 𝕜 → M} {δ : 𝕜 → N} {s : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t)
    (hδ : MDifferentiableWithinAt 𝓘(𝕜) J δ s t) :
    tangentSpaceProdEquiv (γ t, δ t)
      (curveVelocityWithin (I.prod J) (fun r ↦ (γ r, δ r)) s t) =
      (curveVelocityWithin I γ s t, curveVelocityWithin J δ s t) := by
  by_cases hs : UniqueDiffWithinAt 𝕜 s t
  · rw [tangentSpaceProdEquiv_apply (I := I) (J := J)]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
      ((hasMFDerivWithinAt_curveVelocityWithin hγ).prodMk_curve
        (I := I) (I' := J) (f := γ) (g := δ)
        (v := (curveVelocityWithin I γ s t, curveVelocityWithin J δ s t))
        (hasMFDerivWithinAt_curveVelocityWithin hδ)) hs
  · simp only [curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs, map_zero]
    exact Prod.mk_zero_zero.symm

end ProductVelocityWithin

end TauCeti.Manifold


namespace TauCeti.Manifold

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two curves with the same value in the extended chart target and the same derivative
have equal manifold velocities after composition with the inverse chart, provided both
curves stay locally in the model range. -/
theorem _root_.HasDerivAt.curveVelocity_extChartAt_symm_comp_eq_of_hasDerivAt
    {P Q : ℝ → E} {x : ℝ} {a : M} {v : E}
    (hP : HasDerivAt P v x) (hQ : HasDerivAt Q v x) (hvalue : P x = Q x)
    (htarget : P x ∈ (extChartAt I a).target)
    (hPrange : ∀ᶠ z in 𝓝 x, P z ∈ range I)
    (hQrange : ∀ᶠ z in 𝓝 x, Q z ∈ range I) :
    curveVelocity I ((extChartAt I a).symm ∘ P) x =
      curveVelocity I ((extChartAt I a).symm ∘ Q) x := by
  have hp := hasMFDerivWithinAt_extChartAt_symm_comp (J := univ) htarget
    (by simpa only [nhdsWithin_univ] using hPrange) hP.hasDerivWithinAt
  have hq := hasMFDerivWithinAt_extChartAt_symm_comp (J := univ)
    (hvalue ▸ htarget) (by simpa only [nhdsWithin_univ] using hQrange) hQ.hasDerivWithinAt
  have hpv := curveVelocityWithin_eq_of_hasMFDerivWithinAt hp uniqueDiffWithinAt_univ
  have hqv := curveVelocityWithin_eq_of_hasMFDerivWithinAt hq uniqueDiffWithinAt_univ
  rw [← hvalue] at hqv
  simpa only [curveVelocityWithin_univ, Function.comp_def] using hpv.trans hqv.symm

end TauCeti.Manifold
