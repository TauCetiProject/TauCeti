/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Slice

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

* `TauCeti.Manifold.hasMFDerivWithinAt_comp_curve`: a differentiable map between manifolds carries
  a curve with velocity `v` to a curve whose velocity is the image of `v` under the differential,
  with `TauCeti.Manifold.hasMFDerivAt_comp_curve` its unrestricted case and
  `TauCeti.Manifold.hasMFDerivAt_comp_curve_of_eq` its form with the base point given by an
  equation.
* `TauCeti.Manifold.hasDerivWithinAt_comp_curve`: the chain rule
  `(g ∘ γ)' (t) = d g (γ t) (γ' t)` for a function `g` from the manifold to a normed space,
  with `TauCeti.Manifold.hasDerivAt_comp_curve` its unrestricted case.
* `TauCeti.Manifold.hasMFDerivWithinAt_curve_iff`: a curve has a given velocity within a
  parameter set exactly when it is continuous there and its reading in the chart centred at the
  current point has that velocity as its derivative, with
  `TauCeti.Manifold.hasMFDerivAt_curve_iff` its unrestricted case.
* `TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq`: every tangent vector on a
  manifold interior point is realized by a curve of the given regularity at the given parameter.
* `TauCeti.Manifold.exists_contMDiff_curveVelocity_eq`: every tangent vector at an interior
  point is the velocity of a curve which is `C^n` on all of `ℝ`, on a `C^n` manifold.
* `TauCeti.Manifold.tangentSpaceOpenEquiv_curveVelocityWithin`,
  `TauCeti.Manifold.tangentSpaceOpenEquiv_curveVelocity`,
  `TauCeti.Manifold.fromTangentSpace_curveVelocityWithin`, and
  `TauCeti.Manifold.fromTangentSpace_curveVelocity`: the velocity of a curve in an open
  submanifold (or an open subset of a normed space) is the velocity (or derivative) of its ambient
  curve.
* `TauCeti.Manifold.curveVelocityWithin` and `TauCeti.Manifold.curveVelocity`: the velocity of a
  curve within a parameter set and its unrestricted case, computed by
  `TauCeti.Manifold.curveVelocityWithin_apply` and `TauCeti.Manifold.curveVelocity_apply` and
  related by `TauCeti.Manifold.curveVelocityWithin_univ`; for a curve in a normed space they are
  its derivatives (`TauCeti.Manifold.curveVelocityWithin_eq_derivWithin`).  Where the derivative
  within `s` is not unique the velocity is `0`
  (`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt`), as it is where the
  curve is not differentiable
  (`TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt`,
  `TauCeti.Manifold.curveVelocity_eq_zero_of_not_mdifferentiableAt`; conversely
  `TauCeti.Manifold.mdifferentiableWithinAt_of_curveVelocityWithin_ne_zero` and
  `TauCeti.Manifold.mdifferentiableAt_of_curveVelocity_ne_zero`),
  `TauCeti.Manifold.mfderivWithin_eq_smulRight_curveVelocityWithin` and
  `TauCeti.Manifold.mfderiv_eq_smulRight_curveVelocity` express the derivative of a curve as
  `smulRight` of its velocity, and `TauCeti.Manifold.curveVelocityWithin_map` is the chain rule for
  the velocity of an image curve.
* `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin`,
  `TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt`,
  `TauCeti.Manifold.hasMFDerivAt_curveVelocity`, and
  `TauCeti.Manifold.curveVelocity_eq_of_hasMFDerivAt`: the two directions relating the named
  velocity to `HasMFDerivWithinAt` and `HasMFDerivAt` witnesses.
* `TauCeti.Manifold.injective_mfderivWithin_iff_curveVelocityWithin_ne_zero` and
  `TauCeti.Manifold.injective_mfderiv_iff_curveVelocity_ne_zero`: the derivative of a curve is
  injective exactly when its velocity is nonzero.
* `TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq`: a curve is an integral curve of a
  vector field exactly when it is differentiable with velocity given by the field at every time.
* `TauCeti.Manifold.curveVelocityWithin_subset`,
  `TauCeti.Manifold.curveVelocityWithin_Icc_eq_of_subset`, and
  `TauCeti.Manifold.curveVelocityWithin_comp`: velocity is unchanged by restriction (in particular
  between a subinterval `[c, d] ⊆ [a, b]` and `[a, b]`, with differentiability needed only at an
  endpoint of `[c, d]` lying in `(a, b)`) and obeys the
  chain rule under reparametrization, with `MDifferentiableAt.curveVelocity_comp_mfderiv` for a
  curve through a normed space, `TauCeti.Manifold.curveVelocity_comp` for scalar
  reparametrizations, and `TauCeti.Manifold.curveVelocity_comp_const_add_smul` for affine
  reparametrizations. `MDifferentiableAt.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero` is the
  velocity of a family `f : F → M → N` along a curve of parameters at a fixed point.
* `Filter.EventuallyEq.curveVelocity_eq`: the velocity of a curve depends only on its germ, and
  `Filter.EventuallyEq.curveVelocityWithin_eq`: the velocity within `s` depends only on its value
  and its germ within `s`. By `TauCeti.Manifold.curveVelocityWithin_congr_set`, it also depends
  only on the germ of the set.
* `Function.Periodic.curveVelocity_add`: the velocity of a periodic curve is periodic.
* `MDifferentiable.apply_eq_of_curveVelocity_eq_zero` and
  `Function.Periodic.apply_eq_of_curveVelocity_eq_zero`: a differentiable real curve whose velocity
  vanishes everywhere, or a periodic one whose velocity vanishes on one period, is constant.
* `TauCeti.Manifold.curveVelocity_eq_mfderiv_snd` and
  `TauCeti.Manifold.curveVelocity_eq_mfderiv_fst`: the two partial velocities of a two-parameter
  family are the differential of the uncurried family in the coordinate
  directions, and `TauCeti.Manifold.hasMFDerivAt_apply_fst` gives the corresponding derivative
  of the curve `q ↦ w (q, t)` of a map `w : 𝕜 × F → M`.
* `TauCeti.Manifold.curveVelocity_apply_curve`: the velocity of a curve `u ↦ f u (γ u)` carried by
  a moving family is the velocity of the family plus the image of the velocity of `γ`.
* `TauCeti.Manifold.mfderiv_comp_snd_apply_mk_zero` and
  `TauCeti.Manifold.mfderiv_comp_snd_apply_zero_one`: the differential of a map `(a, b) ↦ x b`
  vanishes on `(v, 0)` and, for a curve `x`, evaluates to its velocity on `(0, 1)`.
* `TauCeti.Manifold.mfderiv_comp_fst_apply_one_zero` and
  `TauCeti.Manifold.mfderiv_comp_fst_apply_zero_mk`: the differential of a map `(a, b) ↦ x a`
  vanishes on `(0, v)` and, for a curve `x`, evaluates to its velocity on `(1, 0)`.
* `TauCeti.Manifold.mfderiv_apply_mk_zero_eq_zero_of_apply_eq` and
  `TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero`: a map `w : F' × F → M` locally
  constant along a slice `F' × {t}` has zero derivative in the directions of `F'` (no
  differentiability needed); conversely, for `F' = ℝ` and on a `C¹` manifold, a map which is
  differentiable as a map on the product at every point of the line `ℝ × {t}`, and whose
  differential there kills `(1, 0)`, is constant on that line.
* `HasMFDerivWithinAt.fst_curve`, `HasMFDerivWithinAt.snd_curve`, `HasMFDerivAt.fst_curve`, and
  `HasMFDerivAt.snd_curve`: the components of a curve in a product move with the components of its
  velocity, and `HasMFDerivWithinAt.prodMk_curve` and `HasMFDerivAt.prodMk_curve` are the converse.
* `HasMFDerivWithinAt.hasDerivWithinAt_extChartAt_comp` and
  `HasMFDerivAt.hasDerivAt_extChartAt_comp`: a curve read in any fixed extended chart containing
  its value has the coordinate expression of its velocity as velocity.
* `TauCeti.Manifold.variationField`: the variation field `V(t) = ∂F/∂s (0, t)` of a two-parameter
  family `F : 𝕜 → 𝕜 → M`, the transverse velocity at `s = 0`; it vanishes where the curves near
  `s = 0` share a point (`TauCeti.Manifold.variationField_eq_zero`) and is the differential of the
  uncurried family in the first coordinate direction (`TauCeti.Manifold.variationField_eq_mfderiv`).
* `TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve`: reading the curve in the chart
  centred at the current point differentiates it to the velocity itself, with
  `TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve` its unrestricted case and
  `TauCeti.Manifold.derivWithin_extChartAt_comp_curve` its form for the named velocity.
* `TauCeti.Manifold.curveVelocityWithin_chartInverse_eq` and
  `TauCeti.Manifold.curveVelocity_chartInverse_eq`: a model-space curve through the chart centre
  staying in the model range retains its velocity when carried back through the inverse chart.
* `TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve`: for a `C²` curve, the
  second within-derivative of its reading in the chart at `γ t` is a genuine derivative of the
  first one.
* `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Iic` and
  `TauCeti.Manifold.mfderiv_eq_zero_of_eqOn_Ici`: a real curve constant on a closed half-line has
  zero manifold derivative in the interior of that half-line.
* `TauCeti.Manifold.hasMFDerivAt_if_le`: curves meeting at an endpoint glue differentiably when
  their one-sided derivatives follow the same dependent family of continuous linear maps.
* `TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp`: the chain rule for the inverse
  extended chart along a curve in the model space, with
  `TauCeti.Manifold.hasMFDerivAt_extChartAt_symm_add_smul` its unrestricted case for a straight
  segment, and `HasDerivWithinAt.curveVelocityWithin_extChartAt_symm_comp` and
  `HasDerivAt.curveVelocity_extChartAt_symm_comp` its velocity form.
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

section Map

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}

/-- **The chain rule for the image of a curve.** If `f` is a map between manifolds which is
differentiable at `γ t`, and the curve `γ` has velocity `w` at `t` within the parameter set `s`,
then `f ∘ γ` has velocity `df (γ t) w` there. -/
theorem hasMFDerivWithinAt_comp_curve (hf : MDifferentiableAt I J f (γ t))
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) J (f ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I J f (γ t) w)) :=
  (hf.hasMFDerivAt.comp_hasMFDerivWithinAt t hγ).congr_mfderiv
    (ContinuousLinearMap.comp_toSpanSingleton (mfderiv I J f (γ t)) w)

/-- The unrestricted case of `TauCeti.Manifold.hasMFDerivWithinAt_comp_curve`. -/
theorem hasMFDerivAt_comp_curve (hf : MDifferentiableAt I J f (γ t))
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) J (f ∘ γ) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I J f (γ t) w)) :=
  hasMFDerivWithinAt_univ.mp (hasMFDerivWithinAt_comp_curve hf hγ.hasMFDerivWithinAt)

/-- The chain rule `TauCeti.Manifold.hasMFDerivAt_comp_curve` with the base point `x = γ t` given by
an equation. The velocity `v` is a tangent vector at `x`; since `x = γ t`, the hypothesis reads it
as a tangent vector at `γ t`, and the conclusion reads its image as one at `f (γ t)`. Both readings
are the identity of the model space. -/
theorem hasMFDerivAt_comp_curve_of_eq {x : M} (hx : γ t = x) {v : TangentSpace I x}
    (hf : MDifferentiableAt I J f x)
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) J (f ∘ γ) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I J f x v)) := by
  subst hx
  exact hasMFDerivAt_comp_curve hf hγ

end Map

/-- **The chain rule along a curve.** If `g` is a normed-space-valued function which is
differentiable at `γ t`, and the curve `γ` has velocity `w` at `t` within the parameter set `s`,
then `g ∘ γ` has derivative `d g (γ t) w` there.  The velocity is presented as in Mathlib's
integral-curve API, as the value of the manifold derivative on the unit tangent vector. -/
theorem hasDerivWithinAt_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    HasDerivWithinAt (g ∘ γ) (mvfderiv I g (γ t) w) s t := by
  have hmf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, F) (g ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv I 𝓘(𝕜, F) g (γ t) w)) :=
    hasMFDerivWithinAt_comp_curve hg hγ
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

/-- Where a curve is not differentiable within `s`, its velocity within `s` has the junk value
`0`. -/
theorem curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt
    (h : ¬MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) : curveVelocityWithin I γ s t = 0 := by
  rw [curveVelocityWithin_apply, mfderivWithin_zero_of_not_mdifferentiableWithinAt h]
  exact zero_apply _

/-- A curve with nonzero velocity within `s` at `t` is differentiable within `s` there. -/
theorem mdifferentiableWithinAt_of_curveVelocityWithin_ne_zero
    (h : curveVelocityWithin I γ s t ≠ 0) : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t :=
  not_imp_comm.1 curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt h

/-- The unrestricted velocity is the unrestricted derivative evaluated at the unit tangent
vector. -/
theorem curveVelocity_apply : curveVelocity I γ t = mfderiv 𝓘(𝕜, 𝕜) I γ t (1 : 𝕜) := by
  rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ]

/-- Where a curve is not differentiable, its velocity has the junk value `0`. -/
theorem curveVelocity_eq_zero_of_not_mdifferentiableAt
    (h : ¬MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) : curveVelocity I γ t = 0 :=
  curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt
    (mt mdifferentiableWithinAt_univ.mp h)

/-- A curve with nonzero velocity at `t` is differentiable there. -/
theorem mdifferentiableAt_of_curveVelocity_ne_zero (h : curveVelocity I γ t ≠ 0) :
    MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t :=
  not_imp_comm.1 curveVelocity_eq_zero_of_not_mdifferentiableAt h

/-- The derivative within `s` of a curve is the continuous linear map
`c ↦ c • curveVelocityWithin I γ s t`, written as `smulRight`, the form in which Mathlib's
integral-curve API presents a velocity. No differentiability is needed. -/
theorem mfderivWithin_eq_smulRight_curveVelocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    mfderivWithin 𝓘(𝕜, 𝕜) I γ s t = (1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocityWithin I γ s t) :=
  -- Reducing to the value at `1` needs `TangentSpace 𝓘(𝕜, 𝕜) t` to unfold to `𝕜`.
  ContinuousLinearMap.ext_ring (one_smul 𝕜 _).symm

/-- The derivative of a curve is the continuous linear map `c ↦ c • curveVelocity I γ t`, written
as `smulRight`, the form in which Mathlib's integral-curve API presents a velocity. No
differentiability is needed. -/
theorem mfderiv_eq_smulRight_curveVelocity (γ : 𝕜 → M) (t : 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜) I γ t = (1 : 𝕜 →L[𝕜] 𝕜).smulRight (curveVelocity I γ t) := by
  simpa only [mfderivWithin_univ, curveVelocityWithin_univ] using
    mfderivWithin_eq_smulRight_curveVelocityWithin (I := I) γ Set.univ t

/-- The derivative within `s` of a curve sends a scalar `c` to `c` times its velocity within
`s`. -/
theorem mfderivWithin_apply_eq_smul_curveVelocityWithin (c : 𝕜) :
    mfderivWithin 𝓘(𝕜, 𝕜) I γ s t c = c • curveVelocityWithin I γ s t := by
  rw [mfderivWithin_eq_smulRight_curveVelocityWithin]
  -- On `TangentSpace 𝓘(𝕜, 𝕜) t`, the scalar identity map is `id`.
  rfl

/-- The derivative of a curve sends a scalar `c` to `c` times the velocity. -/
theorem mfderiv_apply_eq_smul_curveVelocity (c : 𝕜) :
    mfderiv 𝓘(𝕜, 𝕜) I γ t c = c • curveVelocity I γ t := by
  simpa only [mfderivWithin_univ, curveVelocityWithin_univ] using
    mfderivWithin_apply_eq_smul_curveVelocityWithin (I := I) (γ := γ) (s := Set.univ) (t := t) c

/-- The derivative within `s` of a curve is injective exactly when its velocity within `s` is
nonzero. -/
theorem injective_mfderivWithin_iff_curveVelocityWithin_ne_zero :
    Function.Injective (mfderivWithin 𝓘(𝕜, 𝕜) I γ s t) ↔ curveVelocityWithin I γ s t ≠ 0 := by
  -- The tangent space `TangentSpace 𝓘(𝕜, 𝕜) t` is `𝕜` by definition, so its vectors are scalars.
  refine ⟨fun h h0 ↦ one_ne_zero (α := 𝕜) (h (a₁ := (1 : 𝕜)) (a₂ := (0 : 𝕜)) ?_),
    fun h (c₁ c₂ : 𝕜) hc ↦ ?_⟩
  · rw [mfderivWithin_apply_eq_smul_curveVelocityWithin,
      mfderivWithin_apply_eq_smul_curveVelocityWithin, h0, smul_zero, smul_zero]
  · rw [mfderivWithin_apply_eq_smul_curveVelocityWithin c₁,
      mfderivWithin_apply_eq_smul_curveVelocityWithin c₂] at hc
    exact smul_left_injective 𝕜 h hc

/-- The derivative of a curve is injective exactly when its velocity is nonzero. -/
theorem injective_mfderiv_iff_curveVelocity_ne_zero :
    Function.Injective (mfderiv 𝓘(𝕜, 𝕜) I γ t) ↔ curveVelocity I γ t ≠ 0 := by
  simpa only [mfderivWithin_univ, curveVelocityWithin_univ] using
    injective_mfderivWithin_iff_curveVelocityWithin_ne_zero (I := I) (γ := γ) (s := Set.univ)
      (t := t)

/-- The velocity within `s` of the image of a curve under a differentiable map is the differential
of the map applied to the velocity of the curve within `s`. When the derivative within `s` is not
unique, both sides take Mathlib's junk value `0`. -/
theorem curveVelocityWithin_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin J (f ∘ γ) s t =
      mfderiv I J f (γ t) (curveVelocityWithin I γ s t) := by
  by_cases hs : UniqueDiffWithinAt 𝕜 s t
  · rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      mfderiv_comp_mfderivWithin t hf hγ hs.uniqueMDiffWithinAt]
    -- `ContinuousLinearMap.comp_apply` holds up to the definitional identification of
    -- `TangentSpace I (γ t)`.
    rfl
  · rw [curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs,
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs, map_zero]

/-- The velocity of the image of a curve under a differentiable map is the differential of the
map applied to the velocity of the curve: the `s = Set.univ` case of `curveVelocityWithin_map`. -/
theorem curveVelocity_map
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (hf : MDifferentiableAt I J f (γ t)) (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
  simpa only [curveVelocityWithin_univ] using
    curveVelocityWithin_map (s := Set.univ) hf hγ.mdifferentiableWithinAt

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

/-- The derivative along a differentiable curve is the differential on its velocity. -/
theorem deriv_comp_curve {g : M → F} (hg : MDifferentiableAt I 𝓘(𝕜, F) g (γ t))
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t) :
    deriv (g ∘ γ) t = mvfderiv I g (γ t) (curveVelocity I γ t) :=
  (hasDerivAt_comp_curve hg (hasMFDerivAt_curveVelocity hγ)).deriv

/-- A velocity witnessed by a `HasMFDerivWithinAt` statement is *the* velocity, as soon as the
derivative within the parameter set is unique. -/
theorem curveVelocityWithin_eq_of_hasMFDerivWithinAt
    (hγ : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I γ s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w))
    (hs : UniqueDiffWithinAt 𝕜 s t) : curveVelocityWithin I γ s t = w := by
  rw [curveVelocityWithin_apply,
    hγ.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)]
  exact one_smul 𝕜 w

/-- A velocity witnessed by a `HasMFDerivAt` statement is *the* velocity. -/
theorem curveVelocity_eq_of_hasMFDerivAt
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    curveVelocity I γ t = w :=
  curveVelocityWithin_eq_of_hasMFDerivWithinAt hγ.hasMFDerivWithinAt uniqueDiffWithinAt_univ

/-- Restricting the parameter set does not change the velocity of a differentiable curve when
the smaller set has a unique derivative at the parameter. -/
theorem curveVelocityWithin_subset {u : Set 𝕜} (hus : u ⊆ s)
    (hu : UniqueDiffWithinAt 𝕜 u t) (hγ : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) I γ s t) :
    curveVelocityWithin I γ u t = curveVelocityWithin I γ s t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
    mfderivWithin_subset hus hu.uniqueMDiffWithinAt hγ]

/-- The velocity of a curve within a set only depends on the germ of the set at the parameter. -/
theorem curveVelocityWithin_congr_set {u : Set 𝕜} (h : s =ᶠ[𝓝 t] u) :
    curveVelocityWithin I γ s t = curveVelocityWithin I γ u t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply, mfderivWithin_congr_set h]

open Set in
/-- On a nondegenerate subinterval `[c, d] ⊆ [a, b]`, the velocity of a curve within `[c, d]`
agrees at `x ∈ [c, d]` with its velocity within `[a, b]`. Differentiability is needed only where the
two intervals differ near `x`: when `x` is an endpoint of `[c, d]` lying in `(a, b)`. -/
theorem curveVelocityWithin_Icc_eq_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} {a b c d x : ℝ}
    (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b) (hx : x ∈ Icc c d)
    (hγ : x ∈ Ioo a b → x = c ∨ x = d → MDifferentiableAt 𝓘(ℝ, ℝ) I γ x) :
    curveVelocityWithin I γ (Icc c d) x = curveVelocityWithin I γ (Icc a b) x := by
  by_cases h : x ∈ Ioo a b ∧ (x = c ∨ x = d)
  · have hγx := (hγ h.1 h.2).mdifferentiableWithinAt (s := univ)
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hcd _ hx) hγx,
      curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc (h.1.1.trans h.1.2) _ (Ioo_subset_Icc_self h.1)) hγx]
  · -- Away from such endpoints, the two intervals have the same germ at `x`.
    have hl : ∀ᶠ t in 𝓝 x, c ≤ t ↔ a ≤ t := by
      rcases hx.1.eq_or_lt with rfl | hcx
      · rw [hac.antisymm (not_lt.1 fun hac' ↦ h ⟨⟨hac', hcd.trans_le hdb⟩, .inl rfl⟩)]
        exact .of_forall fun _ ↦ Iff.rfl
      · filter_upwards [Ioi_mem_nhds hcx] with t ht
        exact iff_of_true ht.le (hac.trans ht.le)
    have hr : ∀ᶠ t in 𝓝 x, t ≤ d ↔ t ≤ b := by
      rcases hx.2.eq_or_lt with rfl | hxd
      · rw [hdb.antisymm (not_lt.1 fun hdb' ↦ h ⟨⟨hac.trans_lt hcd, hdb'⟩, .inr rfl⟩)]
        exact .of_forall fun _ ↦ Iff.rfl
      · filter_upwards [Iio_mem_nhds hxd] with t ht
        exact iff_of_true ht.le (ht.le.trans hdb)
    exact curveVelocityWithin_congr_set ((hl.and hr).mono fun _ ht ↦ and_congr ht.1 ht.2)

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

/-- A model-space curve through the centre of an extended chart that stays locally within `s` in
the model range has the same velocity within `s` after composition with the inverse chart, provided
the derivative within `s` is unique. No smoothness of the atlas or interiority of `x` is
needed. -/
theorem curveVelocityWithin_chartInverse_eq
    (x : M) {γ : 𝕜 → E} {v : E}
    (hrange : ∀ᶠ r in 𝓝[s] t, γ r ∈ Set.range I)
    (hγt : γ t = extChartAt I x x) (hγ : HasDerivWithinAt γ v s t)
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    curveVelocityWithin I ((extChartAt I x).symm ∘ γ) s t = v := by
  have hcont : ContinuousWithinAt ((extChartAt I x).symm ∘ γ) s t :=
    (hγt ▸ continuousAt_extChartAt_symm x).comp_continuousWithinAt hγ.continuousWithinAt
  have htend : Filter.Tendsto γ (𝓝[s] t) (𝓝[Set.range I] (extChartAt I x x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hγt ▸ hγ.continuousWithinAt.tendsto) hrange
  have heq : extChartAt I x ∘ ((extChartAt I x).symm ∘ γ) =ᶠ[𝓝[s] t] γ :=
    (htend.eventually (extChartAt_target_mem_nhdsWithin x)).mono fun _ hr ↦
      (extChartAt I x).right_inv hr
  have hbase : ((extChartAt I x).symm ∘ γ) t = x := by simp [Function.comp_def, hγt]
  have hval : (extChartAt I x ∘ ((extChartAt I x).symm ∘ γ)) t = γ t := by
    simp [Function.comp_def, hγt]
  have hderiv : HasDerivWithinAt
      (extChartAt I (((extChartAt I x).symm ∘ γ) t) ∘ ((extChartAt I x).symm ∘ γ)) v s t := by
    rw [hbase]
    exact hγ.congr_of_eventuallyEq heq hval
  have hmf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I ((extChartAt I x).symm ∘ γ) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (v : TangentSpace I (((extChartAt I x).symm ∘ γ) t))) :=
    hasMFDerivWithinAt_curve_iff.2 ⟨hcont, hderiv⟩
  exact curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf hs

/-- A model-space curve through the centre of an extended chart that stays locally in the model
range has the same velocity after composition with the inverse chart. No smoothness of the atlas
or interiority of `x` is needed. -/
theorem curveVelocity_chartInverse_eq
    (x : M) {γ : 𝕜 → E} {v : E}
    (hrange : ∀ᶠ r in 𝓝 t, γ r ∈ Set.range I)
    (hγt : γ t = extChartAt I x x) (hγ : HasDerivAt γ v t) :
    curveVelocity I ((extChartAt I x).symm ∘ γ) t = v :=
  curveVelocityWithin_chartInverse_eq x (by simpa only [nhdsWithin_univ] using hrange) hγt
    hγ.hasDerivWithinAt uniqueDiffWithinAt_univ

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
    rw [derivWithin_zero_of_not_differentiableWithinAt hchart,
      curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt hd]
    -- The zero of `E` and the zero of `TangentSpace I (γ t)` agree by definition.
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
  simpa only [curveVelocity_eq_deriv, hg.deriv] using
    curveVelocity_map hf hg.differentiableAt.mdifferentiableAt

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
  have h := curveVelocity_map hf hc.mdifferentiableAt
  rwa [curveVelocity_eq_of_hasMFDerivAt hc] at h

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

/-- The curve `q ↦ w (q, t)` of a map `w : 𝕜 × F → M` has velocity `∂_s w (u, t)`, the
differential of `w` in the direction of the first coordinate. -/
theorem hasMFDerivAt_apply_fst {w : 𝕜 × F → M} {t : F}
    (hw : MDifferentiableAt 𝓘(𝕜, 𝕜 × F) I w (u, t)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun q ↦ w (q, t)) u
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (mfderiv 𝓘(𝕜, 𝕜 × F) I w (u, t) (1, 0))) := by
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
/-- An affine reparametrization `s ↦ γ (a + c • s)` scales the velocity by `c`, including at
nondifferentiable points and when `c = 0`. -/
theorem curveVelocity_comp_const_add_smul (γ : 𝕜 → M) (a t c : 𝕜) :
    curveVelocity I (fun s ↦ γ (a + c • s)) t = c • curveVelocity I γ (a + c • t) := by
  simpa only [curveVelocity_apply] using
    mfderiv_comp_const_add_smul_apply (I := I) γ a t c (1 : 𝕜)

/-- Transport `curveVelocity_comp_const_add_smul` along a functional equality of the scalar
reparametrization. -/
private theorem curveVelocity_comp_of_eq_const_add_smul {a c : 𝕜} {φ : 𝕜 → 𝕜}
    (h : φ = fun s ↦ a + c • s) :
    curveVelocity I (fun s ↦ γ (φ s)) t = c • curveVelocity I γ (φ t) := by
  subst h
  exact curveVelocity_comp_const_add_smul I γ a t c

variable (I) in
/-- Translating the parameter translates the velocity, including at points where the curve is
not differentiable. -/
theorem curveVelocity_comp_add_right (γ : 𝕜 → M) (t c : 𝕜) :
    curveVelocity I (fun s ↦ γ (s + c)) t = curveVelocity I γ (t + c) :=
  (curveVelocity_comp_of_eq_const_add_smul (I := I) (γ := γ) (t := t) (a := c) (c := 1)
    (funext fun s ↦ by rw [one_smul, add_comm])).trans (one_smul 𝕜 _)

variable (I) in
/-- Dividing the parameter by `c` scales the velocity by `c⁻¹`, also at nondifferentiable
points and when `c = 0`. -/
theorem curveVelocity_comp_div (γ : 𝕜 → M) (c t : 𝕜) :
    curveVelocity I (fun s ↦ γ (s / c)) t = c⁻¹ • curveVelocity I γ (t / c) :=
  curveVelocity_comp_of_eq_const_add_smul (I := I) (γ := γ) (t := t) (a := 0) (c := c⁻¹)
    (funext fun s ↦ by rw [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm])

/-- Reflecting the parameter negates the velocity, including at nondifferentiable points. -/
theorem curveVelocity_comp_const_sub (γ : 𝕜 → M) (d t : 𝕜) :
    curveVelocity I (fun r ↦ γ (d - r)) t = -curveVelocity I γ (d - t) :=
  (curveVelocity_comp_of_eq_const_add_smul (I := I) (γ := γ) (t := t) (a := d) (c := -1)
    (funext fun r ↦ by rw [neg_one_smul, sub_eq_add_neg])).trans (neg_one_smul 𝕜 _)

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

/-- Curves which agree at `t` and near `t` within `s` have the same velocity within `s` at `t`. -/
theorem _root_.Filter.EventuallyEq.curveVelocityWithin_eq {γ' : 𝕜 → M} (h : γ =ᶠ[𝓝[s] t] γ')
    (ht : γ t = γ' t) : curveVelocityWithin I γ s t = curveVelocityWithin I γ' s t := by
  rw [curveVelocityWithin_apply, curveVelocityWithin_apply, h.mfderivWithin_eq ht]
  -- The tangent spaces at both base points are definitionally the model space.
  rfl

/-- Curves which agree near `t` have the same velocity at `t`. -/
theorem _root_.Filter.EventuallyEq.curveVelocity_eq {γ' : 𝕜 → M} (h : γ =ᶠ[𝓝 t] γ') :
    curveVelocity I γ t = curveVelocity I γ' t :=
  (by simpa only [nhdsWithin_univ] using h : γ =ᶠ[𝓝[Set.univ] t] γ').curveVelocityWithin_eq
    h.self_of_nhds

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

/-- A map `(a, b) ↦ x b` on `F × F'`, which depends only on the second coordinate, has zero
differential on any vector `(v, 0)` along the first factor. -/
@[simp]
theorem mfderiv_comp_snd_apply_mk_zero {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {x : F' → M} {p : F × F'} {v : F} :
    mfderiv 𝓘(𝕜, F × F') I (fun z : F × F' ↦ x z.2) p (v, 0) = 0 := by
  -- Read `F × F'` as a product manifold, where `TauCeti.mfderiv_comp_snd` applies.
  have h := TauCeti.mfderiv_comp_snd (I := 𝓘(𝕜, F)) (J := 𝓘(𝕜, F')) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.snd, h]
  -- The composite acts on `TangentSpace 𝓘(𝕜, F) p.1 × TangentSpace 𝓘(𝕜, F') p.2`, the vector is in
  -- `TangentSpace 𝓘(𝕜, F × F') p`: the same type only up to the `TangentSpace` synonym, so
  -- `ContinuousLinearMap.comp_apply` does not rewrite and the evaluation is closed by unfolding.
  exact map_zero (mfderiv 𝓘(𝕜, F') I x p.2)

/-- The differential of a map `(a, b) ↦ x b` on `F × 𝕜` in the direction `(0, 1)` is the velocity
of `x`. -/
@[simp]
theorem mfderiv_comp_snd_apply_zero_one {x : 𝕜 → M} {p : F × 𝕜} :
    mfderiv 𝓘(𝕜, F × 𝕜) I (fun z : F × 𝕜 ↦ x z.2) p (0, 1) = curveVelocity I x p.2 := by
  -- Read `F × 𝕜` as a product manifold, where `TauCeti.mfderiv_comp_snd` applies.
  have h := TauCeti.mfderiv_comp_snd (I := 𝓘(𝕜, F)) (J := 𝓘(𝕜, 𝕜)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.snd, h, curveVelocity_apply]
  -- As in `mfderiv_comp_snd_apply_mk_zero`, the evaluation is closed up to the `TangentSpace`
  -- synonym.
  rfl

/-- The differential of a map `(a, b) ↦ x a` on `𝕜 × F` in the direction `(1, 0)` is the velocity
of `x`. -/
@[simp]
theorem mfderiv_comp_fst_apply_one_zero {x : 𝕜 → M} {p : 𝕜 × F} :
    mfderiv 𝓘(𝕜, 𝕜 × F) I (fun z : 𝕜 × F ↦ x z.1) p (1, 0) = curveVelocity I x p.1 := by
  -- Read `𝕜 × F` as a product manifold, where `TauCeti.mfderiv_comp_fst` applies.
  have h := TauCeti.mfderiv_comp_fst (I := 𝓘(𝕜, 𝕜)) (J := 𝓘(𝕜, F)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.fst, h, curveVelocity_apply]
  -- As in `mfderiv_comp_snd_apply_mk_zero`, the evaluation is closed up to the `TangentSpace`
  -- synonym.
  rfl

/-- A map `(a, b) ↦ x a` on `F' × F`, which depends only on the first coordinate, has zero
differential on any vector `(0, v)` along the second factor. -/
@[simp]
theorem mfderiv_comp_fst_apply_zero_mk {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {x : F' → M} {p : F' × F} {v : F} :
    mfderiv 𝓘(𝕜, F' × F) I (fun z : F' × F ↦ x z.1) p (0, v) = 0 := by
  -- Read `F' × F` as a product manifold, where `TauCeti.mfderiv_comp_fst` applies.
  have h := TauCeti.mfderiv_comp_fst (I := 𝓘(𝕜, F')) (J := 𝓘(𝕜, F)) (I'' := I) x p
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [← Function.comp_def x Prod.fst, h]
  -- As in `mfderiv_comp_snd_apply_mk_zero`, the evaluation is closed up to the `TangentSpace`
  -- synonym.
  exact map_zero (mfderiv 𝓘(𝕜, F') I x p.1)

/-- A map `w : F' × F → M` that is locally constant along the slice at height `t` near `u` has
zero differential at `(u, t)` in the directions `(v, 0)` of the first factor. No differentiability
is needed: the differential is zero where `w` is not differentiable. -/
theorem mfderiv_apply_mk_zero_eq_zero_of_apply_eq {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {w : F' × F → M} {u v : F'} {t : F} {p : M}
    (h : ∀ᶠ q in 𝓝 u, w (q, t) = p) :
    mfderiv 𝓘(𝕜, F' × F) I w (u, t) (v, 0) = 0 := by
  have hι : mfderiv 𝓘(𝕜, F') 𝓘(𝕜, F' × F) (fun q ↦ (q, t)) u v = (v, 0) := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left u t).fderiv]
    rfl
  exact hι ▸ mfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_const (J := 𝓘(𝕜, F'))
    (ι := fun q ↦ (q, t)) h v

/-- Let `w : ℝ × F → M` be differentiable, as a map on the product, at every point `(s, t)` of the
line at height `t`. If its differential at each of these points kills `(1, 0)`, then `w` is constant
along that line. Differentiability of the restriction `s ↦ w (s, t)` alone is not enough, as the
differential of `w` is zero by convention where `w` is not differentiable. -/
theorem apply_eq_of_mfderiv_apply_one_zero_eq_zero {E F H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {w : ℝ × F → M} {t : F} (hw : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ × F) I w (s, t))
    (h : ∀ s, mfderiv 𝓘(ℝ, ℝ × F) I w (s, t) (1, 0) = 0) (s s' : ℝ) :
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
  rw [variationField_apply, Filter.EventuallyEq.curveVelocity_eq (γ' := fun _ ↦ F 0 t) h,
    curveVelocity_const]

/-- The variation field is the differential of the uncurried family in the direction of the
first parameter. -/
theorem variationField_eq_mfderiv {t : 𝕜}
    (hf : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, t)) :
    variationField I F t =
      mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, t) ((1 : 𝕜), (0 : 𝕜)) := by
  rw [variationField_apply, curveVelocity_eq_mfderiv_fst hf]

/-- The velocity of an endpoint moving with the variation parameter is the variation field
plus the central curve velocity scaled by the derivative of the endpoint parameter. -/
theorem _root_.HasDerivAt.curveVelocity_movingEndpoint {c : 𝕜 → 𝕜} {c' : 𝕜}
    (hc : HasDerivAt c c' 0)
    (hF : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, c 0)) :
    curveVelocity I (fun u ↦ F u (c u)) 0 =
      variationField I F (c 0) + c' • curveVelocity I (F 0) (c 0) := by
  have hvel : curveVelocity I (fun u ↦ F u (c u)) 0 =
      mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, c 0) (1, c') :=
    hF.curveVelocity_comp_mfderiv (g := fun u ↦ (u, c u))
      (HasDerivAt.prodMk (hasDerivAt_id (0 : 𝕜)) hc)
  rw [hvel, variationField_eq_mfderiv hF, curveVelocity_eq_mfderiv_snd hF]
  let L : (𝕜 × 𝕜) →L[𝕜] E :=
    mfderiv 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ F z.1 z.2) (0, c 0)
  -- Read the tangent map on the normed parameter plane before splitting its input.
  change L (1, c') = L (1, 0) + c' • L (0, 1)
  simpa only [one_smul] using L.apply_mk_eq_smul_add_smul 1 c'

end Variation

/-! ### Real curves: half-line constancy and gluing -/

section RealCurves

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

/-- Glue real curves meeting at `c` whose one-sided derivatives follow the same dependent family
of continuous linear maps. No equation of motion or separation hypothesis is needed. -/
theorem hasMFDerivAt_if_le {f g : ℝ → N} {c u : ℝ}
    {L : (r : ℝ) → (y : N) → TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace I y}
    (hfg : u = c → f c = g c)
    (hf : u ≤ c → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I f (Iic c) u (L u (f u)))
    (hg : c ≤ u → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I g (Ici c) u (L u (g u))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ if r ≤ c then f r else g r) u
      (L u (if u ≤ c then f u else g u)) := by
  have hcast (r : ℝ) {p q : N} (hpq : p = q) :
      (tangentSpaceCast I p q : TangentSpace I p →L[ℝ] TangentSpace I q) ∘L L r p =
        L r q := by
    subst q
    rfl
  rcases lt_trichotomy u c with h | h | h
  · exact (((hf h.le).hasMFDerivAt (Iic_mem_nhds h)).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun r hr ↦ ite_eq_left hr.le)).congr_mfderiv
        (hcast u (ite_eq_left h.le).symm)
  · subst u
    have hfg' : f c = g c := hfg rfl
    have h₁' := (hf le_rfl).congr_mono (f₁ := fun r ↦ if r ≤ c then f r else g r) (t := Iic c)
      (fun r hr ↦ ite_eq_left hr) (ite_eq_left le_rfl) Subset.rfl
    have h₂' := (hg le_rfl).congr_mono (f₁ := fun r ↦ if r ≤ c then f r else g r) (t := Ici c)
      (fun r hr ↦ by
        split_ifs with h
        · exact (le_antisymm h hr) ▸ hfg'
        · rfl)
      ((ite_eq_left le_rfl).trans hfg') Subset.rfl
    have hleft := h₁'.congr_mfderiv (hcast c (ite_eq_left le_rfl).symm)
    have hright := h₂'.congr_mfderiv
      (hcast c ((ite_eq_left le_rfl).trans hfg').symm)
    exact (hleft.union hright).hasMFDerivAt
      (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · exact (((hg h.le).hasMFDerivAt (Ici_mem_nhds h)).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun r hr ↦ ite_eq_right (not_le.mpr hr))).congr_mfderiv
        (hcast u (ite_eq_right (not_le.mpr h)).symm)

end RealCurves

end TauCeti.Manifold

end

namespace HasMFDerivWithinAt

open TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} {x : M} {w : TangentSpace I (γ t)}

/-- Reading a curve in a fixed extended chart converts its within-set velocity to its
coordinate expression. This includes derivatives at interval endpoints. -/
theorem hasDerivWithinAt_extChartAt_comp [IsManifold I 1 M]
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
  -- `NormedSpace.fromTangentSpace` is the identity on `E`.
  rfl

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {c : 𝕜 → M × M'}
  {v : TangentSpace (I.prod I') (c t)}

/-- The first component of a curve in a product moves within `s` with the first component of its
velocity. -/
theorem fst_curve
    (hc : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (I.prod I') c s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I (Prod.fst ∘ c) s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1) :=
  -- Both derivatives send `r` to `r • v.1`, read in `E`.
  ((hasMFDerivAt_fst (c t)).comp_hasMFDerivWithinAt t hc).congr_mfderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- The second component of a curve in a product moves within `s` with the second component of its
velocity. -/
theorem snd_curve
    (hc : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (I.prod I') c s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I' (Prod.snd ∘ c) s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2) :=
  -- Both derivatives send `r` to `r • v.2`, read in `E'`.
  ((hasMFDerivAt_snd (c t)).comp_hasMFDerivWithinAt t hc).congr_mfderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- A curve in a product whose components move with the two components of `v` within `s` moves
with velocity `v` within `s`. -/
theorem prodMk_curve {f : 𝕜 → M} {g : 𝕜 → M'}
    {v : TangentSpace (I.prod I') (f t, g t)}
    (hf : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I f s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1))
    (hg : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I' g s t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2)) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) (I.prod I') (fun u ↦ (f u, g u)) s t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v) :=
  -- Both derivatives send `r` to `r • v`, read componentwise in `E × E'`.
  (hf.prodMk hg).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

end Prod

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
  hasMFDerivWithinAt_univ.1 hc.hasMFDerivWithinAt.fst_curve

/-- The second component of a curve in a product moves with the second component of its
velocity. -/
theorem snd_curve
    (hc : HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod I') c t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I' (Prod.snd ∘ c) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2) :=
  hasMFDerivWithinAt_univ.1 hc.hasMFDerivWithinAt.snd_curve

/-- A curve in a product whose components move with the two components of `v` moves with
velocity `v`. -/
theorem prodMk_curve {f : 𝕜 → M} {g : 𝕜 → M'} {v : TangentSpace (I.prod I') (f t, g t)}
    (hf : HasMFDerivAt 𝓘(𝕜, 𝕜) I f t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.1))
    (hg : HasMFDerivAt 𝓘(𝕜, 𝕜) I' g t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v.2)) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) (I.prod I') (fun s ↦ (f s, g s)) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight v) :=
  hasMFDerivWithinAt_univ.1 (hf.hasMFDerivWithinAt.prodMk_curve hg.hasMFDerivWithinAt)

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

open Bundle Set Filter

section Existence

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
  have hl : ContDiff 𝕜 n l := contDiff_const.add ((contDiff_id.sub contDiff_const).smul
    contDiff_const)
  have hlt : l t = c p := by simp [l]
  have hγt : (c.symm ∘ l) t = p := by simp [Function.comp_apply, hlt, c]
  have hderiv : HasDerivAt l v' t := by
    simpa only [l, Pi.add_apply, id_eq, zero_add, one_smul] using
      (hasDerivAt_const t (c p)).fun_add
      (((hasDerivAt_id t).sub_const t).smul_const v')
  have hrange : ∀ᶠ r in 𝓝 t, l r ∈ Set.range I :=
    Filter.Eventually.mono (hderiv.continuousAt.preimage_mem_nhds (hlt ▸ htarget)) fun _ hr ↦
      extChartAt_target_subset_range p hr
  refine ⟨c.symm ∘ l, hγt,
    (hlt ▸ (contMDiffWithinAt_extChartAt_symm_target_self p).contMDiffAt htarget).comp t
      hl.contMDiff.contMDiffAt, ?_⟩
  exact curveVelocity_chartInverse_eq p hrange hlt hderiv

end Existence

section RealExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every tangent vector at an interior point is the velocity of a curve which is `C^n` on all of
`ℝ`, for every `n` such that the manifold is `C^n`: the curve is a line through the chart point of
`p`, run with a bounded sine so that it stays in the chart at `p`, read through the inverse chart.
Compare `TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq`, where the curve is only `C^n`
near the prescribed parameter. -/
theorem exists_contMDiff_curveVelocity_eq {n : ℕ∞ω} [IsManifold I n M] (p : M)
    (hp : I.IsInteriorPoint p) (v : TangentSpace I p) (t : ℝ) :
    ∃ γ : ℝ → M, γ t = p ∧ ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ curveVelocity I γ t = v := by
  let c := extChartAt I p
  have htarget : c.target ∈ 𝓝 (c p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 htarget
  -- Use the model-space instances for the chart line, rather than the fibre instances.
  let v' : E := v
  set δ : ℝ := r / (2 * (‖v'‖ + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  let l : ℝ → E := fun s ↦ c p + (δ * Real.sin ((s - t) / δ)) • v'
  have hl : ContDiff ℝ n l := by fun_prop
  have hlT (s : ℝ) : l s ∈ c.target := by
    refine hrT ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hδ]
    calc δ * |Real.sin ((s - t) / δ)| * ‖v'‖ ≤ δ * 1 * (‖v'‖ + 1) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · linarith
      _ = r / 2 := by rw [hδdef]; field_simp
      _ < r := by linarith
  have hlt : l t = c p := by simp [l]
  have hγt : (c.symm ∘ l) t = p := by simp [Function.comp_apply, hlt, c]
  have hderiv : HasDerivAt l v' t := by
    have h := ((((Real.hasDerivAt_sin ((t - t) / δ)).comp t
      (((hasDerivAt_id t).sub_const t).div_const δ)).const_mul δ).smul_const v').const_add (c p)
    rw [sub_self, zero_div, Real.cos_zero, one_mul, mul_one_div_cancel hδ.ne', one_smul] at h
    exact h
  refine ⟨c.symm ∘ l, hγt,
    (contMDiffOn_extChartAt_symm p).comp_contMDiff hl.contMDiff hlT, ?_⟩
  exact curveVelocity_chartInverse_eq p
    (.of_forall fun s ↦ extChartAt_target_subset_range p (hlT s)) hlt hderiv

/-- **Integral curves through their velocity.** A curve is an integral curve of `v` exactly when
it is differentiable at every time `t` with velocity `v (γ t)`. -/
theorem isMIntegralCurve_iff_curveVelocity_eq {γ : ℝ → M} {v : (x : M) → TangentSpace I x} :
    IsMIntegralCurve γ v ↔ ∀ t, MDifferentiableAt 𝓘(ℝ) I γ t ∧ curveVelocity I γ t = v (γ t) := by
  refine ⟨fun hγ t ↦ ⟨(hγ t).mdifferentiableAt, curveVelocity_eq_of_hasMFDerivAt (hγ t)⟩,
    fun h t ↦ ?_⟩
  rw [← (h t).2]
  exact hasMFDerivAt_curveVelocity (h t).1

/-- A differentiable real curve whose velocity vanishes everywhere is constant. -/
theorem _root_.MDifferentiable.apply_eq_of_curveVelocity_eq_zero [IsManifold I 1 M]
    {γ : ℝ → M} (hγ : MDifferentiable 𝓘(ℝ) I γ) (h : ∀ t, curveVelocity I γ t = 0)
    (t t' : ℝ) : γ t = γ t' := by
  refine hγ.apply_eq_of_mfderiv_eq_zero (fun t ↦ ?_) t t'
  ext
  exact (curveVelocity_apply ..).symm.trans (h t)

/-- A differentiable `c`-periodic real curve, `c > 0`, whose velocity vanishes on `[0, c)` is
constant. -/
theorem _root_.Function.Periodic.apply_eq_of_curveVelocity_eq_zero [IsManifold I 1 M]
    {γ : ℝ → M} {c : ℝ} (hper : Function.Periodic γ c) (hc : 0 < c) (hγ : MDifferentiable 𝓘(ℝ) I γ)
    (h : ∀ t ∈ Ico 0 c, curveVelocity I γ t = 0) (t t' : ℝ) : γ t = γ t' := by
  refine hγ.apply_eq_of_curveVelocity_eq_zero (fun t ↦ ?_) t t'
  have hp := (hper.zsmul (toIcoDiv hc 0 t)).curveVelocity_add (I := I) (t := toIcoMod hc 0 t)
  rw [toIcoMod_add_toIcoDiv_zsmul] at hp
  have hm := toIcoMod_mem_Ico hc 0 t
  rw [zero_add] at hm
  exact hp.trans (h _ hm)

end RealExistence

/-! ### Curves through inverse charts and open submanifolds -/

section ExtChartAtSymm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {x : M}

/-- **The chain rule for the inverse extended chart along a curve.** A curve `γ` in the model space
which has derivative `d` at `t` within `J`, passes through the target of the extended chart at `x`
at time `t` and lies in the range of the model eventually within `J`, is carried by the inverse
chart to a curve in `M` whose velocity at `t` within `J` is the image of `d` under the derivative
of the inverse chart. -/
theorem hasMFDerivWithinAt_extChartAt_symm_comp {γ : 𝕜 → E} {d : E} {J : Set 𝕜} {t : 𝕜}
    (ht : γ t ∈ (extChartAt I x).target) (hrange : ∀ᶠ s in 𝓝[J] t, γ s ∈ Set.range I)
    (hγ : HasDerivWithinAt γ d J t) :
    HasMFDerivWithinAt 𝓘(𝕜, 𝕜) I (fun s ↦ (extChartAt I x).symm (γ s)) J t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Set.range I) (γ t) d)) := by
  refine (hasMFDerivWithinAt_inter' hrange).1 ?_
  have hγ' : HasMFDerivWithinAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) γ (J ∩ {s | γ s ∈ Set.range I}) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight d) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (hγ.hasFDerivWithinAt.mono Set.inter_subset_left)
  exact ((mdifferentiableWithinAt_extChartAt_symm ht).hasMFDerivWithinAt.comp t hγ'
    fun _ hs ↦ hs.2).congr_mfderiv
    (ContinuousLinearMap.comp_toSpanSingleton
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Set.range I) (γ t)) d)

/-- A straight segment `s ↦ c + s • d` in the chart which stays in the chart target near the time
`t` is differentiable at `t` in the manifold, with derivative the image of `d` under the derivative
of the inverse chart. This is the unrestricted case of
`TauCeti.Manifold.hasMFDerivWithinAt_extChartAt_symm_comp` for the segment. -/
theorem hasMFDerivAt_extChartAt_symm_add_smul {c d : E} {t : 𝕜}
    (ht : ∀ᶠ s in 𝓝 t, c + s • d ∈ (extChartAt I x).target) :
    HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun s : 𝕜 ↦ (extChartAt I x).symm (c + s • d)) t
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (Set.range I) (c + t • d) d)) := by
  have hseg : HasDerivAt (fun s : 𝕜 ↦ c + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add c
  refine hasMFDerivWithinAt_univ.1 ?_
  exact hasMFDerivWithinAt_extChartAt_symm_comp ht.self_of_nhds
    (eventually_nhdsWithin_of_eventually_nhds
      (ht.mono fun _ hs ↦ extChartAt_target_subset_range x hs))
    hseg.hasDerivWithinAt

/-- The velocity within `J` of a curve composed with the inverse extended chart is the coordinate
within-derivative lifted by the corresponding tangent trivialization, provided the curve stays
locally within `J` in the model range and the derivative within `J` is unique. -/
theorem _root_.HasDerivWithinAt.curveVelocityWithin_extChartAt_symm_comp
    {c : 𝕜 → E} {J : Set 𝕜} {s : 𝕜} {v : E} (hc : HasDerivWithinAt c v J s)
    (hs : c s ∈ (extChartAt I x).target) (hrange : ∀ᶠ r in 𝓝[J] s, c r ∈ range I)
    (hJ : UniqueDiffWithinAt 𝕜 J s) :
    curveVelocityWithin I ((extChartAt I x).symm ∘ c) J s =
      (trivializationAt E (TangentSpace I) x).symm ((extChartAt I x).symm (c s)) v := by
  have hd := hasMFDerivWithinAt_extChartAt_symm_comp hs hrange hc
  have hv := curveVelocityWithin_eq_of_hasMFDerivWithinAt hd hJ
  have hy := (extChartAt I x).map_target hs
  have hb := TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hy
  rw [← Trivialization.symmL_apply (R := 𝕜) _ hb,
    TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using hy),
    (extChartAt I x).right_inv hs]
  exact hv

/-- The velocity of a curve composed with the inverse extended chart is the coordinate derivative
lifted by the corresponding tangent trivialization, provided the curve stays locally in the model
range. -/
theorem _root_.HasDerivAt.curveVelocity_extChartAt_symm_comp
    {c : 𝕜 → E} {s : 𝕜} {v : E} (hc : HasDerivAt c v s)
    (hs : c s ∈ (extChartAt I x).target) (hrange : ∀ᶠ r in 𝓝 s, c r ∈ range I) :
    curveVelocity I ((extChartAt I x).symm ∘ c) s =
      (trivializationAt E (TangentSpace I) x).symm ((extChartAt I x).symm (c s)) v :=
  hc.hasDerivWithinAt.curveVelocityWithin_extChartAt_symm_comp hs
    (by simpa only [nhdsWithin_univ] using hrange) uniqueDiffWithinAt_univ

/-- Two curves with the same value in the extended chart target and the same derivative
have equal manifold velocities after composition with the inverse chart, provided both
curves stay locally in the model range. -/
theorem _root_.HasDerivAt.curveVelocity_extChartAt_symm_comp_eq_of_hasDerivAt
    {P Q : 𝕜 → E} {x : 𝕜} {a : M} {v : E}
    (hP : HasDerivAt P v x) (hQ : HasDerivAt Q v x) (hvalue : P x = Q x)
    (htarget : P x ∈ (extChartAt I a).target)
    (hPrange : ∀ᶠ z in 𝓝 x, P z ∈ range I)
    (hQrange : ∀ᶠ z in 𝓝 x, Q z ∈ range I) :
    curveVelocity I ((extChartAt I a).symm ∘ P) x =
      curveVelocity I ((extChartAt I a).symm ∘ Q) x := by
  rw [hP.curveVelocity_extChartAt_symm_comp htarget hPrange,
    hQ.curveVelocity_extChartAt_symm_comp (hvalue ▸ htarget) hQrange, hvalue]

end ExtChartAtSymm

section OpenSubset

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a curve in an open submanifold, read in the ambient tangent space through
`tangentSpaceOpenEquiv`, is the velocity of its ambient curve. No differentiability or
unique-differentiability hypothesis is needed: both sides are `0` by convention when the curve is
not differentiable within `s` at `t`, or when the derivative within `s` is not unique there. -/
theorem tangentSpaceOpenEquiv_curveVelocityWithin {U : TopologicalSpace.Opens M} {γ : 𝕜 → U}
    {s : Set 𝕜} {t : 𝕜} :
    tangentSpaceOpenEquiv (I := I) (γ t) (curveVelocityWithin I γ s t) =
      curveVelocityWithin I (fun r ↦ (γ r : M)) s t := by
  by_cases hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t
  · have h := curveVelocityWithin_map (f := (Subtype.val : U → M))
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hγ
    rw [mfderiv_subtype_val] at h
    exact h.symm
  · have hval : ¬MDifferentiableWithinAt 𝓘(𝕜) I (fun r ↦ (γ r : M)) s t :=
      fun h ↦ hγ ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ s t).1 h)
    rw [curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt hγ,
      curveVelocityWithin_eq_zero_of_not_mdifferentiableWithinAt hval, map_zero]

/-- The unrestricted velocity of a curve in an open submanifold, read in the ambient tangent space
through `tangentSpaceOpenEquiv`, is the velocity of its ambient curve. No differentiability
hypothesis is needed. -/
theorem tangentSpaceOpenEquiv_curveVelocity {U : TopologicalSpace.Opens M} {γ : 𝕜 → U} {t : 𝕜} :
    tangentSpaceOpenEquiv (I := I) (γ t) (curveVelocity I γ t) =
      curveVelocity I (fun r ↦ (γ r : M)) t :=
  tangentSpaceOpenEquiv_curveVelocityWithin (s := Set.univ)

/-- The native velocity of a curve in an open subset of a normed space, read in ambient tangent
coordinates, is the ordinary within derivative of its coordinate curve. No differentiability or
unique-differentiability hypothesis is needed: where either fails, both sides are `0` by
convention. -/
theorem fromTangentSpace_curveVelocityWithin {U : TopologicalSpace.Opens E} {γ : 𝕜 → U}
    {s : Set 𝕜} {t : 𝕜} :
    NormedSpace.fromTangentSpace (γ t).val
      (tangentSpaceOpenEquiv (I := 𝓘(𝕜, E)) (γ t) (curveVelocityWithin 𝓘(𝕜, E) γ s t)) =
        derivWithin (fun r ↦ (γ r).val) s t := by
  rw [tangentSpaceOpenEquiv_curveVelocityWithin, NormedSpace.fromTangentSpace_apply,
    curveVelocityWithin_eq_derivWithin]

/-- The native velocity of a curve in an open subset of a normed space, read in ambient tangent
coordinates, is the ordinary derivative of its coordinate curve. No differentiability hypothesis
is needed. -/
theorem fromTangentSpace_curveVelocity {U : TopologicalSpace.Opens E} {γ : 𝕜 → U} {t : 𝕜} :
    NormedSpace.fromTangentSpace (γ t).val
      (tangentSpaceOpenEquiv (I := 𝓘(𝕜, E)) (γ t) (curveVelocity 𝓘(𝕜, E) γ t)) =
        deriv (fun r ↦ (γ r).val) t := by
  simpa only [curveVelocityWithin_univ, derivWithin_univ] using
    fromTangentSpace_curveVelocityWithin (γ := γ) (s := Set.univ) (t := t)

end OpenSubset

end TauCeti.Manifold
