/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Parametric families of functions on a manifold

Let `F : 𝕜 → M → F'` be a one-parameter family of functions from a manifold `M` to a normed space,
jointly smooth on `𝕜 × M`. This file proves the two facts needed to differentiate expressions
built from `F` and its manifold differentials in the parameter:

* the parameter derivative `y ↦ ∂ᵣ F (t, y)` at a fixed parameter `t` loses one derivative of
  joint regularity, and so does the field of velocities of the curves of a two-parameter family
  of points of `M`;
* for a jointly `C²` family, the parameter derivative and the manifold differential commute:
  `∂ₜ (d (F t) x v) = d (∂ₜ F t) x v`.

More generally, for a family `G : P → M → F'` parametrized by a manifold `P` and jointly `C^n`,
the differential `d (G r) x` at a fixed point `x`, as a covector-valued function of the parameter
`r`, loses one derivative of joint regularity. This is the regularity input for mixed second
derivatives of functions on a product of manifolds.

The second fact is the manifold form of the symmetry of mixed partial derivatives. It is read in
the extended chart at `x`, within the range of the model with corners, so it also holds at
boundary points.

## Main results

* `TauCeti.Manifold.contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry`:
  joint smoothness of a family
  in the extended charts of both the parameter and spatial manifolds.
* `TauCeti.Manifold.contDiffAt_extChartAt_family`: a jointly `C^n` family of maps of `M` fixing
  `x` is jointly `C^n` when read in the chart at `x`.
* `TauCeti.Manifold.eventuallyEq_extChartAt_family_of_eq_id`: a family of maps which is the
  identity near `x` at time `t` is, read in the chart at `x`, the identity near the image of `x`.
* `TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry`: the parameter derivative of a
  jointly `C^n` family is `C^m` for `m + 1 ≤ n`.
* `TauCeti.Manifold.contMDiffAt_lineDeriv_fst_of_contMDiffAt`: the derivative of a `C^n` function on
  `V × M` in a fixed direction of the normed space `V` is `C^m` for `m + 1 ≤ n`.
* `TauCeti.Manifold.contMDiffAt_deriv_fst_of_contMDiffAt`: the partial derivative in the parameter
  of a `C^n` function on `𝕜 × M` is `C^m` for `m + 1 ≤ n`.
* `ContMDiffAt.contMDiffAt_curveVelocity_snd`: for a jointly `C^n` map `f : 𝕜 → 𝕜 → M`, the
  velocities of the curves `f q`, as a map of both parameters to the tangent bundle, are `C^m`
  for `m + 1 ≤ n`. `ContMDiffAt.contMDiffAt_curveVelocity_fst` is the same statement for the
  curves `q ↦ f q r`. `ContMDiffAt.contMDiffAt_curveVelocity_snd_slice` and
  `ContMDiffAt.contMDiffAt_curveVelocity_fst_slice` restrict these fields to a fixed time and
  a fixed first parameter, respectively.
* `ContMDiffAt.contMDiffAt_variationField`: the variation field of a jointly `C^n` family
  is a `C^m` field along its central curve for `m + 1 ≤ n`.
* `TauCeti.Manifold.hasDerivAt_mvfderiv_apply`: the parameter derivative of the differential of a
  jointly `C²` family is the differential of its parameter derivative.
  `TauCeti.Manifold.mvfderiv_deriv_apply_of_mvfderiv_eq` restates it for a family of primitives of
  given one-forms: the parameter derivative is a primitive of the parameter derivative of the forms.
* `TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry`: the differential at a fixed point
  of a jointly `C^n` family parametrized by a manifold is `C^m` in the parameter for `m + 1 ≤ n`.
* `TauCeti.Manifold.continuous_mvfderiv`: for a jointly `C¹` family `G` parametrized by a manifold,
  the differential `r ↦ d (G r) x` at a fixed point is continuous.
  `TauCeti.Manifold.continuous_mvfderiv_apply` is the same statement for its value at a vector.
* `TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero`: the velocity `q ↦ dΓ_q (1, 0)` of a `C^n`
  map `Γ` out of `𝕜 × M` is a `C^m` section along it for `m + 1 ≤ n`.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {F : 𝕜 → M → F'} {t : 𝕜} {x : M} {m n : WithTop ℕ∞}

/-- Joint smoothness of a family gives smoothness of its coordinate expression within the
product of the two model ranges. -/
theorem contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners 𝕜 G HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {A : P → M → F'} {a : P}
    (hA : ContMDiffAt (J.prod I) 𝓘(𝕜, F') n (uncurry A) (a, x)) :
    ContDiffWithinAt 𝕜 n
      (fun q : G × E ↦ A ((extChartAt J a).symm q.1) ((extChartAt I x).symm q.2))
      (range J ×ˢ range I) (extChartAt J a a, extChartAt I x x) := by
  have h := (contMDiffAt_iff.mp hA).2
  rw [ModelWithCorners.range_prod] at h
  simpa only [writtenInExtChartAt, extChartAt_prod_apply, extChartAt_prod_symm_apply,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_def, id_eq,
    uncurry_apply_pair, Prod.fst, Prod.snd] using h

/-- A family of maps `ψᵤ` of `M` which is jointly `C^n` at `(t, x)` and fixes `x` at time `t` is,
read in the chart at `x`, a jointly `C^n` map of `𝕜 × E` at `(t, extChartAt I x x)`. -/
theorem contDiffAt_extChartAt_family [I.Boundaryless] {ψ : 𝕜 → M → M} (hid : ψ t x = x)
    (hψ : ContMDiffAt (𝓘(𝕜).prod I) I n (uncurry ψ) (t, x)) :
    ContDiffAt 𝕜 n (fun p : 𝕜 × E ↦ extChartAt I x (ψ p.1 ((extChartAt I x).symm p.2)))
      (t, extChartAt I x x) := by
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I n (extChartAt I x).symm (extChartAt I x x) := by
    have h := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := n) x
    rwa [I.range_eq_univ, contMDiffWithinAt_univ] at h
  have hpair : ContMDiffAt (𝓘(𝕜).prod 𝓘(𝕜, E)) (𝓘(𝕜).prod I) n
      (fun p : 𝕜 × E ↦ (p.1, (extChartAt I x).symm p.2)) (t, extChartAt I x x) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (t, extChartAt I x x) hsymm contMDiffAt_snd)
  have hcomp := (contMDiffAt_extChartAt (I := I) (n := n) (x := x)).comp_of_eq
    (hψ.comp_of_eq hpair (Prod.ext rfl (extChartAt_to_inv x))) (by
      simp only [Function.comp_apply, uncurry_apply_pair, extChartAt_to_inv]
      exact hid)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp
  exact hcomp

/-- A family of maps which is the identity near `x` at time `t`, read in the chart at `x`, is the
identity near the image of `x` at time `t`. -/
theorem eventuallyEq_extChartAt_family_of_eq_id [I.Boundaryless] {ψ : 𝕜 → M → M}
    (hid : ∀ᶠ y in 𝓝 x, ψ t y = y) :
    (fun z ↦ extChartAt I x (ψ t ((extChartAt I x).symm z))) =ᶠ[𝓝 (extChartAt I x x)] id := by
  have hid' : ∀ᶠ z in 𝓝 (extChartAt I x x), ψ t ((extChartAt I x).symm z) =
      (extChartAt I x).symm z :=
    (continuousAt_extChartAt_symm x).tendsto.eventually (p := fun y ↦ ψ t y = y)
      (by rwa [extChartAt_to_inv])
  filter_upwards [extChartAt_target_mem_nhds x, hid'] with z hz hz'
  simp only [hz', id_eq]
  exact (extChartAt I x).right_inv hz

/-- For a scalar parameter the parameter chart is the identity and its model range is all of
`𝕜`, so only the spatial variable needs to be expressed in coordinates. -/
private theorem contDiffWithinAt_extChartAt_symm_of_contMDiffAt_uncurry
    (hF : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') n (uncurry F) (t, x)) :
    ContDiffWithinAt 𝕜 n (fun p : 𝕜 × E ↦ F p.1 ((extChartAt I x).symm p.2))
      (univ ×ˢ range I) (t, extChartAt I x x) := by
  simpa only [extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq] using
    contDiffWithinAt_extChartAt_symm_prod_of_contMDiffAt_uncurry hF

/-- **Regularity of the parameter derivative.** If a family `F : 𝕜 → M → F'` is jointly `C^n` at
`(t, x)`, then its parameter derivative `y ↦ ∂ᵣ F (r, y)` at `r = t` is `C^m` at `x` for every
`m` with `m + 1 ≤ n`. -/
theorem contMDiffAt_deriv_of_contMDiffAt_uncurry
    (hF : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') n (uncurry F) (t, x)) (hmn : m + 1 ≤ n) :
    ContMDiffAt I 𝓘(𝕜, F') m (fun y ↦ deriv (fun r ↦ F r y) t) x := by
  have hrange (y : M) : extChartAt I x y ∈ range I := by
    rw [extChartAt_coe]
    exact mem_range_self _
  have hD' := contDiffWithinAt_deriv_slice_left (m := m)
    (contDiffWithinAt_extChartAt_symm_of_contMDiffAt_uncurry hF) (hrange x) hmn
  exact contMDiffAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2 hD')

/-- **Regularity of a directional derivative in the parameter.** If `G : V × M → F'` is `C^n` at
`p`, for a normed space `V`, then its derivative `q ↦ ∂_w G (·, q.2)` at `q.1` in a fixed direction
`w` of `V` is `C^m` at `p` for every `m` with `m + 1 ≤ n`. -/
theorem contMDiffAt_lineDeriv_fst_of_contMDiffAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {G : V × M → F'} {p : V × M}
    (hG : ContMDiffAt (𝓘(𝕜, V).prod I) 𝓘(𝕜, F') n G p) (w : V) (hmn : m + 1 ≤ n) :
    ContMDiffAt (𝓘(𝕜, V).prod I) 𝓘(𝕜, F') m
      (fun q ↦ lineDeriv 𝕜 (fun v ↦ G (v, q.2)) q.1 w) p := by
  -- Shift the parameter, so that the derivative is taken at the fixed parameter `0`.
  have hf : ContMDiffAt (𝓘(𝕜).prod (𝓘(𝕜, V).prod I)) 𝓘(𝕜, F') n
      (uncurry fun (r : 𝕜) (q : V × M) ↦ G (q.1 + r • w, q.2)) (0, p) :=
    hG.comp_of_eq ((contMDiffAt_snd.fst.add (contMDiffAt_fst.smul contMDiffAt_const)).prodMk
      contMDiffAt_snd.snd) (by simp)
  exact contMDiffAt_deriv_of_contMDiffAt_uncurry hf hmn

/-- **Regularity of the partial derivative in the parameter.** If `G : 𝕜 × M → F'` is `C^n` at
`p`, then its partial derivative `q ↦ ∂ᵣ G (r, q.2)` at `r = q.1` is `C^m` at `p` for every `m`
with `m + 1 ≤ n`. -/
theorem contMDiffAt_deriv_fst_of_contMDiffAt {G : 𝕜 × M → F'} {p : 𝕜 × M}
    (hG : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') n G p) (hmn : m + 1 ≤ n) :
    ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') m (fun q ↦ deriv (fun r ↦ G (r, q.2)) q.1) p := by
  refine (contMDiffAt_lineDeriv_fst_of_contMDiffAt hG 1 hmn).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ ?_)
  simp only [lineDeriv, smul_eq_mul, mul_one]
  rw [deriv_comp_const_add (f := fun r ↦ G (r, q.2)), add_zero]

variable [IsManifold I 1 M]

/-- **Regularity of the velocity field of a two-parameter family.** If `f : 𝕜 → 𝕜 → M` is jointly
`C^n` at `(u, v)`, then the velocities of its curves `f q`, as a map of both parameters to the
tangent bundle, are `C^m` at `(u, v)` for every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I.tangent m
      (fun z : 𝕜 × 𝕜 ↦ TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (f z.1) z.2)) (u, v) := by
  let ι : 𝕜 × 𝕜 → TangentBundle 𝓘(𝕜, 𝕜 × 𝕜) (𝕜 × 𝕜) := fun z ↦ TotalSpace.mk' (𝕜 × 𝕜) z (0, 1)
  have hι : ContMDiff 𝓘(𝕜, 𝕜 × 𝕜) 𝓘(𝕜, 𝕜 × 𝕜).tangent m ι := by
    intro z
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ((0 : 𝕜), (1 : 𝕜)))).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
  have htangent := (hf.contMDiffAt_tangentMap (X := ι (u, v)) hmn).comp (u, v) (hι (u, v))
  have hone : (1 : WithTop ℕ∞) ≤ n := le_trans le_add_self hmn
  have hnear : ∀ᶠ z in 𝓝 (u, v), MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) I (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le hone)).mono fun z hz ↦
      hz.mdifferentiableAt one_ne_zero
  refine htangent.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with z hz
  simp only [Function.comp_apply, ι, tangentMap, curveVelocity_eq_mfderiv_snd hz]

/-- **Regularity of the transverse velocity field of a two-parameter family.** If
`f : 𝕜 → 𝕜 → M` is jointly `C^n` at `(u, v)`, then the velocities of the curves `q ↦ f q r`, as a
map of both parameters to the tangent bundle, are `C^m` at `(u, v)` for every `m` with
`m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_fst {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I.tangent m
      (fun z : 𝕜 × 𝕜 ↦ TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (fun q ↦ f q z.2) z.1))
      (u, v) := by
  have hswap : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.2 z.1) (v, u) :=
    hf.comp (v, u) (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  exact (hswap.contMDiffAt_curveVelocity_snd (f := fun q r ↦ f r q) hmn).comp (u, v)
    (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt

/-- At a fixed time `t`, the velocities at `t` of the curves `f s` of a family which is jointly
`C^n` at `(u, t)` form a `C^m` map `s ↦ (f s t, ∂ₜ f (s, t))` to the tangent bundle at `u`, for
every `m` with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_snd_slice {f : 𝕜 → 𝕜 → M} {u t : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, t)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m
      (fun s ↦ TotalSpace.mk' E (f s t) (curveVelocity I (f s) t)) u :=
  (hf.contMDiffAt_curveVelocity_snd hmn).comp u (contDiff_prodMk_left t).contMDiff.contMDiffAt

/-- At a fixed first parameter `u`, the transverse velocities of a family `f : 𝕜 → 𝕜 → M`
which is jointly `C^n` at `(u, v)` form a `C^m` map along `f u` at `v`, for every `m` with
`m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_curveVelocity_fst_slice {f : 𝕜 → 𝕜 → M} {u v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (u, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m
      (fun r ↦ TotalSpace.mk' E (f u r) (curveVelocity I (fun q ↦ f q r) u)) v :=
  (hf.contMDiffAt_curveVelocity_fst hmn).comp v (contDiff_prodMk_right u).contMDiff.contMDiffAt

/-- **Regularity of the variation field.** The variation field of a family `f : 𝕜 → 𝕜 → M` which
is jointly `C^n` at `(0, v)` is a `C^m` field along the central curve `f 0` at `v`, for every `m`
with `m + 1 ≤ n`. -/
theorem _root_.ContMDiffAt.contMDiffAt_variationField {f : 𝕜 → 𝕜 → M} {v : 𝕜}
    (hf : ContMDiffAt 𝓘(𝕜, 𝕜 × 𝕜) I n (fun z : 𝕜 × 𝕜 ↦ f z.1 z.2) (0, v)) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜, 𝕜) I.tangent m
      (fun r ↦ TotalSpace.mk' E (f 0 r) (variationField I f r)) v := by
  simpa only [variationField_apply] using hf.contMDiffAt_curveVelocity_fst_slice hmn

/-- **Mixed derivatives on a manifold.** If a family `F : 𝕜 → M → F'` is jointly `C²` at `(t, x)`
(analytic, over a field other than `ℝ` or `ℂ`), then the parameter derivative at `t` of the
differential of `F r` at `x`, applied to `v`, is the differential at `x` of the parameter
derivative `y ↦ ∂ᵣ F (r, y)` at `r = t`, applied to `v`. -/
theorem hasDerivAt_mvfderiv_apply
    (hF : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2) (uncurry F) (t, x))
    (v : TangentSpace I x) :
    HasDerivAt (fun r ↦ mvfderiv I (F r) x v)
      (mvfderiv I (fun y ↦ deriv (fun r ↦ F r y) t) x v) t := by
  have h1 : (1 : WithTop ℕ∞) ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ minSmoothness 𝕜 2 := le_trans (by norm_num) le_minSmoothness
  -- The statement read in the extended chart at `x`, within the range of the model.
  have hchart := hasDerivAt_fderivWithin_slice
    (contDiffWithinAt_extChartAt_symm_of_contMDiffAt_uncurry hF) I.uniqueDiffOn
    (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _)
  have hv := hchart.clm_apply (hasDerivAt_const (x := t) (c := tangentSpaceCastModel I x v))
  simp only [map_zero, add_zero] at hv
  have hG : MDifferentiableAt I 𝓘(𝕜, F') (fun y ↦ deriv (fun r ↦ F r y) t) x :=
    (contMDiffAt_deriv_of_contMDiffAt_uncurry hF h2).mdifferentiableAt one_ne_zero
  rw [hG.mvfderiv]
  refine hv.congr_of_eventuallyEq ?_
  -- Near `t`, each `F r` is differentiable at `x`, so its differential is read in the chart.
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hF.of_le h1)
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hnear]
    with r hr
  have hr' : MDifferentiableAt I 𝓘(𝕜, F') (F r) x :=
    (hr.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  rw [hr'.mvfderiv]
  -- The chart reading of `F r` is `F r ∘ (extChartAt I x).symm`, since the chart of the target
  -- model space is the identity.
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  -- `tangentSpaceCastModel I x` is the identity of `E`, the tangent space at `x`.
  rfl

/-- **Parameter derivatives of primitives.** If a family `F : 𝕜 → M → F'` is jointly `C²` at
`(t, x)` (analytic, over a field other than `ℝ` or `ℂ`), and for `r` near `t` the differential of
`F r` at `x`, applied to `v`, is `β r`, then the differential at `x` of the parameter derivative
`y ↦ ∂ᵣ F (r, y)` at `r = t`, applied to `v`, is `β' t`. So the parameter derivative of a family of
primitives of one-forms is a primitive of the parameter derivative of the forms. -/
theorem mvfderiv_deriv_apply_of_mvfderiv_eq
    (hF : ContMDiffAt (𝓘(𝕜).prod I) 𝓘(𝕜, F') (minSmoothness 𝕜 2) (uncurry F) (t, x))
    {v : TangentSpace I x} {β : 𝕜 → F'} (hβ : ∀ᶠ r in 𝓝 t, mvfderiv I (F r) x v = β r) :
    mvfderiv I (fun y ↦ deriv (fun r ↦ F r y) t) x v = deriv β t :=
  ((hasDerivAt_mvfderiv_apply hF v).congr_of_eventuallyEq (hβ.mono fun _ h ↦ h.symm)).deriv.symm

section DirectionField

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {f : ℝ → M₀ → ℝ} {t₀ : ℝ} {x₀ : M₀}

/-- Differentiating a jointly `C^n` scalar family along a `C^m` direction field gives
a jointly `C^m` family on a `C^(m+1)` manifold when `m + 1 ≤ n`. -/
theorem contMDiffAt_mvfderiv_family_apply
    {n m : ℕ∞ω} [IsManifold I₀ (m + 1) M₀] (hmn : m + 1 ≤ n)
    (hf : ContMDiffAt (𝓘(ℝ).prod I₀) 𝓘(ℝ) n (uncurry f) (t₀, x₀))
    {W : (y : M₀) → TangentSpace I₀ y}
    (hW : let : IsManifold I₀ 1 M₀ :=
        IsManifold.of_le (n := m + 1) (le_add_of_nonneg_left zero_le)
      ContMDiffAt I₀ I₀.tangent m (T% W) x₀) :
    ContMDiffAt (𝓘(ℝ).prod I₀) 𝓘(ℝ) m
      (fun p : ℝ × M₀ ↦ mvfderiv I₀ (f p.1) p.2 (W p.2)) (t₀, x₀) := by
  let : IsManifold I₀ 1 M₀ :=
    IsManifold.of_le (n := m + 1) (le_add_of_nonneg_left zero_le)
  refine contMDiffAt_iff_le_ne_infty.mpr fun k hk hk' ↦ ?_
  have hkm : k + 1 ≤ m + 1 := add_le_add_left hk 1
  have hkn : k + 1 ≤ n := hkm.trans hmn
  let : IsManifold I₀ (k + 1) M₀ := IsManifold.of_le (n := m + 1) hkm
  let : IsManifold I₀ k M₀ := IsManifold.of_le (n := k + 1) (le_add_of_nonneg_right zero_le_one)
  let : ContMDiffVectorBundle k E₀ (TangentSpace I₀ : M₀ → Type _) I₀ :=
    TangentBundle.contMDiffVectorBundle
  have hnearF := (contMDiffAt_iff_contMDiffAt_nhds
    (show k + 1 ≠ ∞ from mt ENat.add_one_eq_coe_top_iff.mp hk')).mp (hf.of_le hkn)
  have hnearW : ∀ᶠ q : ℝ × M₀ in 𝓝 (t₀, x₀), ContMDiffAt I₀ I₀.tangent k (T% W) q.2 :=
    continuous_snd.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds hk').mp (hW.of_le hk))
  obtain ⟨U, hsub, hU, hp⟩ := mem_nhds_iff.mp (hnearF.and hnearW)
  have hFU : ContMDiffOn (𝓘(ℝ).prod I₀) 𝓘(ℝ) (k + 1) (uncurry f) U :=
    fun q hq ↦ (hsub hq).1.contMDiffWithinAt
  have hWU : ContMDiffOn (𝓘(ℝ).prod I₀) I₀.tangent k
      (fun q : ℝ × M₀ ↦ (⟨q.2, W q.2⟩ : TangentBundle I₀ M₀)) U :=
    fun q hq ↦ ((hsub hq).2.comp q contMDiffAt_snd).contMDiffWithinAt
  exact (hFU.contMDiffOn_mvfderiv_snd_apply hU hWU le_rfl (t₀, x₀) hp).contMDiffAt
    (hU.mem_nhds hp)

variable [IsManifold I₀ ∞ M₀] in
/-- The time derivative commutes with two spatial directional derivatives for a jointly
`C³` family and a fixed `C²` inner direction field. -/
theorem hasDerivAt_mvfderiv_mvfderiv_family_apply
    (hf : ContMDiffAt (𝓘(ℝ).prod I₀) 𝓘(ℝ) 3 (uncurry f) (t₀, x₀))
    {W : (y : M₀) → TangentSpace I₀ y} (hW : ContMDiffAt I₀ I₀.tangent 2 (T% W) x₀)
    (u : TangentSpace I₀ x₀) :
    HasDerivAt (fun s ↦ mvfderiv I₀ (fun y ↦ mvfderiv I₀ (f s) y (W y)) x₀ u)
      (mvfderiv I₀ (fun y ↦ mvfderiv I₀ (fun z ↦ deriv (fun s ↦ f s z) t₀) y (W y)) x₀ u) t₀ := by
  let : IsManifold I₀ ((2 : ℕ∞ω) + 1) M₀ :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hd := hasDerivAt_mvfderiv_apply (t := t₀) (x := x₀)
    (F := fun s y ↦ mvfderiv I₀ (f s) y (W y))
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact contMDiffAt_mvfderiv_family_apply (by norm_num) hf hW) u
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
    (hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))
  have heq : (fun y ↦ deriv (fun s ↦ mvfderiv I₀ (f s) y (W y)) t₀) =ᶠ[𝓝 x₀]
      fun y ↦ mvfderiv I₀ (fun z ↦ deriv (fun s ↦ f s z) t₀) y (W y) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnear]
      with y hy
    exact (hasDerivAt_mvfderiv_apply (F := f)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact hy) (W y)).deriv
  exact hd.congr_deriv (congrArg (· u) heq.mvfderiv_eq)

end DirectionField

section ManifoldParameter

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  [IsManifold J 1 P] {G : P → M → F'} {p : P}

/-- **Regularity of the differential in a manifold parameter.** If a family `G : P → M → F'` is
jointly `C^n` at `(p, x)`, then the differential `d (G r) x`, as a function of `r` with values in
the covectors `E →L[𝕜] F'` on the model space of `T_x M`, is `C^m` at `p` for every `m` with
`m + 1 ≤ n`. -/
theorem contMDiffAt_mvfderiv_of_contMDiffAt_uncurry
    (hG : ContMDiffAt (J.prod I) 𝓘(𝕜, F') n (uncurry G) (p, x)) (hmn : m + 1 ≤ n) :
    ContMDiffAt (M' := E →L[𝕜] F') J 𝓘(𝕜, E →L[𝕜] F') m (fun r ↦ mvfderiv I (G r) x) p := by
  refine (hG.mfderiv G (fun _ ↦ x) contMDiffAt_const hmn).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ ?_)
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  -- With the base point of `M` fixed, the source coordinate change is the derivative of the inverse
  -- chart at its own centre, which is the identity, and the target coordinate change is that of the
  -- model space `F'`. `erw` sees through the tangent spaces of `E` and `F'`, which are the model
  -- spaces themselves.
  erw [TangentBundle.symmL_trivializationAt (mem_chart_source H x),
    mfderivWithin_range_extChartAt_symm, TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- For a jointly `C¹` family `G : P → M → F'`, the differential `d (G r) x` at a fixed point `x`
is continuous in `r`. -/
theorem continuous_mvfderiv (hG : ContMDiff (J.prod I) 𝓘(𝕜, F') 1 (uncurry G)) (x : M) :
    Continuous fun r ↦ mvfderiv I (G r) x :=
  -- `contMDiffAt_mvfderiv_of_contMDiffAt_uncurry` views the differentials in `E →L[𝕜] F'`, for the
  -- model space `E`, which is `TangentSpace I x` by definition.
  continuous_iff_continuousAt.2 fun r ↦
    (contMDiffAt_mvfderiv_of_contMDiffAt_uncurry (m := 0) (hG (r, x)) (by simp)).continuousAt

/-- For a jointly `C¹` family `G : P → M → F'` and a tangent vector `v` at a point of `M`, the
function `r ↦ d (G r) v` is continuous. -/
theorem continuous_mvfderiv_apply (hG : ContMDiff (J.prod I) 𝓘(𝕜, F') 1 (uncurry G))
    (v : TangentSpace I x) : Continuous fun r ↦ mvfderiv I (G r) x v :=
  (continuous_mvfderiv hG x).eval_const v

end ManifoldParameter

section Velocity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] {Γ : 𝕜 × M → N}

/-- The velocity `q ↦ dΓ_q (1, 0)` of a `C^n` map out of `𝕜 × M` is a `C^m` section along it when
`m + 1 ≤ n`. -/
theorem contMDiff_mfderiv_apply_one_zero
    (hΓ : ContMDiff (𝓘(𝕜, 𝕜).prod I) J n Γ) (hmn : m + 1 ≤ n) :
    ContMDiff (𝓘(𝕜, 𝕜).prod I) J.tangent m fun q =>
      TotalSpace.mk' E' (Γ q) (mfderiv (𝓘(𝕜, 𝕜).prod I) J Γ q ((1 : 𝕜), (0 : E))) := by
  have hclock : ContMDiff 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m
      (fun s : 𝕜 => (⟨s, (1 : 𝕜)⟩ : TangentBundle 𝓘(𝕜, 𝕜) 𝕜)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hunit : ContMDiff (𝓘(𝕜, 𝕜).prod I) (𝓘(𝕜, 𝕜).prod I).tangent m
      (fun q : 𝕜 × M => (⟨q, ((1 : 𝕜), (0 : E))⟩ : TangentBundle (𝓘(𝕜, 𝕜).prod I) (𝕜 × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(𝕜, 𝕜)) (M := 𝕜) (I' := I) (M' := M)).comp
      ((hclock.comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _)).comp contMDiff_snd))
  exact (hΓ.contMDiff_tangentMap hmn).comp hunit

end Velocity

end TauCeti.Manifold
