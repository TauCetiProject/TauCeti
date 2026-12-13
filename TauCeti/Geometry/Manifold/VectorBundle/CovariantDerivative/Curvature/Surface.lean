/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Mixed covariant derivatives on a parametrized surface

Let `f` be a parametrized surface in a manifold, a map of two real parameters `(q, r)`, and let
`W` be a vector field along it, so that `W q r` is a tangent vector at `f q r`. Covariant
differentiation along the two families of parameter curves gives two operators `D_q` and `D_r` on
such fields. They do not commute: their commutator is the curvature of the connection,

`D_q D_r W - D_r D_q W = R(∂_q f, ∂_r f) W`,

for any smooth connection on the tangent bundle, with no metric or torsion hypothesis. This is
the identity behind the second variation of energy and behind the fact that the variation field of
a family of geodesics is a Jacobi field.

Along a parameter curve, `D_q` and `D_r` are covariant differentiation along the uncurried surface
`(q, r) ↦ f q r` in the directions of the constant coordinate fields `∂_q` and `∂_r`
(`CovariantDerivative.alongMap_curveVelocity`). These fields have zero Lie bracket, so the identity
is the commutator of covariant derivatives along a map
(`CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`) for the source manifold `ℝ × ℝ`.

## Main results

* `CovariantDerivative.alongCurve_alongCurve_sub_alongCurve_alongCurve`: the commutator of the two
  covariant derivatives along a `C²` field on a parametrized surface is the curvature tensor.
* `CovariantDerivative.differentiableAt_sectionCoord_alongCurve`: the covariant derivatives of a
  `C²` field along the second-parameter curves form a differentiable field along the
  first-parameter curves.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Proposition 7.5.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 4, Lemma 4.1.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {f : ℝ → ℝ → M} {W : ∀ q r, TangentSpace I (f q r)} {u v : ℝ}

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along a curve `γ` in the parameter plane with velocity `d` at `t`, covariant differentiation of
a field on a parametrized surface is covariant differentiation along the uncurried surface in the
direction `d`. -/
private theorem alongCurve_comp_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {γ : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ d t)
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (γ t)) :
    alongCurve cov ((fun z : ℝ × ℝ ↦ f z.1 z.2) ∘ γ) (fun s ↦ V (γ s)) t =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (γ t) d := by
  have h := alongMap_curveVelocity (f := fun z : ℝ × ℝ ↦ f z.1 z.2) cov V
    hγ.differentiableAt.mdifferentiableAt hV
  rw [curveVelocity_eq_deriv, hγ.deriv] at h
  exact h.symm

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along the second-parameter curve through `(q, r)`, covariant differentiation of a field on a
parametrized surface is covariant differentiation along the uncurried surface in the direction
`∂_r = (0, 1)`. -/
private theorem alongCurve_snd_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {q r : ℝ} (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (q, r)) :
    alongCurve cov (f q) (fun r ↦ V (q, r)) r =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (q, r) ((0 : ℝ), (1 : ℝ)) :=
  alongCurve_comp_eq_alongMap cov (γ := fun t ↦ (q, t)) (d := ((0 : ℝ), (1 : ℝ)))
    ((hasDerivAt_const r q).prodMk (hasDerivAt_id r)) hV

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Along the first-parameter curve through `(q, r)`, covariant differentiation of a field on a
parametrized surface is covariant differentiation along the uncurried surface in the direction
`∂_q = (1, 0)`. -/
private theorem alongCurve_fst_eq_alongMap {V : Π z : ℝ × ℝ, TangentSpace I (f z.1 z.2)}
    {q r : ℝ} (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (V z)) (q, r)) :
    alongCurve cov (fun q ↦ f q r) (fun q ↦ V (q, r)) q =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) V (q, r) ((1 : ℝ), (0 : ℝ)) :=
  alongCurve_comp_eq_alongMap cov (γ := fun t ↦ (t, r)) (d := ((1 : ℝ), (0 : ℝ)))
    ((hasDerivAt_id q).prodMk (hasDerivAt_const q r)) hV

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Near `u`, the covariant derivatives of `W` along the second-parameter curves through `(q, v)`
are the covariant derivatives along the uncurried surface in the direction `∂_r`. -/
private theorem eventually_alongCurve_snd_eq_alongMap
    (hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (u, v)) :
    ∀ᶠ q in 𝓝 u, alongCurve cov (f q) (W q) v =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) (fun z ↦ W z.1 z.2) (q, v)
        ((0 : ℝ), (1 : ℝ)) :=
  ((continuous_id.prodMk continuous_const).tendsto u).eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hW) |>.mono fun _ hq ↦
      alongCurve_snd_eq_alongMap cov (V := fun z ↦ W z.1 z.2) (hq.mdifferentiableAt (by simp))

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Near `v`, the covariant derivatives of `W` along the first-parameter curves through `(u, r)`
are the covariant derivatives along the uncurried surface in the direction `∂_q`. -/
private theorem eventually_alongCurve_fst_eq_alongMap
    (hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (u, v)) :
    ∀ᶠ r in 𝓝 v, alongCurve cov (fun q ↦ f q r) (fun q ↦ W q r) u =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ ↦ f z.1 z.2) (fun z ↦ W z.1 z.2) (u, r)
        ((1 : ℝ), (0 : ℝ)) :=
  ((continuous_const.prodMk continuous_id).tendsto v).eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hW) |>.mono fun _ hr ↦
      alongCurve_fst_eq_alongMap cov (V := fun z ↦ W z.1 z.2) (hr.mdifferentiableAt (by simp))

/-- **Regularity of a covariant derivative across the surface.** For a `C²` vector field `W` along
a parametrized surface `f`, the covariant derivatives `D_r W (q, v)` along the second-parameter
curves form a field along the first-parameter curve `q ↦ f q v` whose reading in the chart at
`f u v` is differentiable at `u`. This is what the outer covariant derivative `D_q D_r W` and the
metric product rule along `q ↦ f q v` need. -/
theorem differentiableAt_sectionCoord_alongCurve
    (hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (u, v)) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun q ↦ f q v)
      (fun q ↦ alongCurve cov (f q) (W q) v) (f u v)) u := by
  have hγ : DifferentiableAt ℝ (fun q : ℝ ↦ (q, v)) u :=
    differentiableAt_id.prodMk (differentiableAt_const v)
  have hG := (cov.mdifferentiableAt_alongMap_apply (n := ∞) (by simp) hW
    ((TauCeti.contMDiff_tangentBundle_mk_const ((0 : ℝ), (1 : ℝ)) (n := 1) (u, v)).mdifferentiableAt
      one_ne_zero)).comp u hγ.mdifferentiableAt
  refine (differentiableAt_sectionCoord _ _ hG
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f u v))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_alongCurve_snd_eq_alongMap cov hW] with q hq
  rw [sectionCoord_apply, sectionCoord_apply, hq]

/-- **Mixed covariant derivatives commute up to curvature.** For a `C²` vector field `W` along a
parametrized surface `f`, the covariant derivative along the first-parameter curves of the
covariant derivatives along the second-parameter curves, minus the same derivatives taken in the
other order, is the curvature: `D_q D_r W - D_r D_q W = R(∂_q f, ∂_r f) W`. No metric or torsion
hypothesis on the connection is needed. -/
theorem alongCurve_alongCurve_sub_alongCurve_alongCurve
    (hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (u, v)) :
    alongCurve cov (fun q ↦ f q v) (fun q ↦ alongCurve cov (f q) (W q) v) u -
        alongCurve cov (f u) (fun r ↦ alongCurve cov (fun q ↦ f q r) (fun q ↦ W q r) u) v =
      cov.curvatureTensor (f u v) (curveVelocity I (fun q ↦ f q v) u) (curveVelocity I (f u) v)
        (W u v) := by
  have hX := (TauCeti.contMDiff_tangentBundle_mk_const ((1 : ℝ), (0 : ℝ)) (n := 1)
    (u, v)).mdifferentiableAt one_ne_zero
  have hY := (TauCeti.contMDiff_tangentBundle_mk_const ((0 : ℝ), (1 : ℝ)) (n := 1)
    (u, v)).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (u, v) :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp (u, v) hW).mdifferentiableAt
      (by norm_num)
  rw [alongCurve_congr cov _ _ (eventually_alongCurve_snd_eq_alongMap cov hW),
    alongCurve_fst_eq_alongMap cov (cov.mdifferentiableAt_alongMap_apply (n := ∞) (by simp) hW hY),
    alongCurve_congr cov _ _ (eventually_alongCurve_fst_eq_alongMap cov hW),
    alongCurve_snd_eq_alongMap cov (cov.mdifferentiableAt_alongMap_apply (n := ∞) (by simp) hW hX),
    curveVelocity_eq_mfderiv_fst hf, curveVelocity_eq_mfderiv_snd hf]
  -- The constant coordinate fields `∂_q` and `∂_r` have zero Lie bracket.
  have h := cov.alongMap_alongMap_sub_alongMap_alongMap (f := fun z : ℝ × ℝ ↦ f z.1 z.2)
    (V := fun z ↦ W z.1 z.2) hW hX hY
  rw [VectorField.mlieBracket_const_model_space, map_zero, sub_zero] at h
  exact h

end CovariantDerivative
