/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# The second fundamental form of an immersion into a level set

Let `f : M → N` be a map into a manifold with a Riemannian metric and a metric-compatible
covariant derivative `∇` on `TN`. If an ambient vector field `Y` is normal to `f` near `x`, the
pointwise Weingarten equation (`TauCeti.inner_alongMap_mfderiv_of_eventually_mem`) applied to the
pulled-back field `Y ∘ f`, whose covariant derivative along `f` is `∇_{df v} Y`
(`CovariantDerivative.alongMap_pullback`), gives

`⟪B_x(v, w), Y (f x)⟫ = -⟪∇_{df v} Y, df w⟫`

(`TauCeti.inner_immersionSecondFundamentalFormAt_eq_neg_inner`).

If `f` takes values in a level set of a `C²` function `ρ : N → ℝ` near `x`, the gradient of `ρ`
is such a field, and for the Levi-Civita connection `⟪∇_u grad ρ, w⟫` is the Hessian of `ρ`
(`ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient`). Hence

`⟪B_x(v, w), grad ρ⟫ = -Hess ρ(df v, df w)`

(`TauCeti.inner_immersionSecondFundamentalFormAt_mgradient`). In codimension one, with
`grad ρ ≠ 0` at `f x`, the normal space is the line spanned by `grad ρ`, so

`B_x(v, w) = -(Hess ρ(df v, df w) / |grad ρ|²) grad ρ`

(`TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`), and the shape operator of the
unit normal `ν = grad ρ / |grad ρ|` satisfies `⟪S_ν v, w⟫ = -Hess ρ(df v, df w) / |grad ρ|`
(`TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`).

For a regular sublevel `D = {ρ ≤ a}` the inclusion carries the inward unit normal to
`-grad ρ / |grad ρ|` (`TauCeti.mfderiv_inwardUnitNormal_scalarRegularSublevel`) and the boundary
second fundamental form is `II = Hess ρ / |grad ρ|` on the boundary tangent space
(`TauCeti.boundarySecondFundamentalForm_scalarRegularSublevel_apply`). So for an immersion with
values in the level set `{ρ = a}` these formulas read `B = II ν_in` and `⟪S_{ν_in} v, w⟫ = II`,
the comparison of RiemannianManifoldsWithConvexBoundary §3.6.

## Main results

* `TauCeti.inner_immersionSecondFundamentalFormAt_eq_neg_inner`: the Weingarten equation for an
  ambient field normal along `f`.
* `TauCeti.inner_immersionSecondFundamentalFormAt_mgradient`: `⟪B, grad ρ⟫ = -Hess ρ` on a level
  set.
* `TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`: the second fundamental form of a
  hypersurface in a level set.
* `TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`: its shape operator for the unit
  normal `grad ρ / |grad ρ|`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the Weingarten equation and hypersurfaces).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {x : M}

/-- **The Weingarten equation for an ambient normal field.** For a metric-compatible covariant
derivative `∇`, a map `f` which is `C²` at `x` and an ambient vector field `Y`, differentiable at
`f x` and normal to `f` near `x`, `⟪B_x(v, w), Y (f x)⟫ = -⟪∇_{df v} Y, df w⟫`. -/
theorem inner_immersionSecondFundamentalFormAt_eq_neg_inner
    {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (hf : ContMDiffAt I J 2 f x) {Y : Π y : N, TangentSpace J y} (hY : MDiffAt (T% Y) (f x))
    (hYn : ∀ᶠ y in 𝓝 x, Y (f y) ∈ orthogonalNormalSpace I J f y) (v w : TangentSpace I x) :
    ⟪immersionSecondFundamentalFormAt cov f x v w, Y (f x)⟫_ℝ =
      -⟪cov Y (f x) (mfderiv I J f x v), mfderiv I J f x w⟫_ℝ := by
  have hf1 : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hg := mdifferentiableAt_sectionCoord (F := F) id Y hY
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  have hν : MDifferentiableAt I 𝓘(ℝ, F)
      (sectionCoord ℝ (F := F) f (fun y ↦ Y (f y)) (f x)) x := by
    have h := sectionCoord_comp (𝕜 := ℝ) (F := F) (γ := id) (W := Y) f (f x)
    rw [Function.id_comp] at h
    rw [h]
    exact hg.comp x hf1
  have h := inner_alongMap_mfderiv_of_eventually_mem hcov hf hν hYn v w
  rw [alongMap_pullback cov f hf1 hY, ContinuousLinearMap.comp_apply] at h
  linarith

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The gradient of a function `ρ` which is constant along `f` near `x` is normal to `f` near
`x`. -/
theorem eventually_mgradient_mem_orthogonalNormalSpace (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) :
    ∀ᶠ y in 𝓝 x, mgradient J ρ (f y) ∈ orthogonalNormalSpace I J f y := by
  have hf' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have hρ' := hf.continuousAt.eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hρ)
  filter_upwards [hf', hρ', hlevel.eventually_nhds] with y hfy hρy hly
  refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
  have hconst : (ρ ∘ f) =ᶠ[𝓝 y] fun _ ↦ ρ (f x) := hly
  have hd : mfderiv I 𝓘(ℝ) (ρ ∘ f) y u = 0 := by
    rw [hconst.mfderiv_eq, mfderiv_const]
    rfl
  rw [mfderiv_comp y (hρy.mdifferentiableAt (by norm_num)) (hfy.mdifferentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply] at hd
  rw [inner_mgradient_right, mvfderiv_apply_eq_mfderiv_apply]
  exact hd

/-- **The second fundamental form paired with the gradient of a level function.** If `f` is `C²`
at `x` and takes values in a level set of a `C²` function `ρ` near `x`, then
`⟪B_x(v, w), grad ρ⟫ = -Hess ρ(df v, df w)` for the Levi-Civita connection of `N`. -/
theorem inner_immersionSecondFundamentalFormAt_mgradient (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (v w : TangentSpace I x) :
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x v w,
        mgradient J ρ (f x)⟫_ℝ =
      -hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  rw [inner_immersionSecondFundamentalFormAt_eq_neg_inner
      (isMetricCompatible_leviCivitaConnection J (M := N)) hf (mdifferentiableAt_mgradient hρ)
      (eventually_mgradient_mem_orthogonalNormalSpace hf hρ hlevel) v w,
    J.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- **The second fundamental form of a hypersurface in a level set.** If the normal space of `f`
at `x` is a line, `f` takes values in a level set of a `C²` function `ρ` near `x` and
`grad ρ ≠ 0` at `f x`, then `B_x(v, w) = -(Hess ρ(df v, df w) / |grad ρ|²) grad ρ`. -/
theorem immersionSecondFundamentalFormAt_eq_smul_mgradient (hf : ContMDiffAt I J 2 f x)
    (hline : finrank ℝ (orthogonalNormalSpace I J f x) = 1)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (hne : mgradient J ρ (f x) ≠ 0)
    (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x v w =
      -(hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) /
          ‖mgradient J ρ (f x)‖ ^ 2) • mgradient J ρ (f x) := by
  have hmem : mgradient J ρ (f x) ∈ orthogonalNormalSpace I J f x :=
    (eventually_mgradient_mem_orthogonalNormalSpace hf hρ hlevel).self_of_nhds
  have hne' : (⟨_, hmem⟩ : orthogonalNormalSpace I J f x) ≠ 0 := fun h0 ↦
    hne (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne').1 hline
    ⟨_, immersionSecondFundamentalFormAt_mem (cov := leviCivitaConnection J N) v w⟩
  have hc' : c • mgradient J ρ (f x) =
      immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x v w :=
    congrArg Subtype.val hc
  have hpair := inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w
  rw [← hc', inner_smul_left, real_inner_self_eq_norm_sq] at hpair
  have hpos : ‖mgradient J ρ (f x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  simp only [conj_trivial] at hpair
  rw [← hc']
  congr 1
  rw [← neg_div, eq_div_iff hpos, hpair]

/-- **The shape operator of a hypersurface in a level set.** Under the hypotheses of
`immersionSecondFundamentalFormAt_eq_smul_mgradient`, the shape operator of the unit normal
`ν = grad ρ / |grad ρ|` satisfies `⟪S_ν v, w⟫ = -Hess ρ(df v, df w) / |grad ρ|`. -/
theorem inner_immersionShapeOperatorAt_normalize_mgradient
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (v w : TangentSpace I x) :
    ⟪immersionShapeOperatorAt (leviCivitaConnection J N) f x
        (‖mgradient J ρ (f x)‖⁻¹ • mgradient J ρ (f x)) v, w⟫_ℝ =
      -hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) /
        ‖mgradient J ρ (f x)‖ := by
  rw [inner_immersionShapeOperatorAt, inner_smul_right,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w]
  ring

end TauCeti
