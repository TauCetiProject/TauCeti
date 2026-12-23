/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit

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
(`TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`). The last formula holds in any
codimension, and both of its sides vanish where `grad ρ = 0`.

For a regular value `a` of a smooth function `ρ`, the unit gradient `grad ρ / |grad ρ|` is a smooth
(`TauCeti.contMDiff_normalize_mgradient_of_forall_eq`) unit
(`TauCeti.IsRegularValue.norm_normalize_mgradient`) normal field
(`TauCeti.eventually_normalize_mgradient_mem_orthogonalNormalSpace`) along every smooth map with
values in the level set `ρ⁻¹(a)`, in particular along the inclusion of `ρ⁻¹(a)`.

For a regular sublevel `D = {ρ ≤ a}` the inclusion carries the inward unit normal to
`-grad ρ / |grad ρ|` (`TauCeti.mfderiv_inwardUnitNormal_scalarRegularSublevel`) and the boundary
second fundamental form is `II = Hess ρ / |grad ρ|` on the boundary tangent space
(`TauCeti.boundarySecondFundamentalForm_scalarRegularSublevel_apply`). So for an immersion with
values in the level set `{ρ = a}` these formulas read `⟪B, ν_in⟫ = II` and
`⟪S_{ν_in} v, w⟫ = II`, and in codimension one `B = II ν_in`.

## Main results

* `TauCeti.inner_immersionSecondFundamentalFormAt_eq_neg_inner`: the Weingarten equation for an
  ambient field normal along `f`.
* `TauCeti.inner_immersionSecondFundamentalFormAt_mgradient`: `⟪B, grad ρ⟫ = -Hess ρ` on a level
  set.
* `TauCeti.immersionSecondFundamentalFormAt_eq_smul_mgradient`: the second fundamental form of a
  hypersurface in a level set.
* `TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`: the shape operator of an
  immersion into a level set in the direction `grad ρ / |grad ρ|`, in any codimension.
* `TauCeti.contMDiff_normalize_mgradient_of_forall_eq`,
  `TauCeti.IsRegularValue.norm_normalize_mgradient` and
  `TauCeti.eventually_normalize_mgradient_mem_orthogonalNormalSpace`: the unit gradient is a
  smooth unit normal field along a map into a regular level set.
* `TauCeti.contMDiff_normalize_mgradient_regularLevel`,
  `TauCeti.norm_normalize_mgradient_regularLevel` and
  `TauCeti.normalize_mgradient_regularLevel_mem_orthogonalNormalSpace`: the unit gradient is a
  smooth unit normal field along a regular level set.
* `TauCeti.norm_immersionShapeOperatorAt_normalize_mgradient_add_smul_le`: the shape operator of
  an isometric immersion into a level set of a function whose Hessian is close to a multiple of
  the metric is close to a multiple of the identity.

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
  have hν := mdifferentiableAt_sectionCoord (F := F) f (fun y ↦ Y (f y)) (hY.comp x hf1)
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))
  have h := inner_alongMap_mfderiv_of_eventually_mem hcov hf hν hYn v w
  rw [alongMap_pullback cov f hf1 hY, ContinuousLinearMap.comp_apply] at h
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The gradient of a function `ρ` which is constant along `f` near `x` is normal to `f` near
`x`. -/
theorem eventually_mgradient_mem_orthogonalNormalSpace {ρ : N → ℝ}
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) :
    ∀ᶠ y in 𝓝 x, mgradient J ρ (f y) ∈ orthogonalNormalSpace I J f y := by
  filter_upwards [hlevel.eventually_nhds] with y hly
  exact mem_orthogonalNormalSpace_iff.2 fun u ↦ by
    rw [real_inner_comm]
    exact inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const y u hly

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The unit gradient of a function `ρ` which is constant along `f` near `x` is normal to `f` near
`x`. -/
theorem eventually_normalize_mgradient_mem_orthogonalNormalSpace {ρ : N → ℝ}
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) :
    ∀ᶠ y in 𝓝 x, NormedSpace.normalize (mgradient J ρ (f y)) ∈ orthogonalNormalSpace I J f y :=
  (eventually_mgradient_mem_orthogonalNormalSpace hlevel).mono fun _ hy ↦
    Submodule.smul_mem _ _ hy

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
      (eventually_mgradient_mem_orthogonalNormalSpace hlevel) v w,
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
    (eventually_mgradient_mem_orthogonalNormalSpace hlevel).self_of_nhds
  rw [immersionSecondFundamentalFormAt_eq_inner_div_norm_sq_smul hline hmem hne v w,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w, neg_div]

/-- **The shape operator of an immersion into a level set.** If `f` is `C²` at `x` and takes
values in a level set of a `C²` function `ρ` near `x`, then in the direction
`ν = grad ρ / |grad ρ|` the shape operator satisfies `⟪S_ν v, w⟫ = -Hess ρ(df v, df w) / |grad ρ|`.
This holds in any codimension; where `grad ρ = 0` both sides vanish. -/
theorem inner_immersionShapeOperatorAt_normalize_mgradient
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] (hf : ContMDiffAt I J 2 f x)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) (v w : TangentSpace I x) :
    ⟪immersionShapeOperatorAt (leviCivitaConnection J N) f x
        (NormedSpace.normalize (mgradient J ρ (f x))) v, w⟫_ℝ =
      -hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) /
        ‖mgradient J ρ (f x)‖ := by
  rw [inner_immersionShapeOperatorAt, NormedSpace.normalize, inner_smul_right,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel v w]
  ring

/-- **The shape operator of an isometric immersion into a level set.** Let `f` be `C²` at `x`,
with differential preserving inner products at `x`, and take values in a level set of a `C²`
function `ρ` near `x`. If on the orthogonal complement of `grad ρ` the Hessian of `ρ` is within
`C` of `c` times the metric, `|Hess ρ(u, w) - c ⟪u, w⟫| ≤ C |u| |w|`, then the shape operator in
the direction `ν = grad ρ / |grad ρ|` satisfies `|S_ν v + (c / |grad ρ|) v| ≤ (C / |grad ρ|) |v|`.
For `|grad ρ| = 1` this says that `S_ν` is within `C` of `-c` times the identity. -/
theorem norm_immersionShapeOperatorAt_normalize_mgradient_add_smul_le
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ v w : TangentSpace I x, ⟪v, w⟫_ℝ = ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ)
    {ρ : N → ℝ} (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x))
    (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x)) {c C : ℝ}
    (hH : ∀ u w : TangentSpace J (f x), ⟪mgradient J ρ (f x), u⟫_ℝ = 0 →
      ⟪mgradient J ρ (f x), w⟫_ℝ = 0 → |hessian J ρ (f x) u w - c * ⟪u, w⟫_ℝ| ≤ C * ‖u‖ * ‖w‖)
    (v : TangentSpace I x) :
    ‖immersionShapeOperatorAt (I := I) (leviCivitaConnection J N) f x
        (NormedSpace.normalize (mgradient J ρ (f x))) v + (c / ‖mgradient J ρ (f x)‖) • v‖ ≤
      C / ‖mgradient J ρ (f x)‖ * ‖v‖ := by
  set S := immersionShapeOperatorAt (I := I) (leviCivitaConnection J N) f x
    (NormedSpace.normalize (mgradient J ρ (f x)))
  set a := ‖mgradient J ρ (f x)‖
  -- The image of `df` is orthogonal to `grad ρ`, since `ρ ∘ f` is constant near `x`.
  have hlevel' : ρ ∘ f =ᶠ[𝓝 x] fun _ ↦ ρ (f x) := hlevel
  have hperp (u : TangentSpace I x) : ⟪mgradient J ρ (f x), mfderiv I J f x u⟫_ℝ = 0 :=
    inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const x u hlevel'
  have hnorm (u : TangentSpace I x) : ‖mfderiv I J f x u‖ = ‖u‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← hg]
  -- Paired with any `w`, the defect `S v + (c / a) v` is the Hessian defect of `ρ` on `df v`,
  -- `df w`, divided by `a`.
  have hpair (w : TangentSpace I x) : |⟪S v + (c / a) • v, w⟫_ℝ| ≤ C / a * ‖v‖ * ‖w‖ := by
    have h := hH _ _ (hperp v) (hperp w)
    rw [hnorm, hnorm, ← hg] at h
    have hdef : ⟪S v + (c / a) • v, w⟫_ℝ =
        -(hessian J ρ (f x) (mfderiv I J f x v) (mfderiv I J f x w) - c * ⟪v, w⟫_ℝ) / a := by
      rw [inner_add_left, inner_immersionShapeOperatorAt_normalize_mgradient hf hρ hlevel v w,
        real_inner_smul_left]
      ring
    rw [hdef, abs_div, abs_neg, abs_of_nonneg (norm_nonneg _), mul_assoc, div_mul_eq_mul_div,
      ← mul_assoc]
    exact div_le_div_of_nonneg_right h (norm_nonneg _)
  -- The bound at `w = v` gives `0 ≤ (C / a) |v|`, and the pairing bound is a dual-norm bound.
  have hCv : 0 ≤ C / a * ‖v‖ := by
    have hv := (abs_nonneg _).trans (hpair v)
    rcases (norm_nonneg v).eq_or_lt with hv0 | hvpos
    · rw [← hv0, mul_zero]
    · nlinarith
  rw [← innerSL_apply_norm (𝕜 := ℝ)]
  exact (innerSL ℝ _).opNorm_le_bound hCv fun w ↦ by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hpair w

end TauCeti

namespace TauCeti

open TauCeti.Manifold

variable {V G N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [J.Boundaryless] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {ρ : N → ℝ} {a : ℝ}

omit [IsManifold J ∞ N] [J.Boundaryless] in
/-- The unit gradient of `ρ` has norm one at every point where `ρ` takes a given regular value. -/
theorem IsRegularValue.norm_normalize_mgradient [IsManifold J 1 N]
    (hreg : IsRegularValue J 𝓘(ℝ) ρ a) {y : N} (hy : ρ y = a) :
    ‖NormedSpace.normalize (mgradient J ρ y)‖ = 1 :=
  NormedSpace.norm_normalize (hreg.isRegularPoint hy).mgradient_ne_zero

omit [IsManifold J ∞ N] [J.Boundaryless] in
/-- For a `C^k` metric, the unit gradient of a `C^{k+1}` function `ρ` is `C^k` along every `C^k`
map `ι` with values in the level set of a regular value of `ρ`. -/
theorem contMDiff_normalize_mgradient_of_forall_eq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {k : ℕ∞ω} [IsManifold J 1 N] [IsManifold J (k + 1) N]
    [IsContMDiffRiemannianBundle J k V (fun y : N ↦ TangentSpace J y)] {ι : M → N}
    (hι : ContMDiff I J k ι) (hρ : ContMDiff J 𝓘(ℝ) (k + 1) ρ)
    (hreg : IsRegularValue J 𝓘(ℝ) ρ a) (hlevel : ∀ x, ρ (ι x) = a) :
    ContMDiff I J.tangent k fun x ↦
      (⟨ι x, NormedSpace.normalize (mgradient J ρ (ι x))⟩ : TangentBundle J N) := fun x ↦
  (contMDiffAt_normalize_mgradient (hρ (ι x))
    (hreg.isRegularPoint (hlevel x)).mgradient_ne_zero).comp x (hι x)

/-- The unit gradient along the inclusion of a regular level set is smooth. -/
theorem contMDiff_normalize_mgradient_regularLevel
    [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] {n : ℕ}
    (hρ : ContMDiff J 𝓘(ℝ) ∞ ρ) (hreg : IsRegularValue J 𝓘(ℝ) ρ a)
    (hn : finrank ℝ V - finrank ℝ ℝ = n) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hρ x).of_le (by simp)) hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) J.tangent ∞ fun q : {x : N // ρ x = a} ↦
      (⟨q, NormedSpace.normalize (mgradient J ρ q)⟩ : TangentBundle J N) := by
  let := regularLevelChartedSpace (fun x _ ↦ (hρ x).of_le (by simp)) hreg hn
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  exact contMDiff_normalize_mgradient_of_forall_eq
    (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hρ x) hreg hn).contMDiff
    (by simpa using hρ) hreg Subtype.property

omit [IsManifold J ∞ N] [J.Boundaryless] in
/-- The unit gradient of `ρ` has norm one at every point of a regular level set of `ρ`. -/
theorem norm_normalize_mgradient_regularLevel [IsManifold J 1 N]
    (hreg : IsRegularValue J 𝓘(ℝ) ρ a) (q : {x : N // ρ x = a}) :
    ‖NormedSpace.normalize (mgradient J ρ q)‖ = 1 :=
  hreg.norm_normalize_mgradient q.property

/-- The unit gradient of `ρ` is a normal vector of a regular level set of `ρ`. -/
theorem normalize_mgradient_regularLevel_mem_orthogonalNormalSpace {n : ℕ}
    (hρ : ContMDiff J 𝓘(ℝ) ∞ ρ) (hreg : IsRegularValue J 𝓘(ℝ) ρ a)
    (hn : finrank ℝ V - finrank ℝ ℝ = n) (q : {x : N // ρ x = a}) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hρ x).of_le (by simp)) hreg hn
    NormedSpace.normalize (mgradient J ρ q) ∈
      orthogonalNormalSpace 𝓘(ℝ, Fin n → ℝ) J (Subtype.val : {x : N // ρ x = a} → N) q := by
  let := regularLevelChartedSpace (fun x _ ↦ (hρ x).of_le (by simp)) hreg hn
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  exact (eventually_normalize_mgradient_mem_orthogonalNormalSpace
    (.of_forall fun y ↦ y.property.trans q.property.symm)).self_of_nhds

end TauCeti
