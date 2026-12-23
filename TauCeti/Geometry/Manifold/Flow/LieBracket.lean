/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie brackets, pullbacks along flows and commuting flows

Let `φ = flowOf X` be the maximal flow of a `C¹` vector field `X` on a `C²` boundaryless manifold
modelled on a finite-dimensional space. For a vector field `Y` differentiable at `φₜ x`, the
pullbacks `(φₛ^* Y)ₓ = (dφₛ)⁻¹ (Y (φₛ x))` have velocity `(φₜ^* [X, Y])ₓ` at time `t`
(`TauCeti.hasDerivAt_mpullback_flowOf_mlieBracket`). The field `X` need not be complete, and `Y`
is only differentiated at `φₜ x`. On a Banach space and for a globally Lipschitz field this is
`TauCeti.hasDerivAt_pullback_flowOfLipschitz`.

Consequently `Y` is preserved by the flow of `X` exactly when `[X, Y] = 0`. The statement is local
along trajectories: if `[X, Y]` vanishes at the points `φ_σ x`, `σ ∈ [[0, t]]`, then
`(φₜ^* Y)ₓ = Y x`, that is, `dφₜ (Y x) = Y (φₜ x)`
(`TauCeti.mfderiv_flowOf_apply_of_forall_mlieBracket_eq_zero`); conversely, preservation for short
times forces `[X, Y] x = 0` (`TauCeti.mlieBracket_eq_zero_of_eventually_mfderiv_flowOf_apply`).

So `φₛ` carries integral curves of `Y` to integral curves of `Y`, and the flows commute. Let `ψ`
be the maximal flow of a `C¹` field `Y`. If `ψₜ x` is defined, `φₛ` is defined along the segment
`ψ_τ x`, `τ ∈ [[0, t]]`, and `[X, Y]` vanishes near the rectangle of points `φ_σ (ψ_τ x)`, then
`ψₜ (φₛ x)` is defined and equals `φₛ (ψₜ x)`
(`TauCeti.flowOf_flowOf_comm_of_forall_mlieBracket_eventuallyEq_zero`).
Neither field need be complete. When `X` is complete, `[X, Y] = 0` if and only if
`φₛ ∘ ψₜ = ψₜ ∘ φₛ` for all `s` and `t` (`TauCeti.mlieBracket_eq_zero_iff_flowOf_flowOf_comm`). For
globally Lipschitz fields on a Banach space these are
`TauCeti.flowOfLipschitz_comm_of_forall_lieBracket_eq_zero` and
`TauCeti.lieBracket_eq_zero_iff_flowOfLipschitz_comm`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorems 9.38, 9.42 and 9.44 and Proposition 9.41.
-/

public section

open Set Filter VectorField
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {X Y : (x : M) → TangentSpace I x} {t : ℝ} {x : M}

variable (hX : CMDiff 1 (T% X))
include hX

/-- At a time `s` at which the flow through `x` is defined and lies in the source of the chart
`e` at `z`, the differential of `e ∘ φₛ` at `x` is invertible. -/
private theorem isInvertible_mfderiv_extChartAt_comp_flowOf {s : ℝ} {z : M}
    (hs : (s, x) ∈ flowDomain X) (hse : flowOf X s x ∈ (extChartAt I z).source) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf X s) x : E →L[ℝ] E).IsInvertible := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  rw [mfderiv_comp x (mdifferentiableAt_extChartAt (by simpa using hse))
    (mdifferentiableAt_flowOf_apply hX hs)]
  exact (isInvertible_mfderiv_extChartAt hse).comp (isInvertible_mfderiv_flowOf hX hs)

/-- Read through the chart `e` at `z`, the pullback of a vector field `Z` by the time-`s` map is
the inverse of the differential of `e ∘ φₛ` applied to the chart image of `Z (φₛ x)`. -/
private theorem mpullback_flowOf_apply_eq_inverse {s : ℝ} {z : M}
    (hs : (s, x) ∈ flowDomain X) (hse : flowOf X s x ∈ (extChartAt I z).source)
    (Z : (x : M) → TangentSpace I x) :
    (mpullback I I (flowOf X s) Z x : E) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf X s) x : E →L[ℝ] E).inverse
        (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf X s x) (Z (flowOf X s x))) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  rw [mpullback_apply, eq_comm,
    (isInvertible_mfderiv_extChartAt_comp_flowOf hX hs hse).inverse_apply_eq,
    mfderiv_comp x (mdifferentiableAt_extChartAt (by simpa using hse))
      (mdifferentiableAt_flowOf_apply hX hs), ContinuousLinearMap.comp_apply]
  exact congrArg _ ((isInvertible_mfderiv_flowOf hX hs).self_apply_inverse _).symm

/-- Near a time `t` at which the flow through `x` lies in the source of the chart `e` at `z`, the
pullback of a vector field `Z` by the time-`s` map is the inverse of the differential of `e ∘ φₛ`
applied to the coordinate expression of `Z` at `e (φₛ x)`. -/
private theorem eventuallyEq_mpullback_flowOf_inverse {z : M} (ht : (t, x) ∈ flowDomain X)
    (hte : flowOf X t x ∈ (extChartAt I z).source) (Z : (x : M) → TangentSpace I x) :
    (fun s ↦ (mpullback I I (flowOf X s) Z x : E)) =ᶠ[𝓝 t] fun s ↦
      (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf X s) x : E →L[ℝ] E).inverse
        (mpullbackWithin 𝓘(ℝ, E) I (extChartAt I z).symm Z (range I)
          (extChartAt I z (flowOf X s x))) := by
  have hopen : IsOpen {s : ℝ | (s, x) ∈ flowDomain X ∧ flowOf X s x ∈ (extChartAt I z).source} :=
    (isOpen_setOf_mem_flowDomain_and_flowOf_mem hX
      (isOpen_extChartAt_source (I := I) z)).preimage (continuous_id.prodMk continuous_const)
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  filter_upwards [hopen.mem_nhds ⟨ht, hte⟩] with s hs
  rw [I.range_eq_univ, mpullbackWithin_univ]
  exact (mpullback_flowOf_apply_eq_inverse hX hs.1 hs.2 Z).trans
    (congrArg _ (mpullback_extChartAt_symm_apply_eq_mfderiv Z hs.2
      (by simp [I.range_eq_univ])).symm)

/-- **The Lie derivative along a flow is the velocity of pulled-back vector fields.** Let `X` be a
`C¹` vector field with maximal flow `φ`, `(t, x)` a point of its domain and `Y` a vector field
differentiable at `φₜ x`. Then the pullbacks `(φₛ^* Y)ₓ = (dφₛ)⁻¹ (Y (φₛ x))` have velocity
`(φₜ^* [X, Y])ₓ` at time `t`. The field `X` need not be complete. -/
theorem hasDerivAt_mpullback_flowOf_mlieBracket (ht : (t, x) ∈ flowDomain X)
    (hY : MDiffAt (T% Y) (flowOf X t x)) :
    HasDerivAt (fun s ↦ (mpullback I I (flowOf X s) Y x : E))
      (mpullback I I (flowOf X t) (mlieBracket I X Y) x) t := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rwa [minSmoothness_of_isRCLikeNormedField]
  set z := flowOf X t x
  have hzs : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  set e := extChartAt I z
  set Xe := mpullbackWithin 𝓘(ℝ, E) I e.symm X (range I)
  set Ye := mpullbackWithin 𝓘(ℝ, E) I e.symm Y (range I)
  set J : ℝ → E →L[ℝ] E := fun s ↦ mfderiv I 𝓘(ℝ, E) (e ∘ flowOf X s) x
  have hJt : (J t).IsInvertible := isInvertible_mfderiv_extChartAt_comp_flowOf hX ht hzs
  have hrange : range I ∈ 𝓝 (e z) := by
    rw [I.range_eq_univ]
    exact univ_mem
  -- Read in the chart, the trajectory moves with the coordinate velocity of `X`, so the chart
  -- expression of `Y` along it has velocity `DYe (Xe)`.
  have hγ : HasDerivAt (e ∘ fun s ↦ flowOf X s x) (Xe (e z)) t :=
    (isMIntegralCurveAt_flowOf hX ht).hasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin hzs
  have hYe : DifferentiableAt ℝ Ye (e z) :=
    (hY.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem hzs).differentiableAt hrange
  have hw := hYe.hasFDerivAt.comp_hasDerivAt t hγ
  -- The differentials of `e ∘ φₛ` solve the variational equation `J' = DXe J`.
  have hJ : HasDerivAt J ((fderiv ℝ Xe (e z)).comp (J t)) t :=
    hasDerivAt_mfderiv_extChartAt_comp_flowOf hX ht hzs
  have hmain := hJ.clm_inverse_apply_of_completeSpace hJt hw
  -- Near `t` the pullback of `Y` is `J⁻¹` applied to the chart expression of `Y`.
  refine (hmain.congr_deriv ?_).congr_of_eventuallyEq
    (eventuallyEq_mpullback_flowOf_inverse hX ht hzs Y)
  -- The velocity is `J⁻¹ (DYe Xe - DXe Ye) = J⁻¹ [Xe, Ye]`, the chart image of `[X, Y]` pulled
  -- back.
  -- `rw` cannot be used below: `Xe` and `Ye` take values in tangent spaces of `E`, which are `E`
  -- only up to unfolding `TangentSpace`, so the rewrite motives are not type-correct.
  have hbr : (lieBracketWithin ℝ Xe Ye (range I) (e z) : E) =
      fderiv ℝ Ye (e z) (Xe (e z)) - fderiv ℝ Xe (e z) (Ye (e z)) :=
    (lieBracketWithin_of_mem_nhds hrange).trans (congrFun lieBracket_eq _)
  have hXY : (fderiv ℝ Xe (e z)).comp (J t) ((J t).inverse (Ye (e z))) =
      fderiv ℝ Xe (e z) (Ye (e z)) :=
    congrArg (fderiv ℝ Xe (e z)) (hJt.self_apply_inverse _)
  have hA : (J t).inverse (fderiv ℝ Ye (e z) (Xe (e z))) -
      (J t).inverse ((fderiv ℝ Xe (e z)).comp (J t) ((J t).inverse (Ye (e z)))) =
      (J t).inverse (mfderiv I 𝓘(ℝ, E) e z (mlieBracket I X Y z)) :=
    ((congrArg (fun v ↦ (J t).inverse (fderiv ℝ Ye (e z) (Xe (e z))) - (J t).inverse v)
      hXY).trans (map_sub (J t).inverse _ _).symm).trans
      (congrArg (J t).inverse (hbr.symm.trans
        (lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv hzs
          (hX.mdifferentiableAt one_ne_zero) hY)))
  exact hA.trans (mpullback_flowOf_apply_eq_inverse hX ht hzs _).symm

/-! ### Fields preserved by a flow -/

/-- **A field with vanishing bracket along a trajectory is preserved by the flow.** Let `(t, x)`
be a point of the flow domain of `X`. If `Y` is differentiable and `[X, Y]` vanishes at every
point `φ_σ x` with `σ ∈ [[0, t]]`, then the pullback `(φₜ^* Y)ₓ` is `Y x`. -/
theorem mpullback_flowOf_apply_eq_of_forall_mlieBracket_eq_zero (ht : (t, x) ∈ flowDomain X)
    (hY : ∀ σ ∈ uIcc 0 t, MDiffAt (T% Y) (flowOf X σ x))
    (hXY : ∀ σ ∈ uIcc 0 t, mlieBracket I X Y (flowOf X σ x) = 0) :
    mpullback I I (flowOf X t) Y x = Y x := by
  -- The pullbacks have velocity `φ_σ^* [X, Y] = 0` at every time `σ ∈ [[0, t]]`.
  have hd : ∀ σ ∈ uIcc 0 t, HasDerivWithinAt (F := E) (fun s ↦ mpullback I I (flowOf X s) Y x) 0
      (uIcc 0 t) σ := fun σ hσ ↦ by
    have h := hasDerivAt_mpullback_flowOf_mlieBracket hX
      (uIcc_subset_setOf_mem_flowDomain ht hσ) (hY σ hσ)
    have h0 : mpullback I I (flowOf X σ) (mlieBracket I X Y) x = 0 := by
      rw [mpullback_apply, hXY σ hσ, map_zero]
    rw [h0] at h
    exact h.hasDerivWithinAt
  have h := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ ↦ norm_zero.le) left_mem_uIcc right_mem_uIcc
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 (h.trans_eq (zero_mul _))),
    (funext (flowOf_zero X) : flowOf X 0 = id), mpullback_id]

/-- **The differential of the flow carries a field with vanishing bracket to itself.** Let
`(t, x)` be a point of the flow domain of `X`. If `Y` is differentiable and `[X, Y]` vanishes at
every point `φ_σ x` with `σ ∈ [[0, t]]`, then `dφₜ` sends `Y x` to `Y (φₜ x)`. -/
theorem mfderiv_flowOf_apply_of_forall_mlieBracket_eq_zero (ht : (t, x) ∈ flowDomain X)
    (hY : ∀ σ ∈ uIcc 0 t, MDiffAt (T% Y) (flowOf X σ x))
    (hXY : ∀ σ ∈ uIcc 0 t, mlieBracket I X Y (flowOf X σ x) = 0) :
    mfderiv I I (flowOf X t) x (Y x) = Y (flowOf X t x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  rw [← mpullback_flowOf_apply_eq_of_forall_mlieBracket_eq_zero hX ht hY hXY, mpullback_apply]
  exact (isInvertible_mfderiv_flowOf hX ht).self_apply_inverse _

/-- If `[X, Y] = 0` and `Y` is differentiable, the differential of every time map of the flow
of `X` carries `Y` to itself: `dφₜ (Y x) = Y (φₜ x)` wherever `φₜ x` is defined. -/
theorem mfderiv_flowOf_apply_of_mlieBracket_eq_zero (hY : MDiff (T% Y))
    (hXY : mlieBracket I X Y = 0) (ht : (t, x) ∈ flowDomain X) :
    mfderiv I I (flowOf X t) x (Y x) = Y (flowOf X t x) :=
  mfderiv_flowOf_apply_of_forall_mlieBracket_eq_zero hX ht (fun _ _ ↦ hY _)
    fun _ _ ↦ congrFun hXY _

/-- **A field preserved by the flow for short times has vanishing bracket.** If `Y` is
differentiable at `x` and `dφₛ (Y x) = Y (φₛ x)` for all times `s` near `0`, then
`[X, Y]` vanishes at `x`. -/
theorem mlieBracket_eq_zero_of_eventually_mfderiv_flowOf_apply (hY : MDiffAt (T% Y) x)
    (h : ∀ᶠ s in 𝓝 0, mfderiv I I (flowOf X s) x (Y x) = Y (flowOf X s x)) :
    mlieBracket I X Y x = 0 := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have h0 : ((0 : ℝ), x) ∈ flowDomain X := mem_flowDomain_zero (hX x)
  have hdom : ∀ᶠ s in 𝓝 (0 : ℝ), (s, x) ∈ flowDomain X :=
    (isOpen_setOf_mem_flowDomain hX continuous_id continuous_const).mem_nhds h0
  -- The pullbacks of `Y` are constant near time `0`, so their velocity `[X, Y] x` vanishes.
  have hc : HasDerivAt (F := E) (fun s ↦ mpullback I I (flowOf X s) Y x) 0 0 := by
    refine (hasDerivAt_const (𝕜 := ℝ) (F := E) 0 (Y x)).congr_of_eventuallyEq ?_
    filter_upwards [h, hdom] with s hs hsd
    rw [mpullback_apply, ← hs]
    exact (isInvertible_mfderiv_flowOf hX hsd).inverse_apply_self _
  have hd := hasDerivAt_mpullback_flowOf_mlieBracket hX h0 (by rwa [flowOf_zero])
  have := hd.unique hc
  rwa [(funext (flowOf_zero X) : flowOf X 0 = id), mpullback_id] at this

/-- **Lie brackets and invariance** [Lee, Thm. 9.42]. For a differentiable field `Y`, `[X, Y]`
vanishes if and only if the differential of every time map of the flow of `X` carries `Y` to
itself wherever it is defined. -/
theorem mlieBracket_eq_zero_iff_forall_mfderiv_flowOf_apply (hY : MDiff (T% Y)) :
    mlieBracket I X Y = 0 ↔ ∀ t x, (t, x) ∈ flowDomain X →
      mfderiv I I (flowOf X t) x (Y x) = Y (flowOf X t x) := by
  refine ⟨fun h t x ht ↦ mfderiv_flowOf_apply_of_mlieBracket_eq_zero hX hY h ht, fun h ↦ ?_⟩
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  funext x
  refine mlieBracket_eq_zero_of_eventually_mfderiv_flowOf_apply hX (hY x) ?_
  filter_upwards [(isOpen_setOf_mem_flowDomain hX continuous_id continuous_const).mem_nhds
    (mem_flowDomain_zero (hX x))] with s hs using h s x hs

/-! ### Commuting flows -/

/-- **Flows of fields with vanishing bracket commute** [Lee, Thm. 9.44]. Let `φ` and `ψ` be the
maximal flows of `X` and of a `C¹` field `Y`. Suppose that `ψₜ x` is defined, that `φₛ` is
defined at every point `ψ_τ x` with `τ ∈ [[0, t]]`, and that `[X, Y]` vanishes near every point
`φ_σ (ψ_τ x)` with `σ ∈ [[0, s]]` and `τ ∈ [[0, t]]`. Then `ψₜ (φₛ x)` is defined and
`φₛ (ψₜ x) = ψₜ (φₛ x)`.

The hypothesis on the whole rectangle cannot be weakened to both sides being defined: on the
universal cover of a punctured plane, with the lifts of the two coordinate fields, the two
composites can both be defined and lie on different sheets. -/
theorem flowOf_flowOf_comm_of_forall_mlieBracket_eventuallyEq_zero
    (hY : CMDiff 1 (T% Y)) {s : ℝ} (ht : (t, x) ∈ flowDomain Y)
    (hs : ∀ τ ∈ uIcc 0 t, (s, flowOf Y τ x) ∈ flowDomain X)
    (hXY : ∀ σ ∈ uIcc 0 s, ∀ τ ∈ uIcc 0 t,
      mlieBracket I X Y =ᶠ[𝓝 (flowOf X σ (flowOf Y τ x))] 0) :
    (t, flowOf X s x) ∈ flowDomain Y ∧ flowOf X s (flowOf Y t x) = flowOf Y t (flowOf X s x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  -- The points whose `φ`-trajectory up to time `s` stays where `[X, Y]` vanishes nearby form an
  -- open set `U`, on which `dφₛ` carries `Y` to itself.
  set U := {y | (s, y) ∈ flowDomain X ∧
    MapsTo (fun σ ↦ flowOf X σ y) (uIcc 0 s) (interior {z | mlieBracket I X Y z = 0})}
  have hU : IsOpen U := isOpen_iff_eventually.2 fun y hy ↦
    eventually_mem_flowDomain_and_mapsTo_flowOf hX isOpen_interior hy.1 hy.2
  have hφ : MDifferentiableOn I I (flowOf X s) U := fun y hy ↦
    (mdifferentiableAt_flowOf_apply hX hy.1).mdifferentiableWithinAt
  have hYU : ∀ y ∈ U, mfderiv I I (flowOf X s) y (Y y) = Y (flowOf X s y) := fun y hy ↦
    mfderiv_flowOf_apply_of_forall_mlieBracket_eq_zero hX hy.1
      (fun _ _ ↦ (hY _).mdifferentiableAt one_ne_zero) fun _ hσ ↦ interior_subset (hy.2 hσ)
  exact hφ.mem_flowDomain_and_apply_flowOf hU hY hY hYU ht fun τ hτ ↦
    ⟨hs τ hτ, fun σ hσ ↦ mem_interior_iff_mem_nhds.2 (hXY σ hσ τ hτ)⟩

/-- **Flows of commuting fields commute** [Lee, Thm. 9.44]. Let `φ` and `ψ` be the maximal flows
of `X` and of a `C¹` field `Y` with `[X, Y] = 0`. If `ψₜ x` is defined and `φₛ` is defined at
every point `ψ_τ x` with `τ ∈ [[0, t]]`, then `ψₜ (φₛ x)` is defined and
`φₛ (ψₜ x) = ψₜ (φₛ x)`. -/
theorem flowOf_flowOf_comm_of_mlieBracket_eq_zero (hY : CMDiff 1 (T% Y))
    (hXY : mlieBracket I X Y = 0) {s : ℝ} (ht : (t, x) ∈ flowDomain Y)
    (hs : ∀ τ ∈ uIcc 0 t, (s, flowOf Y τ x) ∈ flowDomain X) :
    (t, flowOf X s x) ∈ flowDomain Y ∧ flowOf X s (flowOf Y t x) = flowOf Y t (flowOf X s x) :=
  flowOf_flowOf_comm_of_forall_mlieBracket_eventuallyEq_zero hX hY ht hs
    fun _ _ _ _ ↦ hXY ▸ EventuallyEq.rfl

/-- **Flows commuting for short times force the bracket to vanish.** If `Y` is `C¹` and the
maximal flows `φ` of `X` and `ψ` of `Y` satisfy `φₛ (ψₜ x) = ψₜ (φₛ x)` for all `(s, t)` near
`(0, 0)`, then `[X, Y]` vanishes at `x`. -/
theorem mlieBracket_eq_zero_of_eventually_flowOf_flowOf_comm (hY : CMDiff 1 (T% Y))
    (hcomm : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      flowOf X p.1 (flowOf Y p.2 x) = flowOf Y p.2 (flowOf X p.1 x)) :
    mlieBracket I X Y x = 0 := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  refine mlieBracket_eq_zero_of_eventually_mfderiv_flowOf_apply hX
    ((hY x).mdifferentiableAt one_ne_zero) ?_
  rw [nhds_prod_eq] at hcomm
  filter_upwards [hcomm.curry, (isOpen_setOf_mem_flowDomain hX continuous_id
    continuous_const).mem_nhds (mem_flowDomain_zero (hX x))] with s hs hsd
  -- Differentiate `t ↦ φₛ (ψₜ x) = ψₜ (φₛ x)` at `t = 0`: the left side has velocity
  -- `dφₛ (Y x)` by the chain rule, the right side `Y (φₛ x)`.
  have hψ := (isMIntegralCurveAt_flowOf hY (mem_flowDomain_zero (hY x))).hasMFDerivAt
  have hφ : MDifferentiableAt I I (flowOf X s) (flowOf Y 0 x) := by
    rw [flowOf_zero]
    exact mdifferentiableAt_flowOf_apply hX hsd
  have hs' : (fun t ↦ flowOf X s (flowOf Y t x)) =ᶠ[𝓝 0] fun t ↦ flowOf Y t (flowOf X s x) := hs
  have hγ := ((isMIntegralCurveAt_flowOf hY
    (mem_flowDomain_zero (hY (flowOf X s x)))).hasMFDerivAt).congr_of_eventuallyEq_abuse hs'
  have h := DFunLike.congr_fun ((hφ.hasMFDerivAt.comp 0 hψ).mfderiv.symm.trans hγ.mfderiv) (1 : ℝ)
  rw [flowOf_zero, flowOf_zero] at h
  -- Both sides of `h` are the curve velocities at time `0` applied to `1`; the tangent spaces at
  -- `x` and `φₛ x` are both `E`, in which the equation is read.
  have h' : @Eq E (mfderiv I I (flowOf X s) x ((1 : ℝ) • Y x)) ((1 : ℝ) • Y (flowOf X s x)) := h
  rw [one_smul, one_smul] at h'
  exact h'

/-- **Commuting fields are those with commuting flows** [Lee, Thm. 9.44]. If `X` is complete and
`Y` is `C¹`, then `[X, Y] = 0` if and only if `φₛ ∘ ψₜ = ψₜ ∘ φₛ` for all times, where `φ` and `ψ`
are the maximal flows of `X` and `Y`. No completeness of `Y` is needed: where `ψₜ x` is
undefined, so is `ψₜ (φₛ x)`, and both sides take the junk value `φₛ x`. -/
theorem mlieBracket_eq_zero_iff_flowOf_flowOf_comm (hY : CMDiff 1 (T% Y))
    (hXc : IsCompleteVectorField X) :
    mlieBracket I X Y = 0 ↔ ∀ s t x, flowOf X s (flowOf Y t x) = flowOf Y t (flowOf X s x) := by
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  refine ⟨fun h s t x ↦ ?_, fun h ↦ funext fun x ↦
    mlieBracket_eq_zero_of_eventually_flowOf_flowOf_comm hX hY (.of_forall fun p ↦ h p.1 p.2 x)⟩
  by_cases ht : (t, x) ∈ flowDomain Y
  · exact (flowOf_flowOf_comm_of_mlieBracket_eq_zero hX hY h ht
      fun _ _ ↦ hXc.mem_flowDomain _ _).2
  -- If `ψₜ (φₛ x)` were defined, flowing back by `φ₋ₛ` would show that `ψₜ x` is defined.
  have hts : (t, flowOf X s x) ∉ flowDomain Y := fun hts ↦ ht <| by
    have h' := (flowOf_flowOf_comm_of_mlieBracket_eq_zero hX hY h hts
      (s := -s) fun _ _ ↦ hXc.mem_flowDomain _ _).1
    rwa [flowOf_neg_flowOf hX (hXc.mem_flowDomain s x)] at h'
  rw [flowOf_of_notMem ht, flowOf_of_notMem hts]

end TauCeti
