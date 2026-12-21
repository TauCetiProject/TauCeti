/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie brackets and pullbacks of vector fields along flows

Let `φ = flowOf X` be the maximal flow of a `C¹` vector field `X` on a `C²` boundaryless manifold
modelled on a finite-dimensional space. For a vector field `Y` differentiable at `φₜ x`, the
pullbacks `(φₛ^* Y)ₓ = (dφₛ)⁻¹ (Y (φₛ x))` have velocity `(φₜ^* [X, Y])ₓ` at time `t`
(`TauCeti.hasDerivAt_mpullback_flowOf_mlieBracket`). The field `X` need not be complete, and `Y`
is only differentiated at `φₜ x`. On a Banach space and for a globally Lipschitz field this is
`TauCeti.hasDerivAt_pullback_flowOfLipschitz`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.38 and Proposition 9.41.
-/

public section

open Set Filter VectorField
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- In the chart `e` at `z`, the differential of the chart at a point `y` of its source sends the
value of a vector field to the value of its coordinate expression at `e y`. -/
private theorem mfderiv_extChartAt_apply_eq_mpullbackWithin {z y : M}
    (hy : y ∈ (extChartAt I z).source) (Z : (x : M) → TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z) y (Z y) : E) =
      mpullbackWithin 𝓘(ℝ, E) I (extChartAt I z).symm Z (range I) (extChartAt I z y) := by
  have h := (eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem Z hy).self_of_nhds
  rw [h, mpullback_apply]
  exact (isInvertible_mfderiv_extChartAt hy).self_apply_inverse _

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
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
  filter_upwards [hopen.mem_nhds ⟨ht, hte⟩] with s hs
  exact (mpullback_flowOf_apply_eq_inverse hX hs.1 hs.2 Z).trans
    (congrArg _ (mfderiv_extChartAt_apply_eq_mpullbackWithin hs.2 Z))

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

end TauCeti
