/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Smooth
public import TauCeti.Analysis.Fredholm.LevelSet.Tangent
public import TauCeti.Analysis.Fredholm.UniversalLevelSet
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.Analysis.Calculus.FDeriv.ParametricSum
import TauCeti.Analysis.Fredholm.SardSmale
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Parameter maps on universal Fredholm level sets

Let `f : E × Λ → F` be a parametrized equation and suppose that its total linearization at a
solution `(x, l)` is `D₁.coprod D₂`. When this linearization is surjective with complemented
kernel, `TauCeti.levelSetChart` parametrizes the universal level set near `(x, l)` by
`ker (D₁.coprod D₂)`. Composing its inverse with the projection to `Λ` gives the local parameter
map `TauCeti.levelSetParameterMap`.

This file calculates that map's derivative at the chart origin. It is exactly
`D₁.parameterProj D₂`, the linear parameter projection developed in
`TauCeti.Analysis.Fredholm.Parametric`. Every statement about that linear map therefore transfers
to the derivative at the origin: it is surjective exactly when `D₁` is, by
`TauCeti.surjective_fderiv_levelSetParameterMap_iff`; it has the same index as `D₁`, by
`TauCeti.index_fderiv_levelSetParameterMap`; and over a complete `RCLike` field it is Fredholm as
soon as `D₁` is, by `TauCeti.isFredholm_fderiv_levelSetParameterMap`.

The same calculation is then carried out at the other points of the chart, where the level set may
have turned and the derivative of the inverse chart is described in general by the kernel section
of `TauCeti.Analysis.Fredholm.LevelSet.Tangent` rather than by an inclusion. That upgrades the
regularity criterion from the chart origin to a whole neighbourhood of it, and the file closes
with local Sard--Smale in the resulting geometric form: the parameters near `l` which carry a
nearby solution where the fixed-parameter linearization fails to be surjective form a closed
nowhere dense set of values. The regularity required of `f` is Smale's threshold
`k > max (index D₁, 0)`, which does not depend on the kernel of `D₁`.

These results are the local nonlinear calculation in the parametric transversality package of
McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.3. Passing
from this one chart to a residual set of parameters for a whole universal moduli space requires
smooth compatibility and a countable cover, and is not asserted here.

## Main results

* `TauCeti.hasStrictFDerivAt_levelSetParameterMap`: the derivative at the chart origin is the
  linear parameter projection.
* `TauCeti.levelSetParameterMap_levelSetChart`: on the chart source, the local parameter map is
  the parameter projection of the universal level set.
* `TauCeti.exists_apply_levelSetParameterMap_eq`: every value of the local parameter map is a
  parameter at which the equation has a solution.
* `TauCeti.surjective_fderiv_levelSetParameterMap_iff`: the chart origin is a regular point of the
  local parameter map exactly when the fixed-parameter linearization is surjective.
* `TauCeti.index_fderiv_levelSetParameterMap`: that derivative has the index of the
  fixed-parameter linearization.
* `TauCeti.isFredholm_fderiv_levelSetParameterMap`: over a complete normed field, that
  derivative is Fredholm as soon as the fixed-parameter linearization is.
* `TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints_levelSetParameterMap`:
  local Sard--Smale for the parameter map of a universal level set.
* `TauCeti.hasFDerivAt_levelSetParameterMap_of_mem`: the derivative of the local parameter map at
  a nearby chart point.
* `TauCeti.surjective_fderiv_levelSetParameterMap_iff_of_mem`: a nearby chart point is a regular
  point of the local parameter map exactly when the linearization of the equation at the solution
  it names is surjective.
* `TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_not_surjective_levelSetParameterMap`:
  local parametric transversality.
* `TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl`: local parametric
  transversality as a neighbourhood of a solution in the level set together with one nowhere dense
  set of parameters.
* `TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl`: the same, stated
  for a map whose derivative at the solution is a given universal operator `D.coprod T`.
* `TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul`: the same, for
  the family `S + ∑ cᵢ Nᵢ` of maps perturbed by finitely many variations.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix A.3.
* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965),
  861--866.
-/

public section

open Function Module Set
open scoped ContDiff Topology

namespace TauCeti

variable {K E Λ F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup Λ] [NormedSpace K Λ] [CompleteSpace Λ]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
variable {f : E × Λ → F} {D₁ : E →L[K] F} {D₂ : Λ →L[K] F}
variable {x : E} {l : Λ} {c : F}

/-- The local projection from a universal level set to its parameter space, written in the
regular-level-set chart at `(x, l)`.

The function is meaningful on the target of the level-set chart, a neighbourhood of the origin.
As with `TauCeti.levelSetChart`, its value outside that target is an irrelevant total extension. -/
noncomputable def levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) : (D₁.coprod D₂).ker → Λ :=
  fun k ↦ (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
    ↥{z | f z = c}) : E × Λ).2

/-- The local parameter map reads the parameter component of the inverse level-set chart. -/
@[simp]
theorem levelSetParameterMap_apply
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) (k : (D₁.coprod D₂).ker) :
    levelSetParameterMap hf hD hker hxl k =
      (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
        ↥{z | f z = c}) : E × Λ).2 := by
  unfold levelSetParameterMap
  rfl

/-- At the chart origin, the local parameter map returns the base parameter. -/
theorem levelSetParameterMap_zero
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    levelSetParameterMap hf hD hker hxl 0 = l := by
  rw [levelSetParameterMap_apply, levelSetChart_symm_zero]

/-- On the source of the level-set chart, the local parameter map really is the parameter
projection of the universal level set: it sends the chart image of a solution `z` back to the
parameter component of `z`. -/
theorem levelSetParameterMap_levelSetChart
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) {z : ↥{z | f z = c}}
    (hz : z ∈ (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).source) :
    levelSetParameterMap hf hD hker hxl
        (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl z) = ((z : E × Λ)).2 := by
  rw [levelSetParameterMap_apply,
    (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).left_inv hz]

/-- Every value of the local parameter map is a parameter for which the equation has a solution:
the chart parametrizes the universal level set, so the point it produces solves the equation at
the parameter that the map returns. -/
theorem exists_apply_levelSetParameterMap_eq
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) (k : (D₁.coprod D₂).ker) :
    ∃ x' : E, f (x', levelSetParameterMap hf hD hker hxl k) = c := by
  refine ⟨(((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
    ↥{z | f z = c}) : E × Λ).1, ?_⟩
  rw [levelSetParameterMap_apply]
  exact ((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k).property

/-- The local parameter map is as smooth at the chart origin as the parametrized equation. -/
theorem contDiffAt_levelSetParameterMap {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hcont : ContDiffAt K n f (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    ContDiffAt K n (levelSetParameterMap hf hD hker hxl) 0 := by
  have hchart := contDiffAt_coe_levelSetChart_symm hf hcont
    (LinearMap.range_eq_top.mpr hD) hker hxl
  rw [funext fun k ↦ levelSetParameterMap_apply hf hD hker hxl k]
  exact hchart.snd

/-- The derivative at the chart origin of the local parameter map is the restriction of the
ambient parameter projection to the kernel of the total linearization. -/
theorem hasStrictFDerivAt_levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    HasStrictFDerivAt (levelSetParameterMap hf hD hker hxl)
      (D₁.parameterProj D₂) 0 := by
  have hchart := hasStrictFDerivAt_coe_levelSetChart_symm hf
    (LinearMap.range_eq_top.mpr hD) hker hxl
  have hcomp := hchart.snd
  have hproj : D₁.parameterProj D₂ =
      (ContinuousLinearMap.snd K E Λ).comp (D₁.coprod D₂).ker.subtypeL := by
    ext v
    simp
  rw [hproj, funext fun k ↦ levelSetParameterMap_apply hf hD hker hxl k]
  exact hcomp

/-- The Fréchet derivative of the local parameter map at the chart origin is the linear
parameter projection. -/
@[simp]
theorem fderiv_levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    fderiv K (levelSetParameterMap hf hD hker hxl) 0 = D₁.parameterProj D₂ :=
  (hasStrictFDerivAt_levelSetParameterMap hf hD hker hxl).hasFDerivAt.fderiv

/-- **Regularity at the chart origin.** The derivative of the local parameter map at the chart
origin is surjective exactly when the fixed-parameter linearization is. This is the
transversality criterion the parametric package is aimed at, transported to the nonlinear map by
`TauCeti.fderiv_levelSetParameterMap`. -/
theorem surjective_fderiv_levelSetParameterMap_iff
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    Surjective (fderiv K (levelSetParameterMap hf hD hker hxl) 0) ↔ Surjective D₁ := by
  rw [fderiv_levelSetParameterMap]
  exact D₁.parameterProj_surjective_iff D₂ hD

/-- The derivative of the local parameter map at the chart origin has the same index as the
fixed-parameter linearization. Neither map is assumed Fredholm: both indices are differences of
`Module.finrank`s, junk values included. -/
theorem index_fderiv_levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    ContinuousLinearMap.index (fderiv K (levelSetParameterMap hf hD hker hxl) 0) =
      ContinuousLinearMap.index D₁ := by
  rw [fderiv_levelSetParameterMap]
  exact D₁.index_parameterProj D₂ hD

/-! ### The regularity criterion away from the chart origin -/

/-- The derivative of the local parameter map at a chart point of the coordinate neighbourhood:
the parameter component of the kernel section of the derivative of `f` there.

`TauCeti.hasStrictFDerivAt_levelSetParameterMap` is the case `k = 0`, where the kernel section is
the inclusion of `ker (D₁.coprod D₂)` and the composite is `D₁.parameterProj D₂`. -/
theorem hasFDerivAt_levelSetParameterMap_of_mem
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) {k : ↥(D₁.coprod D₂).ker}
    (hk : k ∈ (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).target)
    (hmem : (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
        ↥{z | f z = c}) : E × Λ) ∈
      hf.implicitCoordSource (LinearMap.range_eq_top.mpr hD) hker)
    {A : E × Λ →L[K] F}
    (hA : HasFDerivAt f A
      (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
        ↥{z | f z = c}) : E × Λ)) :
    HasFDerivAt (levelSetParameterMap hf hD hker hxl)
      ((ContinuousLinearMap.snd K E Λ).comp (A.kerSection (Classical.choose hker))) k := by
  have hchart := hasFDerivAt_coe_levelSetChart_symm_of_mem hf (LinearMap.range_eq_top.mpr hD)
    hker hxl hk hmem hA
  have hcomp := (ContinuousLinearMap.snd K E Λ).hasFDerivAt.comp k hchart
  refine hcomp.congr_of_eventuallyEq (.of_forall fun k' ↦ ?_)
  simp

/-- **Regularity away from the chart origin.** At a chart point of the coordinate neighbourhood,
the derivative of the local parameter map is surjective exactly when the fixed-parameter part of
the derivative of `f` there is.

This is `TauCeti.surjective_fderiv_levelSetParameterMap_iff` with the chart origin replaced by an
arbitrary nearby point: criticality of the local parameter map at `k` is failure of regularity of
the equation at the solution `k` names. No surjectivity hypothesis on the derivative at that
solution is needed, because `HasStrictFDerivAt.surjective_of_mem_implicitCoordSource` supplies it.
Every derivative is of the displayed coproduct shape, by
`ContinuousLinearMap.coprod_comp_inl_inr`. -/
theorem surjective_fderiv_levelSetParameterMap_iff_of_mem
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) {k : ↥(D₁.coprod D₂).ker}
    (hk : k ∈ (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).target)
    (hmem : (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
        ↥{z | f z = c}) : E × Λ) ∈
      hf.implicitCoordSource (LinearMap.range_eq_top.mpr hD) hker)
    {A₁ : E →L[K] F} {A₂ : Λ →L[K] F}
    (hA : HasFDerivAt f (A₁.coprod A₂)
      (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
        ↥{z | f z = c}) : E × Λ)) :
    Surjective (fderiv K (levelSetParameterMap hf hD hker hxl) k) ↔ Surjective A₁ := by
  have hinv := hf.isInvertible_prod_of_mem_implicitCoordSource
    (LinearMap.range_eq_top.mpr hD) hker hmem hA
  have hsurj : Surjective (A₁.coprod A₂) :=
    hf.surjective_of_mem_implicitCoordSource (LinearMap.range_eq_top.mpr hD) hker hmem hA
  rw [(hasFDerivAt_levelSetParameterMap_of_mem hf hD hker hxl hk hmem hA).fderiv]
  rw [← A₁.parameterProj_surjective_iff A₂ hsurj]
  have hfactor : ⇑((ContinuousLinearMap.snd K E Λ).comp
      ((A₁.coprod A₂).kerSection (Classical.choose hker))) =
      A₁.parameterProj A₂ ∘ (A₁.coprod A₂).kerEquivOfProd (Classical.choose hker) hinv :=
    funext fun v ↦ by simp
  rw [hfactor]
  exact ⟨fun h ↦ h.of_comp,
    fun h ↦ h.comp ((A₁.coprod A₂).kerEquivOfProd (Classical.choose hker) hinv).surjective⟩


section CompleteScalar

variable [CompleteSpace K]

/-- If the fixed-parameter linearization is Fredholm, then so is the derivative at the origin of
the local parameter map. -/
theorem isFredholm_fderiv_levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hxl : f (x, l) = c) (hD₁ : ContinuousLinearMap.IsFredholm D₁) :
    ContinuousLinearMap.IsFredholm
      (fderiv K (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl) 0) := by
  rw [fderiv_levelSetParameterMap]
  exact D₁.isFredholm_parameterProj D₂ hD₁

end CompleteScalar

section Real

variable {E Λ F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {f : E × Λ → F} {D₁ : E →L[ℝ] F} {D₂ : Λ →L[ℝ] F}
variable {x : E} {l : Λ} {c : F}

/-- **Criticality near the chart origin.** Eventually in `𝓝 0`, a point `k` lies in the target of
the level-set chart and the derivative of the local parameter map at `k` is surjective exactly when
the fixed-parameter part of the derivative of `f` at the solution `k` names is. This is
`TauCeti.surjective_fderiv_levelSetParameterMap_iff_of_mem` with its membership hypotheses
discharged on a neighbourhood of the origin; it needs only that `f` is differentiable near
`(x, l)`. -/
theorem eventually_mem_target_and_surjective_fderiv_levelSetParameterMap_iff
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hdiff : ∀ᶠ w in 𝓝 ((x, l) : E × Λ), DifferentiableAt ℝ f w) (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented) (hxl : f (x, l) = c) :
    ∀ᶠ k in 𝓝 (0 : (D₁.coprod D₂).ker),
      k ∈ (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).target ∧
      (Surjective (fderiv ℝ (levelSetParameterMap hf hD hker hxl) k) ↔
        Surjective ((fderiv ℝ f (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker
          hxl).symm k : ↥{z | f z = c}) : E × Λ)).comp (ContinuousLinearMap.inl ℝ E Λ))) := by
  set Φ := levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl with hΦ
  have hsource : hf.implicitCoordSource (LinearMap.range_eq_top.mpr hD) hker ∈
      𝓝 ((x, l) : E × Λ) :=
    (hf.isOpen_implicitCoordSource _ _).mem_nhds (hf.mem_implicitCoordSource _ _)
  have hval0 : ((Φ.symm 0 : ↥{z | f z = c}) : E × Λ) = (x, l) := by
    rw [hΦ, levelSetChart_symm_zero]
  have hcontAt : ContinuousAt (fun k ↦ ((Φ.symm k : ↥{z | f z = c}) : E × Λ)) 0 :=
    (hasStrictFDerivAt_coe_levelSetChart_symm hf (LinearMap.range_eq_top.mpr hD) hker
      hxl).continuousAt
  have hV : (fun k ↦ ((Φ.symm k : ↥{z | f z = c}) : E × Λ)) ⁻¹'
      (hf.implicitCoordSource (LinearMap.range_eq_top.mpr hD) hker ∩
        {w | DifferentiableAt ℝ f w}) ∈ 𝓝 (0 : (D₁.coprod D₂).ker) := by
    refine hcontAt.preimage_mem_nhds ?_
    rw [hval0]
    exact Filter.inter_mem hsource hdiff
  filter_upwards [Φ.open_target.mem_nhds
    (mem_levelSetChart_target hf (LinearMap.range_eq_top.mpr hD) hker hxl), hV] with k hk hkV
  refine ⟨hk, ?_⟩
  have hA : HasFDerivAt f
      (((fderiv ℝ f ((Φ.symm k : ↥{z | f z = c}) : E × Λ)).comp
          (ContinuousLinearMap.inl ℝ E Λ)).coprod
        ((fderiv ℝ f ((Φ.symm k : ↥{z | f z = c}) : E × Λ)).comp
          (ContinuousLinearMap.inr ℝ E Λ)))
      ((Φ.symm k : ↥{z | f z = c}) : E × Λ) := by
    rw [ContinuousLinearMap.coprod_comp_inl_inr]
    exact hkV.2.hasFDerivAt
  exact surjective_fderiv_levelSetParameterMap_iff_of_mem hf hD hker hxl hk hkV.1 hA

/-- **Local parametric Sard--Smale.** In a regular chart of a universal level set whose
fixed-parameter linearization is Fredholm, the critical values of the local parameter map coming
from a sufficiently small neighbourhood of the chart origin form a closed nowhere dense set.

The neighbourhood is contained in the target of the level-set chart, on which the local parameter
map really is the parameter projection of the universal level set rather than the irrelevant total
extension of `TauCeti.levelSetParameterMap`. It can also be confined to any prescribed
neighbourhood `U` of the chart origin, as
`TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints` allows; take `U = univ` for
the plain statement.

Here criticality is defined intrinsically for the local parameter map;
`TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_not_surjective_levelSetParameterMap`
rewrites it as failure of regularity of the original equation.

The differentiability threshold is Smale's, `n > max (index D₁, 0)`: the derivative of the local
parameter map at the chart origin, `D₁.parameterProj D₂`, has the same index as `D₁`, so this is
the threshold required by `TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints`. -/
theorem exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints_levelSetParameterMap
    {n : ℕ∞ω} {U : Set (D₁.coprod D₂).ker}
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hcont : ContDiffAt ℝ n f (x, l))
    (hD₁ : ContinuousLinearMap.IsFredholm D₁)
    (hD : Surjective (D₁.coprod D₂))
    (hxl : f (x, l) = c)
    (hn : ((D₁.index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hU : U ∈ 𝓝 (0 : (D₁.coprod D₂).ker)) :
    ∃ N ∈ 𝓝 (0 : (D₁.coprod D₂).ker),
      N ⊆ U ∩ (levelSetChart hf (LinearMap.range_eq_top.mpr hD)
        (hD₁.closedComplemented_ker_coprod hD) hxl).target ∧
      IsClosed (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl ''
        (N ∩ {k | ¬ Surjective (fderiv ℝ
          (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl) k)})) ∧
      IsNowhereDense (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl ''
        (N ∩ {k | ¬ Surjective (fderiv ℝ
          (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl) k)})) := by
  let g := levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl
  have hg : ContDiffAt ℝ n g 0 :=
    contDiffAt_levelSetParameterMap hf hcont hD (hD₁.closedComplemented_ker_coprod hD) hxl
  have hFred := isFredholm_fderiv_levelSetParameterMap hf hD hxl hD₁
  have hn'' : (((fderiv ℝ g 0).index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n := by
    rwa [index_fderiv_levelSetParameterMap]
  have htarget := (levelSetChart hf (LinearMap.range_eq_top.mpr hD)
    (hD₁.closedComplemented_ker_coprod hD) hxl).open_target.mem_nhds
      (mem_levelSetChart_target hf (LinearMap.range_eq_top.mpr hD)
        (hD₁.closedComplemented_ker_coprod hD) hxl)
  exact exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints hg hFred hn''
    (Filter.inter_mem hU htarget)

/-- **Local parametric transversality.** Near a regular solution of a parametrized equation whose
fixed-parameter linearization is Fredholm, the parameters carrying a nearby solution at which the
fixed-parameter linearization fails to be surjective form a closed nowhere dense set of values.

This is
`TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints_levelSetParameterMap` with
the intrinsic critical set of the local parameter map replaced by the geometric condition it
encodes: by `TauCeti.surjective_fderiv_levelSetParameterMap_iff_of_mem` the two agree at every
chart point close enough to the origin, so the statement is about non-regular parameters of the
original equation rather than about a chart. Every value of the parameter map really is a
parameter at which the equation has a solution, by
`TauCeti.exists_apply_levelSetParameterMap_eq`.

Only a neighbourhood of one solution is described: passing to a residual set of parameters for a
whole universal moduli space needs a countable cover, which is not asserted here. The regularity
hypothesis `hn` is Smale's threshold, as in
`TauCeti.exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints_levelSetParameterMap`. -/
theorem exists_mem_nhds_isClosed_isNowhereDense_image_not_surjective_levelSetParameterMap
    {n : ℕ∞ω} {U : Set (D₁.coprod D₂).ker}
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hcont : ContDiffAt ℝ n f (x, l))
    (hD₁ : ContinuousLinearMap.IsFredholm D₁)
    (hD : Surjective (D₁.coprod D₂))
    (hxl : f (x, l) = c)
    (hn : ((D₁.index.toNat + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hU : U ∈ 𝓝 (0 : (D₁.coprod D₂).ker)) :
    ∃ N ∈ 𝓝 (0 : (D₁.coprod D₂).ker),
      N ⊆ U ∩ (levelSetChart hf (LinearMap.range_eq_top.mpr hD)
        (hD₁.closedComplemented_ker_coprod hD) hxl).target ∧
      IsClosed (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl ''
        (N ∩ {k | ¬ Surjective ((fderiv ℝ f
          (((levelSetChart hf (LinearMap.range_eq_top.mpr hD)
              (hD₁.closedComplemented_ker_coprod hD) hxl).symm k : ↥{z | f z = c}) :
            E × Λ)).comp (ContinuousLinearMap.inl ℝ E Λ))})) ∧
      IsNowhereDense (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl ''
        (N ∩ {k | ¬ Surjective ((fderiv ℝ f
          (((levelSetChart hf (LinearMap.range_eq_top.mpr hD)
              (hD₁.closedComplemented_ker_coprod hD) hxl).symm k : ↥{z | f z = c}) :
            E × Λ)).comp (ContinuousLinearMap.inl ℝ E Λ))})) := by
  have hn1 : 1 ≤ n := (Nat.cast_le.mpr (Nat.le_add_left 1 _)).trans hn
  have hdiff : ∀ᶠ w in 𝓝 ((x, l) : E × Λ), DifferentiableAt ℝ f w := by
    filter_upwards [(hcont.of_le hn1).eventually (by simp)] with w hw
    exact hw.differentiableAt one_ne_zero
  obtain ⟨W, hW, hWopen, hW0⟩ := eventually_nhds_iff.1
    (eventually_mem_target_and_surjective_fderiv_levelSetParameterMap_iff hf hdiff hD
      (hD₁.closedComplemented_ker_coprod hD) hxl)
  obtain ⟨N, hN, hNsub, hNclosed, hNdense⟩ :=
    exists_mem_nhds_isClosed_isNowhereDense_image_criticalPoints_levelSetParameterMap
      hf hcont hD₁ hD hxl hn (Filter.inter_mem hU (hWopen.mem_nhds hW0))
  have hset : N ∩ {k | ¬ Surjective (fderiv ℝ
        (levelSetParameterMap hf hD (hD₁.closedComplemented_ker_coprod hD) hxl) k)} =
      N ∩ {k | ¬ Surjective ((fderiv ℝ f
        (((levelSetChart hf (LinearMap.range_eq_top.mpr hD)
            (hD₁.closedComplemented_ker_coprod hD) hxl).symm k : ↥{z | f z = c}) :
          E × Λ)).comp (ContinuousLinearMap.inl ℝ E Λ))} := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hkN
    exact not_congr (hW k (hNsub hkN).1.2).2
  refine ⟨N, hN, hNsub.trans (Set.inter_subset_inter_left _ Set.inter_subset_left), ?_, ?_⟩
  · rw [← hset]; exact hNclosed
  · rw [← hset]; exact hNdense

/-- **Local step of global parametric transversality.** Near a solution `z` of `f z = c` at which
`f` is smooth enough, the linearization in the fixed variable is Fredholm and the total
linearization is surjective, there is a neighbourhood `Q` of `z` in the level set and a nowhere
dense set of parameters containing the parameter of every point of `Q` where the fixed-variable
derivative fails to be surjective. -/
theorem exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    {f : E × Λ → F} {c : F} {n : ℕ∞ω} (z : {z : E × Λ | f z = c})
    (hcont : ContDiffAt ℝ n f z)
    (hFred : ContinuousLinearMap.IsFredholm
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E Λ)))
    (htotal : Surjective (fderiv ℝ f z))
    (hn : ((((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E Λ)).index.toNat + 1 : ℕ) :
        ℕ∞ω) ≤ n) :
    ∃ Q ∈ 𝓝 z, ∃ B : Set Λ, IsNowhereDense B ∧
      ∀ w : {z : E × Λ | f z = c}, w ∈ Q →
        ¬ Surjective ((fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ E Λ)) →
          (w : E × Λ).2 ∈ B := by
  let fixedDeriv (z : {z : E × Λ | f z = c}) : E →L[ℝ] F :=
    (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E Λ)
  let parameterDeriv (z : {z : E × Λ | f z = c}) : Λ →L[ℝ] F :=
    (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ E Λ)
  have hn0 : n ≠ 0 := by
    intro hnzero
    have hpos : (0 : ℕ∞ω) < (((fixedDeriv z).index.toNat + 1 : ℕ) : ℕ∞ω) := by
      simp
    exact (not_lt_of_ge (hn.trans_eq hnzero) hpos)
  have hstrict : HasStrictFDerivAt f ((fixedDeriv z).coprod (parameterDeriv z)) z := by
    simpa only [fixedDeriv, parameterDeriv,
      ContinuousLinearMap.coprod_comp_inl_inr] using
      hcont.hasStrictFDerivAt_fderiv hn0
  have hfixed : ContinuousLinearMap.IsFredholm (fixedDeriv z) := hFred
  have hsurj : Surjective ((fixedDeriv z).coprod (parameterDeriv z)) := by
    simpa only [fixedDeriv, parameterDeriv,
      ContinuousLinearMap.coprod_comp_inl_inr] using htotal
  obtain ⟨N, hNnhds, -, -, hNnowhere⟩ :=
    exists_mem_nhds_isClosed_isNowhereDense_image_not_surjective_levelSetParameterMap
      hstrict hcont hfixed hsurj z.property hn (U := univ) Filter.univ_mem
  let Φ := levelSetChart hstrict (LinearMap.range_eq_top.mpr hsurj)
    (hfixed.closedComplemented_ker_coprod hsurj) z.property
  let g := levelSetParameterMap hstrict hsurj
    (hfixed.closedComplemented_ker_coprod hsurj) z.property
  obtain ⟨Q₀, hQ₀nhds, hQ₀⟩ := exists_mem_nhds_forall_mem_source_and_levelSetChart_mem
    hstrict (LinearMap.range_eq_top.mpr hsurj) (hfixed.closedComplemented_ker_coprod hsurj)
        z.property
    hNnhds
  let Q : Set {z : E × Λ | f z = c} := Subtype.val ⁻¹' Q₀
  let B : Set Λ := g ''
    (N ∩ {k | ¬ Surjective ((fderiv ℝ f ((Φ.symm k : {z : E × Λ | f z = c}) : E × Λ)).comp
      (ContinuousLinearMap.inl ℝ E Λ))})
  have hQnhds : Q ∈ 𝓝 z := continuous_subtypeVal.continuousAt.preimage_mem_nhds hQ₀nhds
  refine ⟨Q, hQnhds, B, hNnowhere, ?_⟩
  intro w hwQ hwbad
  obtain ⟨hwsource, hwN⟩ := hQ₀ w hwQ
  have hwback : Φ.symm (Φ w) = w := Φ.left_inv hwsource
  have hwbad' : ¬ Surjective ((fderiv ℝ f ((Φ.symm (Φ w) : {z : E × Λ | f z = c}) : E × Λ)).comp
      (ContinuousLinearMap.inl ℝ E Λ)) := by
    rw [hwback]
    exact hwbad
  refine ⟨Φ w, ⟨hwN, hwbad'⟩, ?_⟩
  exact levelSetParameterMap_levelSetChart hstrict hsurj
    (hfixed.closedComplemented_ker_coprod hsurj) z.property hwsource

/-- **Local parametric transversality from the universal derivative.** Let `f z = c`, let `f` be
`Cⁿ` near `z` with derivative `D.coprod T` at `z`, where `D` is Fredholm, the ranges of `D` and `T`
together span `F`, and `n > max (index D, 0)`. Then there are a neighbourhood `U` of `z` and a
nowhere dense set `N` of parameters such that for every `l ∉ N`, at every solution `(x, l) ∈ U` of
`f (x, l) = c` the derivative of `f` in the fixed variable is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl {f : E × Λ → F} {c : F}
    {n : ℕ} {z : E × Λ} {D : E →L[ℝ] F} {T : Λ →L[ℝ] F} (hz : f z = c)
    (hcont : ContDiffAt ℝ n f z) (hf : HasFDerivAt f (D.coprod T) z) (hFred : D.IsFredholm)
    (htotal : D.range ⊔ T.range = ⊤) (hn : D.index.toNat < n) :
    ∃ U ∈ 𝓝 z, ∃ N : Set Λ, IsNowhereDense N ∧ ∀ x l, (x, l) ∈ U → f (x, l) = c → l ∉ N →
      Surjective ((fderiv ℝ f (x, l)).comp (ContinuousLinearMap.inl ℝ E Λ)) := by
  have hinl : (D.coprod T).comp (ContinuousLinearMap.inl ℝ E Λ) = D := by
    ext h : 1
    simp
  obtain ⟨Q, hQ, N, hN, hQN⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    (⟨z, hz⟩ : {z | f z = c}) hcont (by rwa [hf.fderiv, hinl])
    (by rwa [hf.fderiv, ContinuousLinearMap.surjective_coprod_iff])
    (by rw [hf.fderiv, hinl]; exact_mod_cast hn)
  obtain ⟨U, hU, hUQ⟩ := (mem_nhds_subtype _ _ _).1 hQ
  exact ⟨U, hU, N, hN, fun x l hxl h0 hlN ↦
    by_contra fun hns ↦ hlN (hQN ⟨(x, l), h0⟩ (hUQ hxl) hns)⟩

omit [CompleteSpace Λ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- **Local parametric transversality for finitely many variations.** Let `S` and `Nᵢ` be maps
between Banach spaces that are `Cⁿ` at `x₀`, let `(x₀, c₀)` solve `S x + ∑ cᵢ Nᵢ x = y`, let the
derivative `D` of `S + ∑ c₀ᵢ Nᵢ` at `x₀` be Fredholm with `n > max (index D, 0)`, and let the range
of `D` and the vectors `Nᵢ x₀` together span `F`. Then for `c` outside a nowhere dense set, the
derivative of `S + ∑ cᵢ Nᵢ` is onto at every solution `(x, c)` near `(x₀, c₀)`. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul {ι : Type*}
    [Fintype ι] {S : E → F} {N : ι → E → F} {n : ℕ} {x₀ : E} {c₀ : ι → ℝ} {y : F}
    (hS : ContDiffAt ℝ n S x₀) (hN : ∀ i, ContDiffAt ℝ n (N i) x₀)
    (h₀ : S x₀ + ∑ i, c₀ i • N i x₀ = y)
    (hFred : (fderiv ℝ S x₀ + ∑ i, c₀ i • fderiv ℝ (N i) x₀).IsFredholm)
    (hspan : (fderiv ℝ S x₀ + ∑ i, c₀ i • fderiv ℝ (N i) x₀).range ⊔
      Submodule.span ℝ (range fun i ↦ N i x₀) = ⊤)
    (hn : (fderiv ℝ S x₀ + ∑ i, c₀ i • fderiv ℝ (N i) x₀).index.toNat < n) :
    ∃ U ∈ 𝓝 (x₀, c₀), ∃ Z : Set (ι → ℝ), IsNowhereDense Z ∧ ∀ x c, (x, c) ∈ U →
      S x + ∑ i, c i • N i x = y → c ∉ Z →
        Surjective (fderiv ℝ S x + ∑ i, c i • fderiv ℝ (N i) x) := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.zero_le _).trans_lt hn |>.ne'
  -- `S` and every `Nᵢ` stay `Cⁿ`, hence strictly differentiable, on a neighbourhood of `x₀`.
  have hev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n S x ∧ ∀ i, ContDiffAt ℝ n (N i) x :=
    (hS.eventually (by simp)).and (Filter.eventually_all.2 fun i ↦ (hN i).eventually (by simp))
  have hf {x : E} (hx : ContDiffAt ℝ n S x ∧ ∀ i, ContDiffAt ℝ n (N i) x) (c : ι → ℝ) :=
    (hx.1.hasStrictFDerivAt_fderiv hn0).add_sum_smul_snd c
      fun i ↦ (hx.2 i).hasStrictFDerivAt_fderiv hn0
  have hcont : ContDiffAt ℝ n (fun q : E × (ι → ℝ) ↦ S q.1 + ∑ i, q.2 i • N i q.1) (x₀, c₀) :=
    (hS.comp _ contDiffAt_fst).add (ContDiffAt.sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ E (ι → ℝ))).contDiff.contDiffAt.smul
          ((hN i).comp _ contDiffAt_fst))
  obtain ⟨U, hU, Z, hZ, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_comp_inl
    (f := fun q : E × (ι → ℝ) ↦ S q.1 + ∑ i, q.2 i • N i q.1) (z := (x₀, c₀)) h₀ hcont
    (hf hev.self_of_nhds c₀).hasFDerivAt hFred
    (by rwa [LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]) hn
  refine ⟨U ∩ Prod.fst ⁻¹' {x | ContDiffAt ℝ n S x ∧ ∀ i, ContDiffAt ℝ n (N i) x},
    Filter.inter_mem hU (continuousAt_fst.preimage_mem_nhds hev), Z, hZ, fun x c hxc h hc ↦ ?_⟩
  have h' := hreg x c hxc.1 h hc
  rwa [(hf hxc.2 c).hasFDerivAt.fderiv, ContinuousLinearMap.coprod_comp_inl] at h'

end Real

end TauCeti

end
