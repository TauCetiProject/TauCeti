/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth parametrizations of regular Fredholm level sets

At a point where a map between Banach spaces has surjective derivative with complemented kernel,
`TauCeti.levelSetChart` identifies its level set locally with that kernel. This file proves that
the inverse chart is, at the chart origin, as smooth as the original map, and computes its
derivative there: it is the canonical inclusion of the kernel into the ambient space.

The smoothness statement is Tau Ceti's
`HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm`, restricted to
the slice `{c} × ker f'` on which the chart is the implicit function. The derivative statement is
Mathlib's `HasStrictFDerivAt.to_implicitFunctionOfComplemented`, transported along the chart. The
geometric organization follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
2nd ed., Appendix A.3.

Together with `ContinuousLinearMap.IsFredholm.closedComplemented_ker_coprod`, which supplies the
complemented kernel of a surjective linearization whose fixed-parameter part is Fredholm, these
are the pointwise smoothness and derivative computation from which the smooth local input to the
parameter projection and Sard--Smale arguments is assembled.

Smoothness at the origin alone does not let two charts of the same level set be compared; the
final theorem removes that restriction. It is `C^n` at every point of the chart target whose
image lies in `HasStrictFDerivAt.implicitCoordSource`, the neighbourhood of the base point on which
the coordinate map of the implicit function theorem keeps an invertible derivative. Since that
neighbourhood is open and contains the base point, the inverse chart is smooth on a whole
neighbourhood of its origin, which is what smooth compatibility of charts needs.

## Main results

* `TauCeti.contDiffAt_coe_levelSetChart_symm`: the inverse regular-level-set chart, included into
  the ambient Banach space, is smooth at its origin.
* `TauCeti.hasStrictFDerivAt_coe_levelSetChart_symm`: its derivative there is the inclusion of the
  derivative's kernel.
* `TauCeti.contDiffAt_coe_levelSetChart_symm_of_mem`: it is smooth at every point of the chart
  target that the coordinate map's invertibility neighbourhood covers.
* `TauCeti.contDiffAt_coe_levelSetChartModel_symm`,
  `TauCeti.hasStrictFDerivAt_coe_levelSetChartModel_symm`: smoothness and derivative at the origin
  of the chart read in the model space `Fin n → K`.
* `TauCeti.contDiffAt_coe_levelSetChartModel_symm_of_mem`: the same smoothness away from the
  origin, for the chart read in the model space.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
variable {f : E → F} {f' : E →L[K] F} {a : E} {c : F}

/-- The inverse regular-level-set chart, followed by the inclusion into the ambient space, is as
smooth as the defining equation at the chart origin. -/
theorem contDiffAt_coe_levelSetChart_symm {n : ℕ∞ω} (hf : HasStrictFDerivAt f f' a)
    (hcont : ContDiffAt K n f a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    ContDiffAt K n
      (fun k ↦ (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E)) 0 := by
  subst c
  have hinverse :=
    hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm hcont hf' hker
  have hslice : ContDiffAt K n
      (fun k ↦ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm
        (f a, k)) 0 := by
    have hinner : ContDiffAt K n (fun k : f'.ker ↦ (f a, k)) 0 :=
      contDiffAt_const.prodMk contDiffAt_id
    simpa only [Function.comp_def] using hinverse.comp 0 hinner
  apply hslice.congr_of_eventuallyEq
  filter_upwards [(levelSetChart hf hf' hker rfl).open_target.mem_nhds
    (mem_levelSetChart_target hf hf' hker rfl)] with k hk
  exact levelSetChart_symm_apply hf hf' hker rfl hk

/-- The derivative at the origin of the inverse regular-level-set chart, included into the
ambient space, is the canonical inclusion of the derivative's kernel. -/
theorem hasStrictFDerivAt_coe_levelSetChart_symm (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) (ha : f a = c) :
    HasStrictFDerivAt
      (fun k ↦ (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E))
      f'.ker.subtypeL 0 := by
  subst c
  refine (hf.to_implicitFunctionOfComplemented hf' hker).congr_of_eventuallyEq ?_
  filter_upwards [(levelSetChart hf hf' hker rfl).open_target.mem_nhds
    (mem_levelSetChart_target hf hf' hker rfl),
    hf.eventually_implicitFunctionOfComplemented_eq hf' hker] with k hk hbridge
  rw [levelSetChart_symm_apply hf hf' hker rfl hk, hbridge]

/-- **The inverse regular-level-set chart is smooth away from its centre as well.** At a point `k`
of the chart target whose image lies in the neighbourhood
`HasStrictFDerivAt.implicitCoordSource` on which the implicit-function coordinate map keeps an
invertible derivative, the inverse chart is as smooth as the equation is there.

`TauCeti.contDiffAt_coe_levelSetChart_symm` is the case `k = 0`, where the hypotheses hold
automatically. -/
theorem contDiffAt_coe_levelSetChart_symm_of_mem {n : ℕ∞ω} (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) (ha : f a = c) {k : ↥f'.ker}
    (hk : k ∈ (levelSetChart hf hf' hker ha).target)
    (hmem : (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E) ∈
      hf.implicitCoordSource hf' hker)
    (hcont : ContDiffAt K n f (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E)) :
    ContDiffAt K n
      (fun k ↦ (((levelSetChart hf hf' hker ha).symm k : ↥{x | f x = c}) : E)) k := by
  subst c
  have hktarget : (f a, k) ∈
      (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target := by
    have hk' := hk
    rwa [levelSetChart_target, Set.mem_preimage] at hk'
  have hval : (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, k) =
      (((levelSetChart hf hf' hker rfl).symm k : ↥{x | f x = f a}) : E) :=
    (levelSetChart_symm_apply hf hf' hker rfl hk).symm
  have hinverse : ContDiffAt K n
      (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, k) := by
    refine hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hf' hker
      hktarget ?_ ?_
    · rw [hval]; exact hmem
    · rw [hval]; exact hcont
  have hslice : ContDiffAt K n
      (fun k' : ↥f'.ker ↦
        (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, k')) k := by
    have hinner : ContDiffAt K n (fun k' : ↥f'.ker ↦ (f a, k')) k :=
      contDiffAt_const.prodMk contDiffAt_id
    simpa only [Function.comp_def] using hinverse.comp k hinner
  apply hslice.congr_of_eventuallyEq
  filter_upwards [(levelSetChart hf hf' hker rfl).open_target.mem_nhds hk] with k' hk'
  exact levelSetChart_symm_apply hf hf' hker rfl hk'

/-- The inverse model chart, included into the ambient space, is as smooth at the origin of
`Fin n → K` as the defining equation is at the chart origin: the statement of
`TauCeti.contDiffAt_coe_levelSetChart_symm` for the chart `TauCeti.levelSetChartModel`. -/
theorem contDiffAt_coe_levelSetChartModel_symm [CompleteSpace K] {N : ℕ} {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hcont : ContDiffAt K n f a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (hfin : FiniteDimensional K ↥f'.ker)
    (hN : Module.finrank K ↥f'.ker = N) (ha : f a = c) :
    ContDiffAt K n
      (fun v ↦ (((levelSetChartModel hf hf' hker hfin hN ha).symm v : ↥{x | f x = c}) : E)) 0 := by
  simp only [levelSetChartModel_symm_apply]
  have h := contDiffAt_coe_levelSetChart_symm hf hcont hf' hker ha
  rw [← map_zero (f'.kerModelEquiv hfin hN).symm] at h
  exact h.comp 0 (((f'.kerModelEquiv hfin hN).symm : (Fin N → K) →L[K] ↥f'.ker).contDiff.contDiffAt)

/-- The derivative at the origin of the inverse model chart, included into the ambient space, is
the inclusion of the kernel of `f'` read through `ContinuousLinearMap.kerModelEquiv`: the
statement of `TauCeti.hasStrictFDerivAt_coe_levelSetChart_symm` for the chart
`TauCeti.levelSetChartModel`. -/
theorem hasStrictFDerivAt_coe_levelSetChartModel_symm [CompleteSpace K] {N : ℕ}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    (hfin : FiniteDimensional K ↥f'.ker) (hN : Module.finrank K ↥f'.ker = N) (ha : f a = c) :
    HasStrictFDerivAt
      (fun v ↦ (((levelSetChartModel hf hf' hker hfin hN ha).symm v : ↥{x | f x = c}) : E))
      (f'.ker.subtypeL ∘L ((f'.kerModelEquiv hfin hN).symm : (Fin N → K) →L[K] ↥f'.ker)) 0 := by
  simp only [levelSetChartModel_symm_apply]
  have h := hasStrictFDerivAt_coe_levelSetChart_symm hf hf' hker ha
  rw [← map_zero (f'.kerModelEquiv hfin hN).symm] at h
  exact h.comp 0 (f'.kerModelEquiv hfin hN).symm.hasStrictFDerivAt

/-- **The inverse model chart is smooth away from its centre as well**: the statement of
`TauCeti.contDiffAt_coe_levelSetChart_symm_of_mem` for the chart `TauCeti.levelSetChartModel`
read in the model space `Fin n → K`. -/
theorem contDiffAt_coe_levelSetChartModel_symm_of_mem [CompleteSpace K] {N : ℕ} {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    (hfin : FiniteDimensional K ↥f'.ker) (hN : Module.finrank K ↥f'.ker = N) (ha : f a = c)
    {v : Fin N → K} (hv : v ∈ (levelSetChartModel hf hf' hker hfin hN ha).target)
    (hmem : (((levelSetChartModel hf hf' hker hfin hN ha).symm v : ↥{x | f x = c}) : E) ∈
      hf.implicitCoordSource hf' hker)
    (hcont : ContDiffAt K n f
      (((levelSetChartModel hf hf' hker hfin hN ha).symm v : ↥{x | f x = c}) : E)) :
    ContDiffAt K n
      (fun v ↦ (((levelSetChartModel hf hf' hker hfin hN ha).symm v : ↥{x | f x = c}) : E)) v := by
  simp only [levelSetChartModel_symm_apply] at hmem hcont ⊢
  rw [levelSetChartModel_target, Set.mem_preimage] at hv
  exact (contDiffAt_coe_levelSetChart_symm_of_mem hf hf' hker ha hv hmem hcont).comp v
    (((f'.kerModelEquiv hfin hN).symm : (Fin N → K) →L[K] ↥f'.ker).contDiff.contDiffAt)

end TauCeti

end
