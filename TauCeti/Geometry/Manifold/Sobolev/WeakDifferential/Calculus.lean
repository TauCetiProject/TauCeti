/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.LevelSet.FDeriv
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# Locality and composition for weak differentials of functions

Let `u : M → F` be a function on a finite-dimensional `C¹` manifold, with values in a real normed
space and possibly discontinuous, with weak differential `Du` (`TauCeti.HasWeakMFDerivFun`).

* On a manifold without boundary, two weakly differentiable functions have the same weak
  differential almost everywhere on the set where they agree, which need not be open
  (`TauCeti.HasWeakMFDerivFun.ae_eq_on_eq`).
* A Lipschitz `C¹` map `g : F → G` carries `u` to a function with weak differential `Dg(u) ∘ Du`
  (`TauCeti.HasWeakMFDerivFun.contDiff_comp_of_lipschitzWith`).
* For finite-dimensional `F`, weak differentials are tested on the coordinates of a basis
  (`TauCeti.hasWeakMFDerivFun_iff_coordinates`).
* The class `W^{1,1}_loc(M; F)` does not see changes on null sets (`TauCeti.MemW1pLocM.congr_ae`),
  and consists of the functions with a weak differential
  (`TauCeti.memW1pLocM_one_iff_exists_hasWeakMFDerivFun`): local integrability of the function and
  of its derivative is part of the definition of a weak derivative. So it contains every class
  `W^{1,p}_loc(M; F)` (`TauCeti.MemW1pLocM.memW1pLocM_one`).

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (weak derivatives of
  functions on a manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u v : M → F} {Du Dv : (x : M) → TangentSpace I x →L[ℝ] F}

/-- **Locality on equality sets.** On a `C¹` manifold without boundary, the weak differentials of
two functions agree almost everywhere on the set where the functions agree. -/
theorem HasWeakMFDerivFun.ae_eq_on_eq [I.Boundaryless] [IsManifold I 1 M]
    (hu : HasWeakMFDerivFun I u Du) (hv : HasWeakMFDerivFun I v Dv) :
    ∀ᶠ x in Manifold.ae I M, u x = v x → Du x = Dv x := by
  refine (Manifold.ae_iff_of_isAddHaarMeasure volume).2 fun x₀ ↦ ?_
  have h := (ae_restrict_iff' (isOpen_extChartAt_target (I := I) x₀).measurableSet).1
    ((hasWeakMFDerivFun_iff_of_boundaryless.1 hu x₀).ae_eq_on_eq
      (hasWeakMFDerivFun_iff_of_boundaryless.1 hv x₀))
  filter_upwards [h] with y hy hyt huv
  have hD := hy hyt huv
  rw [chartWeakMFDeriv_eq_chartTangentHom (fun _ ↦ (0 : F)),
    chartWeakMFDeriv_eq_chartTangentHom (fun _ ↦ (0 : F))] at hD
  exact (chartTangentHom_eq_iff (IsManifold.chart_mem_maximalAtlas x₀)
    (StructureGroupoid.id_mem_maximalAtlas _) hyt (mem_univ _)).1 hD

/-- **Chain rule for Lipschitz maps.** If `g : F → G` is `C¹` and Lipschitz and `u` has the weak
differential `Du`, then `g ∘ u` has the weak differential `x ↦ Dg(u x) ∘ Du x`. The function `u`
need not be continuous. -/
theorem HasWeakMFDerivFun.contDiff_comp_of_lipschitzWith [CompleteSpace G]
    (hu : HasWeakMFDerivFun I u Du) {g : F → G} (hg : ContDiff ℝ 1 g) {K : ℝ≥0}
    (hgK : LipschitzWith K g) :
    HasWeakMFDerivFun I (g ∘ u) fun x ↦ (fderiv ℝ g (u x)).comp (Du x) :=
  hasWeakMFDerivFun_iff.2 fun x ↦
  ((hasWeakMFDerivFun_iff.1 hu x).contDiff_comp_of_lipschitzWith hg hgK).congr_ae_deriv <|
    .of_forall fun y ↦ by
      simp only [chartWeakMFDeriv_apply]
      exact (ContinuousLinearMap.comp_assoc _ _ _).symm

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A family is a weak differential of a function with values in a finite-dimensional space exactly
when each of its coordinates in a basis is a weak differential of that coordinate of the
function. -/
theorem hasWeakMFDerivFun_iff_coordinates [OpensMeasurableSpace E] [FiniteDimensional ℝ F]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ F) :
    HasWeakMFDerivFun I u Du ↔ ∀ i, HasWeakMFDerivFun I (fun x ↦ b.coord i (u x))
      fun x ↦ (b.coord i).toContinuousLinearMap.comp (Du x) := by
  simp only [hasWeakMFDerivFun_iff]
  refine (forall_congr' fun x ↦ hasWeakFDerivOn_iff_coordinates b).trans
    (forall_comm.trans (forall_congr' fun i ↦ forall_congr' fun x ↦ ?_))
  have h (y : E) := chartWeakMFDeriv_clm_comp (Du := Du) (chartAt H x) y
    (b.coord i).toContinuousLinearMap
  exact ⟨fun h' ↦ h'.congr_ae_deriv (.of_forall fun y ↦ (h y).symm),
    fun h' ↦ h'.congr_ae_deriv (.of_forall h)⟩

/-- Changing a function on a null set of `M` keeps it in `W^{1,p}_loc(M; F)`. -/
theorem MemW1pLocM.congr_ae [IsManifold I 1 M] {p : ℝ≥0∞} (hu : MemW1pLocM I p u)
    (h : u =ᶠ[Manifold.ae I M] v) : MemW1pLocM I p v := memW1pLocM_iff.2 fun x ↦ by
  refine (memW1pLocM_iff.1 hu x).congr_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
  filter_upwards [Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume]
    with y hy hyΩ
  exact hy (interior_subset hyΩ)

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A function with a weak differential is in `W^{1,1}_loc(M; F)`. -/
theorem HasWeakMFDerivFun.memW1pLocM_one (hu : HasWeakMFDerivFun I u Du) :
    MemW1pLocM I 1 u := memW1pLocM_iff.2 fun x ↦ by
  have h := hasWeakMFDerivFun_iff.1 hu x
  have hΩ : IsLocallyClosed (interior (extChartAt I x).target) := isOpen_interior.isLocallyClosed
  exact memW1pLoc_iff.2 ⟨(memLpLoc_one_iff_locallyIntegrableOn hΩ).2 h.locallyIntegrableOn, _, h,
    (memLpLoc_one_iff_locallyIntegrableOn hΩ).2 h.locallyIntegrableOn_deriv⟩

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Every class `W^{1,p}_loc(M; F)`, also for `p < 1`, is contained in `W^{1,1}_loc(M; F)`: a weak
derivative is locally integrable by definition. -/
theorem MemW1pLocM.memW1pLocM_one {p : ℝ≥0∞} (hu : MemW1pLocM I p u) : MemW1pLocM I 1 u :=
  memW1pLocM_iff.2 fun x ↦ by
  obtain ⟨-, D, hD, -⟩ := memW1pLoc_iff.1 (memW1pLocM_iff.1 hu x)
  have hΩ : IsLocallyClosed (interior (extChartAt I x).target) := isOpen_interior.isLocallyClosed
  exact memW1pLoc_iff.2 ⟨(memLpLoc_one_iff_locallyIntegrableOn hΩ).2 hD.locallyIntegrableOn, D, hD,
    (memLpLoc_one_iff_locallyIntegrableOn hΩ).2 hD.locallyIntegrableOn_deriv⟩

/-- On a second countable `C¹` manifold without boundary, `W^{1,1}_loc(M; F)` consists of the
functions that have a weak differential. -/
theorem memW1pLocM_one_iff_exists_hasWeakMFDerivFun [I.Boundaryless] [IsManifold I 1 M]
    [CompleteSpace F] [SecondCountableTopology M] :
    MemW1pLocM I 1 u ↔ ∃ Du : (x : M) → TangentSpace I x →L[ℝ] F, HasWeakMFDerivFun I u Du :=
  ⟨fun hu ↦ hu.exists_hasWeakMFDerivFun, fun ⟨_, h⟩ ↦ h.memW1pLocM_one⟩

end TauCeti
