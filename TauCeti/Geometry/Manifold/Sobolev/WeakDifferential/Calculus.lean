/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates

/-!
# Composition and coordinates for weak differentials of functions

Let `u : M → F` be a function on a finite-dimensional `C¹` manifold, with values in a real normed
space and possibly discontinuous, with weak differential `Du` (`TauCeti.HasWeakMFDerivFun`).

* A Lipschitz `C¹` map `g : F → G` carries `u` to a function with weak differential `Dg(u) ∘ Du`
  (`TauCeti.HasWeakMFDerivFun.contDiff_comp_of_lipschitzWith`).
* For finite-dimensional `F`, weak differentials are tested on the coordinates of a basis
  (`TauCeti.hasWeakMFDerivFun_iff_coordinates`).

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (weak derivatives of
  functions on a manifold, defined in charts).
-/

public section

open MeasureTheory
open scoped Manifold NNReal

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : M → F} {Du : (x : M) → TangentSpace I x →L[ℝ] F}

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

end TauCeti
