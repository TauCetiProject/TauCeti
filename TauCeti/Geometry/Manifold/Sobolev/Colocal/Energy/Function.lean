/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Inhomogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.Truncation
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Norm

/-!
# Energy classes of functions with values in a normed space

Let `u : M → F` be a measurable function on a manifold with values in a finite-dimensional normed
space `F`, continuous or not.

* `TauCeti.HasColocalWeakMFDeriv.hasWeakMFDerivFun`: a colocal weak differential of `u` is a weak
  differential of `u` as soon as `u` and the differential are locally integrable. Local
  integrability of both is needed: `x ↦ x⁻¹` on the line has a colocal weak differential
  (`TauCeti.Examples.hasColocalWeakMFDeriv_inv`) and is not in `W^{1,1}_loc(ℝ)`.
* `TauCeti.memW1pLocM_iff_memInhomogeneousW1pLocM`: for `1 ≤ p`, the local inhomogeneous energy
  class of `TauCeti.MemInhomogeneousW1pLocM`, for the norm and the distance of `F` and any
  basepoint, is `W^{1,p}_loc(M; F)`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {u : M → F} {Du : (x : M) → TangentSpace I x →L[ℝ] F} {p : ℝ≥0∞}
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M]

omit [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] in
/-- **Reconstruction of the weak differential.** Let `Du` be a colocal weak differential of
`u : M → F`. If `u` is locally integrable, and so is the expression of `Du` in every preferred
chart, then `Du` is a weak differential of `u`. -/
theorem HasColocalWeakMFDeriv.hasWeakMFDerivFun (h : HasColocalWeakMFDeriv I 𝓘(ℝ, F) u Du)
    (hu : MemLpLocM I 1 u)
    (hD : ∀ x : M, MemLpLoc 1 (extChartAt I x).target (chartWeakMFDeriv I (chartAt H x) Du)) :
    HasWeakMFDerivFun I u Du := by
  refine hasWeakMFDerivFun_iff_of_boundaryless.2 fun x ↦ ?_
  have hlc := (isOpen_extChartAt_target (I := I) x).isLocallyClosed
  refine hasWeakFDerivOn_of_forall_hasCompactSupport
    ((memLpLoc_one_iff_locallyIntegrableOn hlc).1 (memLpLocM_iff.1 hu x))
    ((memLpLoc_one_iff_locallyIntegrableOn hlc).1 (hD x)) fun φ hφ hφc _ ↦ ?_
  have hφu := hasWeakMFDerivFun_iff_of_boundaryless.1
    ((hasColocalWeakMFDeriv_iff_forall_hasWeakMFDerivFun.1 h).2 φ hφ.contMDiff hφc) x
  refine hφu.congr_ae_deriv (.of_forall fun y ↦ ContinuousLinearMap.ext fun w ↦ ?_)
  have hl := chartWeakMFDeriv_apply (I := I) (Du := fun x ↦ (mvfderiv 𝓘(ℝ, F) φ (u x)).comp (Du x))
    (chartAt H x) y
  have hr := chartWeakMFDeriv_apply (Du := Du) (chartAt H x) y
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hl).trans ((mvfderiv_eq_fderiv_apply φ _ _).trans
    (congrArg (fun L : E →L[ℝ] F ↦ fderiv ℝ φ (u (((chartAt H x).extend I).symm y)) (L w))
      hr.symm))

omit [I.Boundaryless] in
/-- For a chart almost-everywhere measurable function `u : M → F`, the distance to a point is
locally `Lᵖ` exactly when `u` is. -/
theorem IsChartAEMeasurableMap.memLpLocM_dist_iff (hu : IsChartAEMeasurableMap I u) (y₀ : F) :
    MemLpLocM I p (fun x ↦ dist (u x) y₀) ↔ MemLpLocM I p u := by
  have hmeas (x : M) : AEStronglyMeasurable ((u - fun _ ↦ y₀) ∘ (extChartAt I x).symm)
      (volume.restrict (extChartAt I x).target) :=
    ((isChartAEMeasurableMap_iff.1 hu x).sub_const y₀).aestronglyMeasurable
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : MemLpLocM I p (u - fun _ ↦ y₀) := h.of_forall_isCompact_norm_le hmeas
      fun _ _ ↦ ⟨1, .of_forall fun x _ ↦ by simp [dist_eq_norm]⟩
    simpa using hsub.add (memLpLocM_const y₀)
  · exact (h.sub (memLpLocM_const y₀)).of_forall_isCompact_norm_le (fun x ↦ (hmeas x).norm.congr
      (.of_forall fun y ↦ by simp [dist_eq_norm]))
      fun _ _ ↦ ⟨1, .of_forall fun x _ ↦ by simp [dist_eq_norm]⟩

/-- **Functions with values in a normed space.** On a second countable manifold and for `1 ≤ p`, a
function `u : M → F`, continuous or not, is in `W^{1,p}_loc(M; F)` exactly when it is in the local
inhomogeneous energy class, for any compatible continuous tangent norms on `M`, the norm and the
distance of `F`, and any basepoint. -/
theorem memW1pLocM_iff_memInhomogeneousW1pLocM [SecondCountableTopology M] (hp : 1 ≤ p)
    {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} (hν : IsContinuousTangentNorm I M ν) (y₀ : F) :
    MemW1pLocM I p u ↔
      MemInhomogeneousW1pLocM I 𝓘(ℝ, F) p ν (fun _ ↦ normSeminorm ℝ F) y₀ u := by
  refine Iff.trans ?_ memInhomogeneousW1pLocM_iff.symm
  constructor
  · intro hu
    obtain ⟨Du, hDu⟩ := hu.exists_hasWeakMFDerivFun
    exact ⟨memHomogeneousW1pLocM_iff.2
      ⟨Du, hDu.hasColocalWeakMFDeriv, ((hDu.memW1pLocM_iff_memLpLocM_mfderivNorm hν).1 hu).2⟩,
      (hu.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap.memLpLocM_dist_iff y₀).2
        hu.memLpLocM⟩
  · rintro ⟨h, hd⟩
    obtain ⟨Du, hDu, hL⟩ := memHomogeneousW1pLocM_iff.1 h
    have hu := (hDu.isColocallyWeaklyDifferentiable.isChartAEMeasurableMap.memLpLocM_dist_iff y₀).1
      hd
    have hD := (memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartWeakMFDeriv hν
      hDu.isChartMeasurableMFDeriv).1 hL
    exact ((hDu.hasWeakMFDerivFun (hu.mono_exponent hp) fun x ↦
      (hD x).mono_exponent hp).memW1pLocM_iff_memLpLocM_mfderivNorm hν).2 ⟨hu, hL⟩

end TauCeti
