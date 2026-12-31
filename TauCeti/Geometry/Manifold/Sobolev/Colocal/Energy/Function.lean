/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Colocal.Energy.Inhomogeneous
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Norm

/-!
# Energy classes of functions with values in a normed space

Let `u : M → F` be a measurable function on a manifold with values in a finite-dimensional normed
space `F`, continuous or not, where `M` is second countable. For `1 ≤ p`, the local inhomogeneous
energy class of `TauCeti.MemInhomogeneousW1pLocM`, for the norm and the distance of `F` and any
basepoint, is `W^{1,p}_loc(M; F)` (`TauCeti.memW1pLocM_iff_memInhomogeneousW1pLocM`). The main step
is that a colocal weak differential of `u` is a weak differential of `u` as soon as `u` and the
differential are locally integrable (`TauCeti.HasColocalWeakMFDeriv.hasWeakMFDerivFun`).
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
