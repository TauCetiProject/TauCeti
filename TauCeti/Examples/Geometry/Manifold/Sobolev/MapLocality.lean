/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens

/-!
# Examples: open targets and a countable cover for Sobolev maps

Two checks of the behaviour of `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) under open subsets.

* The curve `t ↦ (cos t, sin t)` is in `W^{1,p}_loc(ℝ, ℝ²)` and in `W^{1,p}_loc(ℝ, ℝ² ∖ {0})`, for
  every `p` (`TauCeti.SobolevMapLocalityCheck.isSobolevMap_circleCurve` and
  `TauCeti.SobolevMapLocalityCheck.isSobolevMap_circleCurve_punctured`).
* The intervals `(k - 1, k + 1)`, `k : ℤ`, cover `ℝ`, and a map on `ℝ` is in the class exactly when
  its restrictions to these intervals are
  (`TauCeti.SobolevMapLocalityCheck.isSobolevMap_iff_forall_interval`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.SobolevMapLocalityCheck

variable {p : ℝ≥0∞}

/-- The curve `t ↦ (cos t, sin t)` in the plane. -/
def circleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.sin t]

/-- The curve `t ↦ (cos t, sin t)` is in `W^{1,p}_loc(ℝ, ℝ²)` for every `p`. -/
theorem isSobolevMap_circleCurve :
    IsSobolevMap 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p circleCurve := by
  have h : ContDiff ℝ 1 circleCurve := by
    refine contDiff_euclidean.2 fun i ↦ ?_
    fin_cases i
    · simpa [circleCurve] using Real.contDiff_cos
    · simpa [circleCurve] using Real.contDiff_sin
  exact h.contMDiff.isSobolevMap

/-- The punctured plane `ℝ² ∖ {0}`. -/
def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The curve `t ↦ (cos t, sin t)` avoids the origin. -/
theorem circleCurve_mem_puncturedPlane (t : ℝ) : circleCurve t ∈ puncturedPlane := by
  rw [puncturedPlane, Opens.mem_mk, Set.mem_compl_singleton_iff]
  intro h'
  -- Read off the two coordinates of `circleCurve t = 0`.
  have h0 : Real.cos t = 0 := by simpa [circleCurve] using congrArg (fun v ↦ v 0) h'
  have h1 : Real.sin t = 0 := by simpa [circleCurve] using congrArg (fun v ↦ v 1) h'
  simpa [h0, h1] using Real.sin_sq_add_cos_sq t

/-- The curve `t ↦ (cos t, sin t)` is in `W^{1,p}_loc(ℝ, ℝ² ∖ {0})` for every `p`. -/
theorem isSobolevMap_circleCurve_punctured :
    IsSobolevMap 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p
      fun t ↦ (⟨circleCurve t, circleCurve_mem_puncturedPlane t⟩ : puncturedPlane) :=
  (isSobolevMap_mk_iff circleCurve_mem_puncturedPlane).2 isSobolevMap_circleCurve

/-- The interval `(k - 1, k + 1)`. -/
def interval (k : ℤ) : Opens ℝ :=
  ⟨Ioo (k - 1) (k + 1), isOpen_Ioo⟩

/-- The intervals `(k - 1, k + 1)` cover the real line. -/
theorem iSup_interval : iSup interval = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨⌊x⌋, ?_⟩
  rw [interval, Opens.mem_mk, Set.mem_Ioo]
  exact ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩

/-- A map on `ℝ` is in `W^{1,p}_loc` exactly when its restrictions to the intervals
`(k - 1, k + 1)` are. -/
theorem isSobolevMap_iff_forall_interval {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {f : ℝ → N} :
    IsSobolevMap 𝓘(ℝ) J p f ↔ ∀ k, IsSobolevMap 𝓘(ℝ) J p (f ∘ ((↑) : interval k → ℝ)) :=
  isSobolevMap_iff_of_iSup_eq_top iSup_interval

end TauCeti.SobolevMapLocalityCheck
