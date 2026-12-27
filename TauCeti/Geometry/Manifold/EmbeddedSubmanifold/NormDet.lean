/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# The Jacobian of a local parametrization

Let `ψ` be a local parametrization of class `C^r`, `r ≥ 1`, of a subset of an inner product space
(`TauCeti.IsLocalParametrization`). Its Jacobian `normDet (dψ)`, the density of the induced
volume in the coordinates, is positive (`TauCeti.IsLocalParametrization.normDet_pos`) and continuous
(`TauCeti.IsLocalParametrization.continuousOn_normDet`) on the parameter domain.
-/

public section

open scoped ContDiff

namespace TauCeti.IsLocalParametrization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {r : ℕ∞ω} {S O : Set E} {ψ : F → E} {ρ : E → F}
  {T : Set F}

/-- The density `normDet (dψ)` of a local parametrization is positive. -/
theorem normDet_pos (h : IsLocalParametrization ℝ r ψ ρ T O S) (hr : r ≠ 0) {t : F} (ht : t ∈ T) :
    0 < (fderiv ℝ ψ t).toLinearMap.normDet :=
  (LinearMap.normDet_nonneg _).lt_of_ne'
    (((fderiv ℝ ψ t).toLinearMap.normDet_ne_zero_tfae.out 1 5).2 (h.injective_fderiv hr ht))

/-- The density `normDet (dψ)` of a local parametrization is continuous. -/
theorem continuousOn_normDet (h : IsLocalParametrization ℝ r ψ ρ T O S) (hr : r ≠ 0) :
    ContinuousOn (fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet) T :=
  ContinuousLinearMap.continuous_normDet.comp_continuousOn
    (h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen_source
      (ENat.one_le_iff_ne_zero_withTop.2 hr))

end TauCeti.IsLocalParametrization
