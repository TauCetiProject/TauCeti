/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bilinear.Acoustical
public import TauCeti.Analysis.PDE.CompressibleEuler.EquationOfState
public import TauCeti.Analysis.Sobolev.Trace.Reflection.TimeSlice
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Extending the acoustical field below an initial slice

Geodesics starting at the initial time require metric coefficients on an open neighbourhood
of the initial data. Given an admissible fluid field `U = (ρ, v, s)`, reflect the pair
`(c(ρ, s), v)` across the initial time. Reflection is linear, so in general this differs
from computing the sound speed of a reflected state. The extension need not solve Euler.

`TauCeti.CompressibleEuler.EquationOfState.exists_open_acoustical_extension` gives an open
domain on which the reflected field is as regular as the data and has positive speed.
At positive orders some reflection weights are negative, so positivity below the slice
may require restricting the sampling domain. At and above the slice the speed is unchanged.

`ContDiffOn.acousticalForm` gives regularity in the space of continuous bilinear forms.
For the Euclidean spatial metric the extension is Lorentzian, with timelike material
direction `B = (1, v)` and timelike covector `dt`. See D. Christodoulou and S. Miao,
*Compressible Flow and Euler's
Equations*, §1.3, for the acoustical metric.
-/

public section

open Set TauCeti TauCeti.HalfSpaceExtension LinearMap.BilinForm
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-- Reflect the acoustical field of an admissible `Cᵏ` state across `t₀`. On an open
neighbourhood whose future part is exactly the original domain, the reflected speed is
positive, the field and metric are `Cᵏ`, the metric is Lorentzian, and both `(1, v)` and the
time differential `dt` are timelike.
For a classical solution the admissibility hypothesis is `IsSolution.mem_domain`. The same
statement applies to a barotropic law via `BarotropicEquationOfState.toEquationOfState`. -/
theorem EquationOfState.exists_open_acoustical_extension
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : EquationOfState) {t₀ : ℝ} {k : ℕ} {W : Set (ℝ × V)} (hW : IsOpen W)
    {U : ℝ × V → ℝ × V × ℝ} (hU : ContDiffOn ℝ k U ((Ici t₀ ×ˢ univ) ∩ W))
    (hadm : ∀ p ∈ (Ici t₀ ×ˢ univ) ∩ W, ((U p).1, (U p).2.2) ∈ e.domain) :
    let κ := timeReflection t₀ k (fun p ↦ (e.soundSpeed ((U p).1, (U p).2.2), (U p).2.1))
    let g := fun p ↦ acousticalForm (innerₗ V) (κ p).1 (κ p).2
    ∃ Ω ⊆ timeReflectionDomain t₀ k ((Ici t₀ ×ˢ univ) ∩ W), IsOpen Ω ∧
      Ω ∩ (Ici t₀ ×ˢ univ) = (Ici t₀ ×ˢ univ) ∩ W ∧
      ContDiffOn ℝ k κ Ω ∧
      -- Fix the normed space instance for the iterated continuous linear map.
      (letI : NormedSpace ℝ V := inferInstance
       ContDiffOn ℝ k (fun p ↦ (g p).toContinuousBilinearMap) Ω) ∧
      ∀ p ∈ Ω, 0 < (κ p).1 ∧ (g p).IsTimelike (1, (κ p).2) ∧
        ∃ hg : (g p).IsLorentzian, ((g p).dualForm hg.nondegenerate).IsTimelike
          (LinearMap.fst ℝ ℝ V) := by
  have hc := (e.contDiffOn_soundSpeed.of_le (m := k) (by simp)).comp
    (hU.fst.prodMk hU.snd.snd) hadm
  obtain ⟨Ω, hsub, ho, heq, hr, hpos⟩ := hW.exists_open_timeReflection
    (hc.prodMk hU.snd.fst) (fun p hp ↦ e.soundSpeed_pos (hadm p hp))
  refine ⟨Ω, hsub, ho, heq, hr, hr.acousticalForm (innerₗ V), fun p hp ↦ ?_⟩
  have h := hpos p hp
  refine ⟨h, isTimelike_acousticalForm_mk_one_velocity_iff.mpr h.ne',
    isLorentzian_acousticalForm_iff.mpr ⟨h.ne', isSymm_innerₗ, posDef_toQuadraticMap_innerₗ⟩, ?_⟩
  rw [isTimelike_iff, dualForm_apply]
  refine lt_of_eq_of_lt (acousticalForm_toDual_symm_fst nondegenerate_inner h.ne') ?_
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos h 2))

end TauCeti.CompressibleEuler
