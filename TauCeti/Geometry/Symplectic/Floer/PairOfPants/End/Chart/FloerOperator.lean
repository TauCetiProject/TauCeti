/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart

/-!
# The Floer operator of the pair of pants in the end charts

The end chart `φ_r` (`TauCeti.Floer.endChart`) of the end `r` of the pair of pants
`S = ℂ ∖ {0, 1}` is holomorphic with nowhere vanishing derivative. So, beyond the height `2` of the
end, where the pair-of-pants perturbation of `H` is `H_r(t) dt`, a Floer pair of pants read in
`φ_r` is a Floer cylinder. This complements the reading in the positive end chart
(`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart_eq_zero`); the plain chart is the one
in which the output end `∞` is read at `s → -∞`, as for the inserted pair of pants of a pre-glued
composition.

## Main results

* `TauCeti.Floer.fderiv_endChart_ne_zero`: the end charts have no critical points.
* `TauCeti.SymplecticForm.floerOperator_comp_endChart_eq_zero`: where `±s ≥ 2`, with the sign of
  the end, and the structures are `J_e(t)`, a solution `u` of the Floer equation of the
  pair-of-pants perturbation gives a solution `u ∘ φ_r` of the cylindrical Floer equation of
  `(J_e, H_r(t) dt)`.
-/

public section

open Function TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The end charts have no critical points: their derivatives never vanish. -/
theorem fderiv_endChart_ne_zero (q : Puncture) (z : ℝ × ℝ) : fderiv ℝ (endChart q) z ≠ 0 := by
  intro h
  have h1 := fderiv_endChart_apply q z (1, 0)
  rw [h, zero_apply, eq_comm, ContinuousLinearEquiv.map_eq_zero_iff] at h1
  exact q.deriv_cylindricalEndLift_ne_zero _
    (by simpa [Complex.equivRealProdCLM_symm_apply] using h1)

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The end of a Floer pair of pants is a Floer cylinder.** Let `u` solve, at the image of `ζ`
under the end chart `φ_r` of the end `r`, the Floer equation of the pair-of-pants perturbation of
`H` for structures `J`, and let `J` be `J_e(t)` there. If `±ζ.1 ≥ 2`, with the sign of the end, the
map `u ∘ φ_r` solves at `ζ` the cylindrical Floer equation of `(J_e, H_r(t) dt)`. -/
theorem floerOperator_comp_endChart_eq_zero (ω : SymplecticForm V) {r : Puncture}
    {H : Puncture → ℝ → V → ℝ} (hH : Periodic (H r) 1) (hHs : ContDiff ℝ 2 (uncurry (H r)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ r.endSign * ζ.1) (hJ : J (endChart r ζ) = Je ζ.2)
    (hu : DifferentiableAt ℝ u (endChart r ζ))
    (huF : ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
      (endChart r ζ) = 0) :
    ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H r p.2) (u ∘ endChart r) ζ = 0 := by
  have hKH (w : ℂ) (y : V) (hw : 2 ≤ r.endSign * (r.endCoord w).re) :
      pairOfPantsPerturbation H w y = H r (r.endCoord w).im y • r.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw y
  rw [ω.floerOperator_comp_of_chart hHs ((contDiff_endChart r 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_endChart r ζ) (fderiv_endChart_ne_zero r ζ) hJ
    (funext (perturbationPullback_endChart_stdComplexLineReal_of_le hKH hζ))
    (funext (perturbationPullback_endChart_stdComplexLineImag_of_le hKH hH hζ)) hu, huF,
    smul_zero, map_zero, smul_zero, sub_zero]

end TauCeti.SymplecticForm
