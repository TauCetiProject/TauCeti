/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal

/-!
# The linearized Floer operator stabilized by the glued stabilizer of a band chart

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) and `ρ` a
weight on `U`. When a Floer cylinder is glued into the end of `Φ`, the stabilized operators on `U`
are the realization `D_w` of the linearized Floer operator along a map `w`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) stabilized by the glued stabilizer
`TauCeti.ConformalBandChart.endGluedStabilizer`. For regular pieces the stabilizers are the zero
maps on `Unit`, whose glued stabilizer is zero, and a right inverse `P` of `D_w` gives the right
inverse `P × 0` of the stabilized operator
(`TauCeti.SymplecticForm.rightInverse_prod_zero_coprod_endGluedStabilizer_zero`). This is how the
gluing isomorphisms of determinant lines at the end of a band chart, such as the ends of the pair
of pants and of the PSS plane, apply to regular pieces.
-/

public section

open MeasureTheory TauCeti.ConformalSobolev
open TauCeti.StripSobolev (stripMeasure)

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- A right inverse `P` of the realization `D_w` on `U` of the linearized Floer operator along a
map `w` gives the right inverse `P × 0` of `D_w` stabilized by the glued stabilizer, at the end of
a band chart `Φ` of `U`, of the zero maps on `Unit`, which is zero
(`TauCeti.ConformalBandChart.endGluedStabilizer_zero`). -/
theorem rightInverse_prod_zero_coprod_endGluedStabilizer_zero (ω : SymplecticForm V)
    (Φ : ConformalBandChart U) (R : ℝ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} {P : Lp V 2 (volume.restrict U) →L[ℝ] H1 V U ρ}
    (hP : Function.RightInverse P (ω.floerConformalSobolevOperator U ρ J Ks Kt w)) :
    Function.RightInverse (P.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ J Ks Kt w)).comp
        (H1 V U ρ).subtypeL).coprod
          (Φ.endGluedStabilizer (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))
            (0 : Unit →L[ℝ] Lp V 2 stripMeasure) R)) := fun y ↦ by
  have hy := hP y
  rw [floerConformalSobolevOperator_def] at hy
  simpa using hy

end TauCeti.SymplecticForm
