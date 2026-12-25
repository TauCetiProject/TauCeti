/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
public import TauCeti.Analysis.InnerProductSpace.Modular.RegularizedOrbits
public import TauCeti.Analysis.InnerProductSpace.Modular.SpectralGroup
import TauCeti.Analysis.InnerProductSpace.Modular.AnalyticOrbits

/-!
# Unitary group of a bounded resolvent pair

Let `P` be self-adjoint and `T` positive with dense range and `T² = P (1 - P)`. Then
the Borel phase of `P` determines a strongly continuous unitary group. The
regularized orbit of `P x` extends to the strip `-1 ≤ im z ≤ 0`. Its values on
the two boundaries and the midline give the three orbits in the modular integral
formula.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
The group and strip construction adapts the corresponding argument in
Bora Basa's `ModularTheory.TomitaTakesaki.ModularData.modularData`.
-/

open TauCeti.Modular

namespace ContinuousLinearMap.HasBorelPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P T : H →L[ℂ] H} [IsStarNormal P] {U : ℝ → H ≃ₗᵢ[ℂ] H} (h : P.HasBorelPhase U)

include h

/-- Every phase unitary commutes with the positive square root of `P (1 - P)`. -/
public theorem apply_of_sq_eq_mul_one_sub (hT : 0 ≤ T) (hsq : T ^ 2 = P * (1 - P))
    (t : ℝ) (x : H) : U t (T x) = T (U t x) := by
  apply h.apply_of_commute
  have hc : Commute (T ^ 2) P := by
    rw [hsq]
    exact (Commute.refl P).mul_left ((Commute.one_left P).sub_left (Commute.refl P))
  simpa only [CFC.sqrt_sq T hT] using hc.cfcSqrt

/-- For the pair `P,T` the orbit of `P x` extends to the strip with values `U t (T x)`
at `t - i/2` and `U t (x - P x)` at `t - i`. -/
public theorem hasRegularizedStripExtension (hP : IsSelfAdjoint P) (hT : 0 ≤ T)
    (hsq : T ^ 2 = P * (1 - P)) (hdense : DenseRange T) :
    HasRegularizedStripExtension U P T := by
  have hd : DenseRange ⇑(P * (1 - P)) := by
    rw [← hsq, pow_two]
    exact hdense.comp hdense T.continuous
  have hs : T ^ 2 = P * (algebraMap ℝ (H →L[ℂ] H) 1 - P) := by rw [map_one, hsq]
  have hsp : spectrum ℝ P ⊆ Set.Icc 0 1 :=
    spectrum.subset_Icc_of_mul_algebraMap_sub_nonneg zero_le_one
      (by rw [← hs]; exact hT.isSelfAdjoint.sq_nonneg)
  rw [hP.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub hT hs]
  exact hP.hasRegularizedStripExtension_of_cfc hsp hd h.regularized

end ContinuousLinearMap.HasBorelPhase
