/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Algebra.Group.Semiconj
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

/-- The pair `P, T` admits a strongly continuous unitary group commuting with both
operators and fixing the half-eigenspace of `P` pointwise. The orbit of `P x` extends
to the closed strip with values `U t (T x)` at `t - i/2` and `U t (x - P x)` at `t - i`.
Composing `U t` with `P (1 - P)` gives the continuous calculus of `regularizedMultiplier t`. -/
public theorem ContinuousLinearMap.exists_unitaryGroup_of_denseRange {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P T : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hT : 0 ≤ T)
    (hsq : ∀ v, T (T v) = P (v - P v))
    (hdense : DenseRange T) :
    ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ v, U 0 v = v) ∧
      (∀ s t v, U (s + t) v = U s (U t v)) ∧
      (∀ v, Continuous (fun t => U t v)) ∧
      HasRegularizedStripExtension U P T ∧
      (∀ t v, U t (P v) = P (U t v)) ∧
      (∀ t v, U t (T v) = T (U t v)) ∧
      (∀ v, P v = v - P v → ∀ t, U t v = v) ∧
      (∀ t v, U t (P (v - P v)) = cfc (regularizedMultiplier t) P v) := by
  have hW : DenseRange (fun v : H => P (v - P v)) := by
    simp_rw [← hsq]
    exact hdense.comp hdense T.continuous
  let := hP.isStarNormal
  have hs : T ^ 2 = P * (algebraMap ℝ (H →L[ℂ] H) 1 - P) := by
    rw [map_one, pow_two]
    ext x
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hsq]
  have hsp : spectrum ℝ P ⊆ Set.Icc 0 1 :=
    spectrum.subset_Icc_of_mul_algebraMap_sub_nonneg zero_le_one
      (by rw [← hs]; exact hT.isSelfAdjoint.sq_nonneg)
  have hct := hP.eq_cfc_sqrt_of_sq_eq_mul_algebraMap_sub hT hs
  obtain ⟨U, h0, hadd, hcont, hg, hu⟩ := P.exists_unitaryGroup_regularized
  have mid := hP.hasRegularizedStripExtension_of_cfc hsp hW (U := U) hg
  rw [← hct] at mid
  have hcomm : Commute T P := by
    rw [hct]
    exact hP.commute_cfc (Commute.refl P) _
  refine ⟨U, h0, hadd, hcont, mid, ?_, ?_, ?_, hg⟩
  · intro t x
    rw [hu, hu]
    exact (P.commute_borelCalculus _).symm.apply_apply x
  · intro t x
    rw [hu, hu]
    exact ((P.forall_commute_borelCalculus_iff T).mpr hcomm _).symm.apply_apply x
  · intro v hv t
    exact (hu t v).trans (P.borelCalculus_borelPhase_apply_of_eq_sub hv t)
