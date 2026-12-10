/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.BaseChange.PrModule
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.FiniteSlope

/-!
# Base change of finite-slope projections

The normalised preparation of the Fredholm series at a positive radius determines the
Riesz–Coleman projection onto the corresponding spectral summand. Under bounded completed
scalar extension, if the Fredholm series remains multiplicatively distinguished of the same
degree at that radius, both prepared factors and the projection are the extensions of their
original values (`ContinuousLinearMap.IsPrCompact.eq_of_isEntirePreparation_completedBaseChange`).

For an isometric extension of complete ultrametric fields, the two Fredholm series have the
same distinguished degree at each radius. With their norms expressed using real additive
valuations and the same base, this identifies the factors and projection at every real slope
cutoff (`ContinuousLinearMap.IsPrCompact.eq_finiteSlope_completedBaseChange`).
-/

public section

open TauCeti (exists_norm_algebraMap_le_of_norm_smul_le)
open TauCeti.PowerSeries (IsEntirePreparation IsMulDistinguished)
open scoped NNReal Polynomial PowerSeries

local notation:70 S:71 " ⊗̂[" R "] " M:71 => (TauCeti.Huber.BanachModule.CompletedTensor R S M)

namespace ContinuousLinearMap

section Ring

universe u

variable {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [TauCeti.NormedRing.IsTate R] [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  [Algebra R S] [TauCeti.NormedRing.IsTate S]
  {M N : Type u} [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]
  [SeminormedAddCommGroup N] [Module S N] [IsBoundedSMul S N]

/-- If the extended Fredholm series is multiplicatively distinguished of degree `d` at
the radius `c > 0`, its normalised preparation in degree `d` and the associated Riesz–Coleman
projection are the extensions of the original factors and projection in degree `d`. -/
theorem IsPrCompact.eq_of_isEntirePreparation_completedBaseChange {u E : M →L[R] M}
    (hu : u.IsPrCompact) (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)
    (α : S ⊗̂[R] M ≃L[S] N) {c : ℝ} (hc : 0 < c) {d : ℕ}
    {Q : R[X]} {G : R⟦X⟧} {Q' : S[X]} {G' : S⟦X⟧} {E' : N →L[S] N}
    (hQG : IsEntirePreparation c d u.charPowerSeries Q G) (hE : IsRieszColemanProjection u Q E)
    (hd' : IsMulDistinguished c d (u.completedBaseChange α α).charPowerSeries)
    (hQG' : IsEntirePreparation c d (u.completedBaseChange α α).charPowerSeries Q' G')
    (hE' : IsRieszColemanProjection (u.completedBaseChange α α) Q' E') :
    Q' = Q.map (algebraMap R S) ∧ G' = PowerSeries.map (algebraMap R S) G ∧
      E' = E.completedBaseChange α α := by
  have : Nontrivial S := hd'.nontrivial
  obtain ⟨C, hC⟩ := exists_norm_algebraMap_le_of_norm_smul_le hS
  have hmap := hQG.map (algebraMap R S) hC
  rw [← hu.charPowerSeries_completedBaseChange hS α] at hmap
  obtain ⟨rfl, hG'⟩ := hQG'.unique hmap hd' hc
  exact ⟨rfl, hG', hE.eq_completedBaseChange hS hu.hasPr_source α hQG.isUnit_leadingCoeff hE'⟩

end Ring

section Field

universe u

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {M N : Type u} [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M]
  [SeminormedAddCommGroup N] [Module L N] [IsBoundedSMul L N]

/-- Under an isometric extension of complete ultrametric fields, the normalised Fredholm
factors and the finite-slope projector at the same real cutoff are obtained by scalar extension.
The source and target degrees are given by their respective Newton slope counts. -/
theorem IsPrCompact.eq_finiteSlope_completedBaseChange {u E : M →L[K] M} (hu : u.IsPrCompact)
    (α : L ⊗̂[K] M ≃L[L] N) (v : AddValuation K (WithTop ℝ)) (w : AddValuation L (WithTop ℝ))
    {b : ℝ} (hb : 1 < b) (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hw : ∀ y ≠ 0, ‖y‖ = b ^ (-(w y).untop₀)) (h : ℝ)
    {Q : K[X]} {G : K⟦X⟧} {Q' : L[X]} {G' : L⟦X⟧} {E' : N →L[L] N}
    (hQG : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries Q G)
    (hE : IsRieszColemanProjection u Q E)
    (hQG' : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, (u.completedBaseChange α α).charPowerSeries.newtonSlopeMultiplicity w s)
      (u.completedBaseChange α α).charPowerSeries Q' G')
    (hE' : IsRieszColemanProjection (u.completedBaseChange α α) Q' E') :
    Q' = Q.map (algebraMap K L) ∧ G' = PowerSeries.map (algebraMap K L) G ∧
      E' = E.completedBaseChange α α := by
  have hL : ∃ C : ℝ≥0, ∀ (a : K) (z : L), ‖a • z‖ ≤ C * ‖a‖ * ‖z‖ :=
    ⟨1, fun a z ↦ by simpa only [NNReal.coe_one, one_mul] using norm_smul_le a z⟩
  have hd := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  have hd' := (hu.completedBaseChange hL α α).isMulDistinguished_finsum_newtonSlopeMultiplicity
    w hb hw h
  have hmap := hd.map (algebraMap K L) (norm_algebraMap' L)
  rw [← hu.charPowerSeries_completedBaseChange hL α] at hmap
  have hdeg := hmap.toIsDistinguished.unique hd'.toIsDistinguished
  exact hu.eq_of_isEntirePreparation_completedBaseChange hL α
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h) hQG hE hmap (hdeg.symm ▸ hQG') hE'

end Field

end ContinuousLinearMap
