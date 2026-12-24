/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.EntireTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Scale.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FinitePointIntegrality
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FourierInversion
import TauCeti.NumberTheory.Padics.AlgebraicClosure.AlgebraicInteger

/-!
# Vacuum scales from a datum with integral, bounded values

Let `θ` be a lattice-invariant form on the standard space of rank `#n` whose entire theta map is
injective, let `δ` be integral with `δ * star δ = N ≠ 0`, and let `φ ≠ 0` be a datum whose entire
theta function is a theta function for `star δ • 𝔞₀ⁿ`. Fourier inversion
(`TauCeti.WeilData.exists_smul_dataVacuum_eq_sum_semichar_smul`) writes a nonzero multiple
`c • vac` of the vacuum as a sum of `N ^ r` signed finite translates of `φ`, where
`r = #(InfinitePlace E × n)`. If the finite-point theta values of `φ` are integral at every
`p`-adic embedding of `ℂ` and have conjugates of absolute value at most `B`, then the values of
`c • vac` are integral at every such embedding and have conjugates at most `N ^ r * B`
(`TauCeti.WeilData.valuation_le_one_of_eq_sum_semichar_smul`,
`TauCeti.WeilData.norm_map_le_of_eq_sum_semichar_smul`); they are then algebraic integers
(`TauCeti.Complex.isIntegral_of_forall_norm_padicAlgCl_le_one`), and `c` is a vacuum scale as soon
as `N ^ r * B ≤ exp (C q₁²)`.

## Main results

* `TauCeti.WeilData.exists_isVacuumScale_of_forall_norm_le`: a datum with integral finite-point
  theta values whose conjugates are at most `B` gives a vacuum scale with constants `C` and `q₁`
  when `N ^ r * B ≤ exp (C q₁²)`, `r = #(InfinitePlace E × n)`.

## Provenance

Adapted from the proof of `New.Parameters.exists_mul_vacElem_integral_bounded` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
datum is a fixed theta product of the parameters and integrality is stated through the `p`-adic
embeddings `New.Parameters.ι_p`; here the datum is a hypothesis and integrality is `IsIntegral ℤ`.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields IsDedekindDomain.FiniteAdeleRing
open scoped NumberField NumberField.AdeleRing NNReal Pointwise

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {n : Type*} [Fintype n] [DecidableEq n]

variable {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}

/-- **Vacuum scales from a datum with integral, bounded values.** In the setting of
`exists_smul_dataVacuum_eq_sum_semichar_smul`, if every finite-point theta value of `φ` has
conjugates under the automorphisms of `ℂ` of absolute value at most `B` and is integral under
every ring isomorphism `ℂ ≃+* PadicAlgCl p`, then `θ` has a vacuum scale with constants `C` and
`q₁` as soon as `N ^ r * B ≤ exp (C q₁²)`, where `r = #(InfinitePlace E × n)`. -/
theorem exists_isVacuumScale_of_forall_norm_le
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ)) {δ : E} {N : ℕ} (hN0 : N ≠ 0)
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    {φ : W.spaceOfData 1} (hφ0 : φ ≠ 0) (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice n,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ)
    {B C q₁ : ℝ} (hB : ∀ (σ : ℂ ≃+* ℂ) x, ‖σ (θ (W.dataHeisenbergRep 1 (W.finVec x) φ))‖ ≤ B)
    (hp : ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) x,
      ‖ι (θ (W.dataHeisenbergRep 1 (W.finVec x) φ))‖ ≤ 1)
    (hC : (N ^ Fintype.card (InfinitePlace E × n) : ℕ) * B ≤ Real.exp (C * q₁ ^ 2)) :
    ∃ c, W.IsVacuumScale θ C q₁ c := by
  obtain ⟨c, hc, a, b, hsum⟩ :=
    W.exists_smul_dataVacuum_eq_sum_semichar_smul hθ hinj hN0 hδ hN hφ0 hφ_diff hφ_inv
  have hval (x : n → 𝔸ᶠ[E]) : θ (W.dataHeisenbergRep 1 (W.finVec x) (c • W.dataVacuum 1)) =
      c * θ (W.dataHeisenbergRep 1 (W.finVec x) (W.dataVacuum 1)) := by
    rw [map_smul, map_smul, smul_eq_mul]
  have hnorm (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
      ‖σ (c * θ (W.dataHeisenbergRep 1 (W.finVec x) (W.dataVacuum 1)))‖ ≤
        (N ^ Fintype.card (InfinitePlace E × n) : ℕ) * B := by
    have h := W.norm_map_le_of_eq_sum_semichar_smul (W.dataHeisenbergRep 1) θ.toLinearMap
      σ.toRingHom Finset.univ a (fun _ ↦ b) (hB σ) hsum x
    simpa [hval] using h
  refine ⟨c, hc, fun x ↦ ?_, fun σ x ↦ (hnorm σ x).trans hC⟩
  refine Complex.isIntegral_of_forall_norm_padicAlgCl_le_one fun p _ ι ↦ ?_
  have h := W.valuation_le_one_of_eq_sum_semichar_smul (Valued.v.comap ι.toRingHom)
    (W.dataHeisenbergRep 1) θ.toLinearMap Finset.univ a (fun _ ↦ b)
    (fun x ↦ by
      simpa [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe] using hp p ι x) hsum x
  simpa [hval, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe] using h

end TauCeti.WeilData
