/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CompressionDeterminant

/-!
# Heights of compression determinant ratios

The determinant of the reference compression supplies the common denominator. Its archimedean
bound contributes once to the height, while the projection denominator bounds control the
numerators at the prime-adic embeddings.

This combines the estimates in `New.Data.heightLe_det_liftCompression_ratio` in the
[RH formalization][rh].

[rh]: https://github.com/leanprover-community/riemann-hypothesis/blob/88160911b051d5cbaf3141fa25b3d0840f200ec8/src/New/OneLift/LiftVolumeHeight.lean
-/

public section

open Module

namespace TauCeti.ThetaLift

/-- An archimedean bound for a common denominator and projection denominator bounds for locally
integral operators control the height of the ratios of their compressed determinants. -/
theorem heightLe_det_orthogonalCompression_div_const
    {E κ : PrimePadicIso → Type*} [∀ ι, NormedAddCommGroup (E ι)]
    [∀ ι, InnerProductSpace ℂ (E ι)] [∀ ι, FiniteDimensional ℂ (E ι)]
    (b : ∀ ι, Basis (κ ι) ℂ (E ι)) (Z admissible : ∀ ι, Submodule ℂ (E ι))
    (U : ∀ ι, End ℂ (E ι)) {d r : ℕ} (hdim : ∀ ι, finrank ℂ (Z ι) = d)
    {β : ℕ → ℝ} {α B : ℝ} {H : ℂ}
    (harch : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ Real.exp α)
    (hdenom : ∀ ι, DenominatorLe ι.prime ι.iso.toRingHom (b ι) (Z ι) (admissible ι) r
      (β ι.prime))
    (hU : ∀ (ι) (z : Z ι), (z : E ι) ∈ coordinateIntegralLattice ι.iso.toRingHom (b ι) →
      U ι z ∈ coordinateIntegralLattice ι.iso.toRingHom (b ι) ∧ U ι z ∈ admissible ι)
    (hbudget : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → ∑ ℓ ∈ S, β ℓ ≤ B) :
    PrimePadicIso.HeightLe (fun ι ↦ (LinearMap.det ((Z ι).orthogonalCompression (U ι))) / H)
      (α + ((d * r : ℕ) : ℝ) * B) := by
  let e : ℕ → ℝ := fun ℓ ↦ ((d * r : ℕ) : ℝ) * β ℓ
  refine PrimePadicIso.HeightLe.div_const_of_le harch e ?_ ?_
  · intro ι
    simpa only [e, hdim ι, RingEquiv.coe_toRingHom] using
      (hdenom ι).norm_det_orthogonalCompression_le (U ι) (hU ι)
  · intro S hS
    dsimp only [e]
    rw [← Finset.mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hbudget S hS) (Nat.cast_nonneg _)) α

end TauCeti.ThetaLift
