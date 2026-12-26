/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Alternating
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Inverse

/-!
# Hodge genericity of the dual Hodge structure

A polarized Hodge structure of odd weight is Hodge generic exactly when its dual is, for any
polarization of the dual. For a complex abelian variety `A` this says that Hodge genericity can be
tested on `H₁(A)` as well as on `H¹(A)`.

In a rational basis, the Mumford–Tate group of the dual is the image of that of the Hodge structure
under `h ↦ (h⁻¹)ᵀ`, and this automorphism of `GL` carries the group of similitudes of a form onto
that of the dual form. A form whose similitudes contain all symplectic similitudes of another one is
proportional to it, so the choice of polarization does not matter.

## Main results

* `TauCeti.Hodge.Polarization.isHodgeGeneric_dual_iff`: invariance of Hodge genericity under
  duality.

## References

* D. Masser, U. Zannier, *Abelian varieties isogenous to no Jacobian*, §1, p. 637, the paragraph
  preceding Theorem 1.1.
-/

public section

open CategoryTheory TauCeti.GeneralLinear
open scoped Matrix

namespace TauCeti.Hodge.Polarization

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {n : ℤ}

/-- **Hodge genericity is invariant under duality**: a polarization `P` of a Hodge structure is
Hodge generic exactly when a polarization `P'` of the dual Hodge structure is, with no compatibility
between `P` and `P'`. In weight one this compares `H¹` and `H₁` of a complex abelian variety. -/
theorem isHodgeGeneric_dual_iff [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ] {hℂ : IsBaseChange ℂ ιℂ}
    {hs : HodgeStructure hℂ n} (P : Polarization hℂ hs)
    (P' : Polarization (isBaseChange_dualLatticeMap hℂ) hs.dual) (hℚ : IsBaseChange ℚ ιℚ) :
    P'.IsHodgeGeneric (isBaseChange_dualLatticeMap hℚ) ↔ P.IsHodgeGeneric hℚ := by
  let b := hℚ.basis (Module.finBasis ℤ Vℤ)
  have hG := P.isUnit_det_gramMatrix hℚ b
  have hG' := P'.isUnit_det_gramMatrix (isBaseChange_dualLatticeMap hℚ) b.dualBasis
  have hle := P.similitudeHopfIdeal_le_mumfordTateHopfIdeal hℚ b
  have hle' := P'.similitudeHopfIdeal_le_mumfordTateHopfIdeal (isBaseChange_dualLatticeMap hℚ)
    b.dualBasis
  have hbij := ConcreteCategory.bijective_of_isIso
    (inverseTransposeCoordinateIso ℚ (Module.finrank ℤ Vℤ)).hom
  have hGd : IsUnit (P.gramMatrix hℚ b)⁻¹ᵀ.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det _ hG
  have hθ := comapOfSurjective_inverseTransposeCoordinateIso_similitudeHopfIdeal hG
  rw [isHodgeGeneric_iff b.dualBasis, isHodgeGeneric_iff b, odd_neg]
  rw [HodgeStructureOn.mumfordTateHopfIdeal_dual] at hle' ⊢
  refine and_congr_right fun hn ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- The dual form of `P` is proportional to `P'`, whose similitudes are the dual of `MT`.
    rw [← HopfIdeal.comapOfSurjective_le_comapOfSurjective_iff _ hbij.2, hθ, h] at hle
    obtain ⟨c, hc, hcG⟩ := exists_eq_smul_of_similitudeHopfIdeal_le hG'
      (P'.isAlt_toBilin'_gramMatrix (isBaseChange_dualLatticeMap hℚ) b.dualBasis hn.neg) hGd hle
    rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff _ hbij.2, hθ, h, hcG,
      similitudeHopfIdeal_smul hG' hc]
  · -- `P'` is proportional to the dual form of `P`, whose similitudes are the dual of `MT`.
    rw [h, hθ] at hle' ⊢
    obtain ⟨c, hc, hcG⟩ := exists_eq_smul_of_similitudeHopfIdeal_le hGd
      (Matrix.isAlt_toBilin'_inv_transpose (P.isAlt_toBilin'_gramMatrix hℚ b hn)) hG' hle'
    rw [hcG, similitudeHopfIdeal_smul hGd hc]

end TauCeti.Hodge.Polarization
