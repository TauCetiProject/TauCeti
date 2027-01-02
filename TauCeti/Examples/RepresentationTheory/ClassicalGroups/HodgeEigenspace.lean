/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Order.Hom.PowersetCard
import TauCeti.RepresentationTheory.ClassicalGroups.SpecialOrthogonal.Hodge.Eigenspace

/-!
# The Hodge star in dimensions two and four

Checks of the sign convention of `TauCeti.stdHodgeStar` at the standard basis of `ℂ²`, at the
vectors `u = e₀ + I e₁` and `v = (e₀ - I e₁) / 2` of `ℂ²`, and at `u₀ ∧ u₁` and `u₀ ∧ v₁` in
`⋀² ℂ⁴`.
-/

open Complex exteriorPower

namespace TauCeti.Examples

/-- In dimension two, `⋆e₀ = e₁`. -/
example : stdHodgeStar ℂ (two_mul 1).symm (ιMulti ℂ 1 fun _ ↦ Pi.single 0 1) =
    ιMulti ℂ 1 fun _ ↦ Pi.single 1 1 := by
  have h := stdHodgeStar_basis_exteriorPower ℂ (two_mul 1).symm
    ⟨{0}, rfl⟩ ⟨{1}, rfl⟩ (by decide)
  rw [Set.powersetCard.sign_fin] at h
  simpa [ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply, Function.comp_def] using h

/-- In dimension two, `⋆e₁ = -e₀`. -/
example : stdHodgeStar ℂ (two_mul 1).symm (ιMulti ℂ 1 fun _ ↦ Pi.single 1 1) =
    -ιMulti ℂ 1 fun _ ↦ Pi.single 0 1 := by
  have h := stdHodgeStar_basis_exteriorPower ℂ (two_mul 1).symm
    ⟨{1}, rfl⟩ ⟨{0}, rfl⟩ (by decide)
  rw [Set.powersetCard.sign_fin] at h
  simpa [ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply, Function.comp_def] using h

/-- In dimension two, `⋆u = -I u`. -/
example : stdHodgeStar ℂ (two_mul 1).symm (isotropicWedge 1 le_rfl) =
    -I • isotropicWedge 1 le_rfl := by
  simpa [hodgeEigenvalue_def] using stdHodgeStar_isotropicWedge 1

/-- In dimension two, `⋆v = I v`. -/
example : stdHodgeStar ℂ (two_mul 1).symm (isotropicWedgeFlip 0) = I • isotropicWedgeFlip 0 := by
  simpa [hodgeEigenvalue_def] using stdHodgeStar_isotropicWedgeFlip 0

/-- In dimension two, `⋆⋆u = -u`: the square of the Hodge star is not the identity. -/
example : stdHodgeStar ℂ (two_mul 1).symm
    (stdHodgeStar ℂ (two_mul 1).symm (isotropicWedge 1 le_rfl)) = -isotropicWedge 1 le_rfl := by
  have h : (-1 : ℂ) ^ (1 * 1) = -1 := by norm_num
  rw [stdHodgeStar_stdHodgeStar, h]
  module

/-- In dimension four, `⋆(u₀ ∧ u₁) = u₀ ∧ u₁`. -/
example : stdHodgeStar ℂ (two_mul 2).symm (isotropicWedge 2 le_rfl) =
    isotropicWedge 2 le_rfl := by
  simpa [hodgeEigenvalue_def] using stdHodgeStar_isotropicWedge 2

/-- In dimension four, `⋆(u₀ ∧ v₁) = -(u₀ ∧ v₁)`. -/
example : stdHodgeStar ℂ (two_mul 2).symm (isotropicWedgeFlip 1) = -isotropicWedgeFlip 1 := by
  have h : hodgeEigenvalue (1 + 1) = 1 := by simp [hodgeEigenvalue_def]
  exact (stdHodgeStar_isotropicWedgeFlip 1).trans (by rw [h]; module)

/-- In dimension four, each Hodge eigenspace of `⋀² ℂ⁴` has dimension three. -/
example (ε : ℤˣ) : Module.finrank ℂ (hodgeEigenspace 2 ε).toSubmodule = 3 := by
  have h := two_mul_finrank_hodgeEigenspace 2 two_pos ε
  have hc : (2 * 2).choose 2 = 6 := rfl
  omega

end TauCeti.Examples
