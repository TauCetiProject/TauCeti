/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular.JInvariant
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Supersingular reduction of the j-invariant above five

In characteristic five the Legendre Hasse polynomial is `X² - X + 1`, the factor
whose cube occurs in the numerator of the Legendre j-invariant. Hence the only
supersingular j-invariant is zero.

Over a valued field of residue characteristic five, the integral j-invariants
with supersingular residue therefore form the open unit ball. This gives the local
condition for potentially good supersingular reduction in the 3–5 switch.
The ordinary residues correspond to the unit sphere.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, III.1.7 and V.4.1(b).
-/

public section

open TauCeti

variable {K : Type*} [Field K]

open IsLocalRing

/-- Above five, the integral j-invariants with supersingular residue form the open unit ball. -/
theorem Valuation.image_val_preimage_residue_supersingularJInvariants_of_char_five
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    [CharP (ResidueField v.valuationSubring) 5] :
    ((↑) : v.valuationSubring → K) ''
        (residue v.valuationSubring ⁻¹'
          supersingularJInvariants (ResidueField v.valuationSubring) 5) =
      {j | v j < 1} := by
  rw [supersingularJInvariants_eq_singleton_of_char_five]
  ext j
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, residue_eq_zero_iff,
    v.mem_maximalIdeal_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · exact fun hj ↦ ⟨⟨j, hj.le⟩, hj, rfl⟩

/-- Above five, integral j-invariants with ordinary residue form the unit sphere. -/
theorem Valuation.image_val_preimage_residue_compl_supersingularJInvariants_of_char_five
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    [CharP (ResidueField v.valuationSubring) 5] :
    ((↑) : v.valuationSubring → K) ''
        (residue v.valuationSubring ⁻¹'
          (supersingularJInvariants (ResidueField v.valuationSubring) 5)ᶜ) =
      {j | v j = 1} := by
  rw [supersingularJInvariants_eq_singleton_of_char_five]
  ext j
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
    residue_eq_zero_iff,
    v.mem_maximalIdeal_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact le_antisymm x.property (le_of_not_gt hx)
  · exact fun hj ↦ ⟨⟨j, hj.le⟩, not_lt.mpr hj.ge, rfl⟩
