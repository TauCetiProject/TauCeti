/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic

/-!
# The local determinant and height cost of one lift

The lift volume ratio factors as a power of an inverse scalar ratio times the ratio of two
determinants. The local determinant estimate is
`RingHom.norm_det_orthogonalCompression_le`: if an auxiliary endomorphism clears an orthogonal
compression into the coordinate lattice, its determinant bounds that of the compression.
`TauCeti.PrimePadicIso.heightLe_inv_pow_mul_div_const` combines the local determinant bounds
with the archimedean and inverse-ratio bounds.

## References

* L. Sernau, `lsernau/grh-lean` at commit `72fead1`, `New/OneLift/LiftVolumeHeight.lean`
  (`New.Data.heightLe_liftDeterminant_ratio`).
-/

public section

namespace TauCeti.PrimePadicIso

/-- The product of an inverse-ratio power and a quotient by a constant has height at most
`d * c_γ + c_arch + s * β_tot` under the stated local and archimedean bounds. -/
theorem heightLe_inv_pow_mul_div_const (vol_ratio γ_ratio det_comp : PrimePadicIso → ℂ)
    (det_base : ℂ) (d : ℕ) (s c_γ c_arch β_tot : ℝ) (β : ℕ → ℝ)
    (hvol : ∀ ι, vol_ratio ι = (γ_ratio ι)⁻¹ ^ d * (det_comp ι / det_base))
    (hγ : HeightLe (fun ι ↦ (γ_ratio ι)⁻¹) c_γ)
    (h_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ det_base‖ ≤ Real.exp c_arch)
    (h_padic : ∀ ι : PrimePadicIso,
      ‖ι.iso (det_comp ι)‖ ≤ Real.exp (s * β ι.prime))
    (hβ_sum : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → ∑ ℓ ∈ S, β ℓ ≤ β_tot)
    (hs : 0 ≤ s) :
    HeightLe vol_ratio (d * c_γ + c_arch + s * β_tot) := by
  have hdet : HeightLe (fun ι ↦ det_comp ι / det_base)
      (c_arch + s * β_tot) :=
    HeightLe.div_const_of_le h_arch (fun ℓ ↦ s * β ℓ) h_padic
      fun S hS ↦ by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hβ_sum S hS) hs)
  refine ((hγ.pow d).mul hdet).mono (by rw [add_assoc]) fun ι ↦ ?_
  simp only [hvol, Pi.mul_apply, Pi.pow_apply]
  exact le_rfl

end TauCeti.PrimePadicIso
