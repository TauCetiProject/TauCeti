/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Coquasitriangular

/-!
# The antipode formulas for coquasitriangular structures

For a coquasitriangular structure `r` on a Hopf algebra `H` with antipode `S`, the form
`(x, y) ↦ r(S x, y)` is the convolution inverse of `r`, and `r(S x, S y) = r(x, y)`. These are the
duals of the formulas for R-matrices in `TauCeti.Algebra.HopfAlgebra.RMatrix`.

## Main statements

* `TauCeti.CoquasitriangularStructure.coe_inv_unit_isUnit_toConv`: `r⁻¹(x, y) = r(S x, y)`.
* `TauCeti.CoquasitriangularStructure.r_antipode_tmul_antipode`: `r(S x, S y) = r(x, y)`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.5
  (cobraided bialgebras).
-/

public section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace TauCeti.CoquasitriangularStructure

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  (ρ : CoquasitriangularStructure k H)

/-- The convolution inverse of `r` is the form `(x, y) ↦ r(S x, y)`. -/
theorem coe_inv_unit_isUnit_toConv :
    ((ρ.isUnit_toConv.unit⁻¹ : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ) : WithConv (H ⊗[k] H →ₗ[k] k)) =
      toConv (ρ.r ∘ₗ (antipode k).rTensor H) := by
  refine Units.inv_eq_of_mul_eq_one_left (WithConv.ext <| TensorProduct.ext' fun x y ↦ ?_)
  rw [IsUnit.unit_spec]
  rw [((ℛ k x).tmul (ℛ k y)).convMul_apply]
  simpa [Finset.sum_product_right] using
    ρ.skewHopfPairing.sum_apply_antipode_mul_apply (ℛ k y) (ℛ k x)

/-- The antipode preserves a coquasitriangular structure: `r(S x, S y) = r(x, y)`. -/
@[simp]
theorem r_antipode_tmul_antipode (x y : H) :
    ρ.r (antipode k x ⊗ₜ antipode k y) = ρ.r (x ⊗ₜ y) := by
  rw [← ρ.skewHopfPairing_apply (antipode k y) (antipode k x), ← ρ.skewHopfPairing_apply y x]
  exact ρ.skewHopfPairing.apply_antipode_antipode y x

end TauCeti.CoquasitriangularStructure
