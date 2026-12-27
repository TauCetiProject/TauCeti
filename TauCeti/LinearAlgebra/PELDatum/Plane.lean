/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PELDatum.Rational
public import TauCeti.LinearAlgebra.SymplecticOLattice.Plane
import TauCeti.Geometry.Symplectic.Rescale
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Siegel data in genus one

The integral plane with pairing `-d (x₁y₂ - x₂y₁)` for a positive integer `d` is an integral
PEL datum, with complex structure `(x₁, x₂) ↦ (x₂, -x₁)` in real coordinates. Its dual index
is `d²`, so the type-one plane is self-dual. This fixes the sign convention for the pairing
and complex structure independently of the choice of a polarization degree.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.IntegralPELDatum

/-- The genus-one integral Siegel datum with polarization type `d > 0`, in the convention
`ψ(e,f) = -d` and `Je = -f`. -/
def siegelPlane (d : ℤ) (hd : 0 < d) : IntegralPELDatum StarOrder.int (ℚ × ℚ) :=
  ofInt (SymplecticOLattice.plane (-d) (neg_ne_zero.mpr hd.ne'))
    ((-AlmostComplexStructure.product ℝ).transport (TensorProduct.prodScalarRight ℚ ℝ ℝ).symm) (by
      rw [SymplecticOLattice.realForm_plane]
      exact (stdSymplecticForm_compatible_product.rescale_neg_of_neg
        (by exact_mod_cast neg_neg_of_pos hd)).transport (TensorProduct.prodScalarRight ℚ ℝ ℝ).symm)

/-- The underlying symplectic lattice of the Siegel plane is the integral plane of weight `-d`
with its scalar-order action. -/
@[simp]
theorem siegelPlane_lattice (d : ℤ) (hd : 0 < d) :
    (siegelPlane d hd).lattice =
      (SymplecticOLattice.plane (-d) (neg_ne_zero.mpr hd.ne')).ofInt := by
  simp [siegelPlane]

-- The rational pairing on the lattice has the prescribed negative weight.
example (d : ℤ) (hd : 0 < d) (x y : ℚ × ℚ) :
    (siegelPlane d hd).lattice.pairing x y = -(d : ℚ) * (x.1 * y.2 - x.2 * y.1) := by
  simp

/-- The complex structure sends `e` to `-f` and `f` to `e`. -/
@[simp]
theorem siegelPlane_J_tmul (d : ℤ) (hd : 0 < d) (r : ℝ) (x : ℚ × ℚ) :
    (siegelPlane d hd).J (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (x.2, -x.1) := by
  apply (TensorProduct.prodScalarRight ℚ ℝ ℝ).injective
  simp [siegelPlane]

-- The genus-one lattice of type `d` has dual index `d²`.
example (d : ℤ) (hd : 0 < d) :
    (siegelPlane d hd).lattice.dualIndex = d.natAbs ^ 2 := by
  simp

-- The nonzero scalar representation is faithful, so this datum admits rational promotion.
example (d : ℤ) (hd : 0 < d) : RationalPELDatum ℚ (ℚ × ℚ) :=
  (siegelPlane d hd).toRational inferInstance

end TauCeti.IntegralPELDatum
