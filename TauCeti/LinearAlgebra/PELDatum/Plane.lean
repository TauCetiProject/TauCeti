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
import Mathlib.LinearAlgebra.TensorProduct.Prod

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

/-- The two real coordinates of a rational plane after scalar extension. -/
private def planeEquiv : (ℝ ⊗[ℚ] (ℚ × ℚ)) ≃ₗ[ℝ] (ℝ × ℝ) :=
  (TensorProduct.prodRight ℚ ℝ ℝ ℚ ℚ).trans
    ((TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).prodCongr
      (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ))

@[simp]
private theorem planeEquiv_tmul (r : ℝ) (x : ℚ × ℚ) :
    planeEquiv (r ⊗ₜ[ℚ] x) = (r * x.1, r * x.2) := by
  simp [planeEquiv, Algebra.smul_def, mul_comm]

private theorem plane_realForm (d : ℤ) (hd : d ≠ 0) :
    (SymplecticOLattice.plane d hd).realForm =
      ((stdSymplecticForm (V := ℝ)).rescale (d : ℝ) (by exact_mod_cast hd)).transport
        planeEquiv.symm := by
  apply SymplecticForm.toBilinForm_injective
  refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b y => ?_
  rw [SymplecticOLattice.realForm_toBilinForm, LinearMap.BilinForm.baseChange_tmul,
    SymplecticOLattice.pairing_plane, SymplecticOLattice.planePairing_apply,
    SymplecticForm.transport_toBilinForm, LinearMap.BilinForm.congr_apply]
  simp [SymplecticForm.rescale_toBilinForm, Algebra.smul_def]
  ring

/-- The genus-one integral Siegel datum with polarization type `d > 0`, in the convention
`ψ(e,f) = -d` and `Je = -f`. -/
def siegelPlane (d : ℤ) (hd : 0 < d) : IntegralPELDatum StarOrder.int (ℚ × ℚ) :=
  ofInt (SymplecticOLattice.plane (-d) (neg_ne_zero.mpr hd.ne'))
    ((-AlmostComplexStructure.product ℝ).transport planeEquiv.symm) (by
      rw [plane_realForm]
      exact (stdSymplecticForm_compatible_product.rescale_neg_of_neg
        (by exact_mod_cast neg_neg_of_pos hd)).transport planeEquiv.symm)

/-- The rational pairing on the lattice has the prescribed negative weight. -/
@[simp]
theorem siegelPlane_pairing (d : ℤ) (hd : 0 < d) (x y : ℚ × ℚ) :
    (siegelPlane d hd).lattice.pairing x y = -(d : ℚ) * (x.1 * y.2 - x.2 * y.1) := by
  simp [siegelPlane]

/-- The complex structure sends `e` to `-f` and `f` to `e`. -/
@[simp]
theorem siegelPlane_J_tmul (d : ℤ) (hd : 0 < d) (r : ℝ) (x : ℚ × ℚ) :
    (siegelPlane d hd).J (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] (x.2, -x.1) := by
  apply planeEquiv.injective
  simp [siegelPlane]

/-- The genus-one lattice of type `d` has dual index `d²`. -/
@[simp]
theorem siegelPlane_dualIndex (d : ℤ) (hd : 0 < d) :
    (siegelPlane d hd).lattice.dualIndex = d.natAbs ^ 2 := by
  simp [siegelPlane]

-- The nonzero scalar representation is faithful, so this datum admits rational promotion.
example (d : ℤ) (hd : 0 < d) : RationalPELDatum ℚ (ℚ × ℚ) :=
  (siegelPlane d hd).toRational inferInstance

end TauCeti.IntegralPELDatum
