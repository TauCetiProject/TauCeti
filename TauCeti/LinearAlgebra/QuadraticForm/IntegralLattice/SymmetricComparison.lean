/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.QuadraticForm.IntegralLattice.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Comparison with symmetric integer lattices

`IntegralQuadraticLattice.toIntegralLattice` equips the same carrier with the polar pairing
of its quadratic form, which is integral on the carrier by
`IntegralQuadraticLattice.algebraMap_polar_integralForm`.

`IntegralLattice.toIntegralQuadraticLattice` equips the carrier with its quadratic norm
`IntegralLattice.norm`. Converting back preserves the carrier and doubles the pairing, as
stated in `IntegralLattice.toIntegralQuadraticLattice_toIntegralLattice`.
-/

public section

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace IntegralQuadraticLattice

variable {Q : QuadraticForm ℚ V}

/-- Equip the carrier of an integral quadratic lattice with its symmetric polar pairing. -/
def toIntegralLattice (L : IntegralQuadraticLattice ℤ Q) : IntegralLattice V :=
  IntegralLattice.ofSubmodule L.carrier Q.polarBilin Q.isSymm_polarBilin
    (fun x hx ↦ by
      rw [LinearMap.BilinForm.mem_dualSubmodule]
      intro y hy
      rw [QuadraticMap.polarBilin_apply_apply, Submodule.mem_one]
      exact ⟨QuadraticMap.polar L.integralForm ⟨x, hx⟩ ⟨y, hy⟩,
        L.algebraMap_polar_integralForm ⟨x, hx⟩ ⟨y, hy⟩⟩)

/-- Conversion to a symmetric lattice keeps the embedded integer carrier. -/
@[simp]
theorem toIntegralLattice_carrier (L : IntegralQuadraticLattice ℤ Q) :
    L.toIntegralLattice.carrier = L.carrier :=
  IntegralLattice.ofSubmodule_carrier ..

/-- The converted lattice carries the polar pairing of the original quadratic form `Q`. -/
@[simp]
theorem toIntegralLattice_form (L : IntegralQuadraticLattice ℤ Q) :
    L.toIntegralLattice.form = Q.polarBilin :=
  IntegralLattice.ofSubmodule_form ..

end IntegralQuadraticLattice

namespace IntegralLattice

/-- Regard the carrier of a symmetric lattice as an integral quadratic lattice for its
quadratic norm `L.norm`, without changing the embedded integer carrier. -/
def toIntegralQuadraticLattice (L : IntegralLattice V) : IntegralQuadraticLattice ℤ L.norm :=
  IntegralQuadraticLattice.ofCarrier L.carrier fun x hx ↦
    ⟨L.integralNorm ⟨x, hx⟩, L.integralNorm_cast ⟨x, hx⟩⟩

/-- The integral quadratic lattice of the norm has the same embedded integer carrier. -/
@[simp]
theorem toIntegralQuadraticLattice_carrier (L : IntegralLattice V) :
    L.toIntegralQuadraticLattice.carrier = L.carrier :=
  IntegralQuadraticLattice.carrier_ofCarrier ..

/-- Taking the polar pairing of the norm preserves the carrier and doubles the pairing. -/
@[simp]
theorem toIntegralQuadraticLattice_toIntegralLattice (L : IntegralLattice V) :
    L.toIntegralQuadraticLattice.toIntegralLattice = (2 : ℤ) • L := by
  apply IntegralLattice.ext
  · rw [IntegralQuadraticLattice.toIntegralLattice_carrier, toIntegralQuadraticLattice_carrier,
      smul_carrier]
  · rw [IntegralQuadraticLattice.toIntegralLattice_form, norm_def, smul_form, Int.cast_ofNat]
    exact LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip
      (LinearMap.ext₂ fun x y ↦ L.isSymm.eq y x)

end IntegralLattice

end TauCeti
