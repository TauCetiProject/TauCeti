/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PELDatum.Basic
public import TauCeti.LinearAlgebra.SymplecticOLattice.Siegel

/-!
# The principal Siegel datum

The Siegel lattice `ℤ^{ι ⊕ ι}`, with the pairing of Gram matrix `Matrix.J` and the complex structure
`h(√−1) e_i = -f_i`, `h(√−1) f_i = e_i`, is an integral PEL datum over the integer order of `ℚ` with
the identity involution: the principal Siegel datum of genus `|ι|`. Its lattice is self-dual, of
dual index one. Its similitude group is `GSp_{2g}`, and it indexes the moduli of principally
polarized abelian schemes of dimension `g = |ι|`.

In genus one, `TauCeti.IntegralPELDatum.siegelPlane` gives the data of all polarization types, on
the lattice `ℤ²` in `ℚ × ℚ`, in the same sign convention.

## Main definitions

* `TauCeti.IntegralPELDatum.siegel ι`: the principal Siegel datum.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, §1.2.1.
* J. S. Milne, *Introduction to Shimura varieties*, §6.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.IntegralPELDatum

open SymplecticOLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The **principal Siegel datum** of genus `|ι|`: the Siegel lattice, over the integer order of
`ℚ` with the identity involution, with the complex structure `J e_i = -f_i`, `J f_i = e_i`. -/
def siegel : IntegralPELDatum StarOrder.int (ι ⊕ ι → ℚ) :=
  ofRatComplexStructure (fun x hx ↦ by simpa [Algebra.trace_self_apply] using mul_self_pos.2 hx)
    (SymplecticOLattice.siegel ι).ofInt (siegelComplexStructure ι)
    siegelComplexStructure_siegelComplexStructure (fun b v ↦ map_smul _ b v)
    (by simpa using siegelPairing_siegelComplexStructure_siegelComplexStructure)
    (by simpa using fun v ↦ siegelPairing_siegelComplexStructure_self_pos (v := v))

@[simp]
theorem siegel_lattice : (siegel ι).lattice = (SymplecticOLattice.siegel ι).ofInt :=
  ofRatComplexStructure_lattice ..

/-- The complex structure of the Siegel datum is the real extension of `-Matrix.J ι ℚ`. -/
@[simp]
theorem siegel_J_tmul (r : ℝ) (v : ι ⊕ ι → ℚ) :
    (siegel ι).J (r ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] siegelComplexStructure ι v := by
  simp [siegel]

/-- For the Siegel datum, `h(√−1) e_i = -f_i`. -/
theorem siegel_h_I_tmul_single_inl (i : ι) :
    (siegel ι).h Complex.I (1 ⊗ₜ[ℚ] Pi.single (.inl i) 1) =
      -(1 ⊗ₜ[ℚ] Pi.single (.inr i) 1) := by
  simp [siegelComplexStructure_single_inl, TensorProduct.tmul_neg]

/-- For the Siegel datum, `h(√−1) f_i = e_i`. -/
theorem siegel_h_I_tmul_single_inr (i : ι) :
    (siegel ι).h Complex.I (1 ⊗ₜ[ℚ] Pi.single (.inr i) 1) = 1 ⊗ₜ[ℚ] Pi.single (.inl i) 1 := by
  simp [siegelComplexStructure_single_inr]

-- The Siegel datum of every genus has dual index one.
example : (siegel ι).lattice.dualIndex = 1 := by simp

end TauCeti.IntegralPELDatum
