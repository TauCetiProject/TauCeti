/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Cohomology

/-!
# The class of the mod-two unit chain in Floer cohomology

Let `H` be a one-periodic Hamiltonian on a symplectic vector space `(V, ω)` of dimension `2n`. The
unit chain `TauCeti.SymplecticForm.pssUnitChain` counts, modulo two, the negative PSS planes in a
set `B` with a given output. It is supported on the orbits of degree `n`, so its cochain degree is
zero (`TauCeti.SymplecticForm.pssUnitChain_mem_floerCochainGrading`), the degree of a unit for the
pair-of-pants product on Floer cohomology. When it is a cycle, it defines a class
`TauCeti.SymplecticForm.pssUnitClass` in the Floer cohomology of degree zero. For regular data that
satisfy an a priori bound it is a cycle, by
`TauCeti.SymplecticForm.floerMatrix_mulVec_pssUnitChain_eq_zero`.

That this class is a unit for the product is not proved here in general. For the Hamiltonian of a
quadratic maximum it is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Cohomology.Quadratic`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  maps given by planes and the unit.
-/

public section

noncomputable section

open Function Matrix

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {B : Set V} {hH : ContDiff ℝ 2 (uncurry H)}

/-- **The unit chain has cochain degree zero.** -/
theorem pssUnitChain_mem_floerCochainGrading :
    ω.pssUnitChain J B hH ∈ floerCochainGrading B hH 0 :=
  mem_floerCochainGrading.2 fun _ hx ↦ by
    rw [add_zero, floerDegree_eq_of_pssUnitChain_ne_zero hx]

variable [Fintype (ω.periodicOrbitsIn H B)]

/-- **The class of the unit chain** in the mod-two Floer cohomology of degree zero, for a unit chain
that is a cycle. -/
def pssUnitClass (h : ω.floerMatrix Je B hH *ᵥ ω.pssUnitChain J B hH = 0) :
    ω.floerCohomology Je B hH 0 :=
  Submodule.Quotient.mk ⟨ω.pssUnitChain J B hH,
    LinearMap.mem_cocycles_iff.2 ⟨h, pssUnitChain_mem_floerCochainGrading⟩⟩

/-- The class of the unit chain is represented by the unit chain. -/
theorem pssUnitClass_def (h : ω.floerMatrix Je B hH *ᵥ ω.pssUnitChain J B hH = 0) :
    pssUnitClass h = Submodule.Quotient.mk ⟨ω.pssUnitChain J B hH,
      LinearMap.mem_cocycles_iff.2 ⟨h, pssUnitChain_mem_floerCochainGrading⟩⟩ :=
  (rfl)

end TauCeti.SymplecticForm
