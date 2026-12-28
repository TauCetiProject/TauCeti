/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder

/-!
# The degree of a Hamiltonian orbit in the Floer complex

Let `H` be a jointly `C²` time-dependent Hamiltonian on a finite-dimensional symplectic vector space
`(V, ω)`. The generators of its Floer complex are the one-periodic orbits in a set `K`
(`TauCeti.SymplecticForm.periodicOrbitsIn`), graded by the Conley–Zehnder index. The index
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` is a real number, defined for every orbit. This
file defines the integer degree `TauCeti.SymplecticForm.floerDegree` as its floor, and proves that
the degree of a nondegenerate orbit is equal to its index
(`TauCeti.SymplecticForm.intCast_floerDegree`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2, on the grading of the Floer complex.
-/

public section

noncomputable section

open Function
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {K : Set V}

/-- The **degree** of a one-periodic orbit in the cohomologically graded Floer complex: its
Conley–Zehnder index `TauCeti.SymplecticForm.orbitConleyZehnderIndex`, rounded down to an integer.
For a nondegenerate orbit the index is an integer, and nothing is lost by rounding
(`TauCeti.SymplecticForm.intCast_floerDegree`). -/
def floerDegree (hH : ContDiff ℝ 2 (uncurry H)) (x : ω.periodicOrbitsIn H K) : ℤ :=
  ⌊ω.orbitConleyZehnderIndex hH (periodicOrbitsIn.continuous x)⌋

/-- The degree of an orbit, nondegenerate or not, is the floor of its Conley–Zehnder index. -/
theorem floerDegree_def (hH : ContDiff ℝ 2 (uncurry H)) (x : ω.periodicOrbitsIn H K) :
    floerDegree hH x = ⌊ω.orbitConleyZehnderIndex hH (periodicOrbitsIn.continuous x)⌋ :=
  (rfl)

/-- **The degree of a nondegenerate orbit is its Conley–Zehnder index.** -/
theorem intCast_floerDegree (hH : ContDiff ℝ 2 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) (x : ω.periodicOrbitsIn H K)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x.val 0)) :
    (floerDegree hH x : ℝ) = ω.orbitConleyZehnderIndex hH (periodicOrbitsIn.continuous x) := by
  obtain ⟨k, hk, -⟩ :=
    ω.exists_int_orbitConleyZehnderIndex_eq hH hL (periodicOrbitsIn.hasDerivAt x) hnd
  rw [floerDegree, hk, Int.floor_intCast]

end TauCeti.SymplecticForm
