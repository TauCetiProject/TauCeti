/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Hamiltonian.OrbitRotation

/-!
# The degree of a Hamiltonian orbit in the Floer complex

Let `H` be a jointly `C²` time-dependent Hamiltonian on a finite-dimensional symplectic vector space
`(V, ω)`. The generators of its Floer complex are the one-periodic orbits in a set `K`
(`TauCeti.SymplecticForm.periodicOrbitsIn`), graded by the Conley–Zehnder index. The index
`TauCeti.SymplecticForm.orbitConleyZehnderIndex` is a real number, defined for every orbit. This
file defines the integer degree `TauCeti.SymplecticForm.floerDegree` as its floor, and proves that
the degree of a nondegenerate orbit is equal to its index
(`TauCeti.SymplecticForm.intCast_floerDegree`). The index of the reversed orbit `t ↦ x(-t)` of
`-H(-t)` is minus this degree
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree`). Two nondegenerate
orbits, possibly of different Hamiltonians, have the same degree exactly when they have the same
index (`TauCeti.SymplecticForm.floerDegree_eq_floerDegree_iff`). The degree depends only on the
Hamiltonian vector fields and the loop (`TauCeti.SymplecticForm.floerDegree_congr`), so it is the
same for `H` and `H + c(t)` (`TauCeti.SymplecticForm.floerDegree_addConst`). For `H` of
period one in time, moving the time origin of an orbit by `a` does not change its degree
(`TauCeti.SymplecticForm.floerDegree_rotate`).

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

/-- **The index of a reversed orbit.** For a nondegenerate one-periodic orbit `x` of a one-periodic
Hamiltonian `H`, the Conley–Zehnder index of the reversed orbit `t ↦ x(-t)` of `-H(-t)` is minus the
degree of `x`. -/
theorem orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree (hH : ContDiff ℝ 2 (uncurry H))
    (hHp : Periodic H 1) {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (x : ω.periodicOrbitsIn H K)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x.val 0)) :
    ω.orbitConleyZehnderIndex (H := fun t y ↦ -H (-t) y) hH.uncurry_neg_comp_neg
      ((periodicOrbitsIn.continuous x).comp continuous_neg) = -(floerDegree hH x : ℝ) := by
  rw [ω.orbitConleyZehnderIndex_comp_neg hH hHp (periodicOrbitsIn.continuous x)
    (periodicOrbitsIn.periodic x), intCast_floerDegree hH hL x hnd]

/-- **Nondegenerate orbits have the same degree exactly when they have the same index.** For
nondegenerate orbits `x` of `H` in `K` and `y` of `H'` in `K'`, possibly of different Hamiltonians,
the degrees of `x` and `y` agree if and only if their Conley–Zehnder indices do. -/
theorem floerDegree_eq_floerDegree_iff {H' : ℝ → V → ℝ} {K' : Set V}
    (hH : ContDiff ℝ 2 (uncurry H)) (hH' : ContDiff ℝ 2 (uncurry H')) {L L' : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hL' : LipschitzWith L' (ω.timeDependentHamiltonianSuspension H'))
    {x : ω.periodicOrbitsIn H K} {y : ω.periodicOrbitsIn H' K'}
    (hx : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x.val 0))
    (hy : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H' hL' 0 1) (y.val 0)) :
    floerDegree hH x = floerDegree hH' y ↔
      ω.orbitConleyZehnderIndex hH (periodicOrbitsIn.continuous x) =
        ω.orbitConleyZehnderIndex hH' (periodicOrbitsIn.continuous y) := by
  rw [← intCast_floerDegree hH hL x hx, ← intCast_floerDegree hH' hL' y hy, Int.cast_inj]

/-- The degree of an orbit depends only on the Hamiltonian vector fields and on the loop: equal
vector fields and equal loops give equal degrees, even when the loops are viewed as orbits in
different sets. In particular the degree is the same for `H` and `H + c(t)`. -/
theorem floerDegree_congr {H' : ℝ → V → ℝ} {K' : Set V} (hH : ContDiff ℝ 2 (uncurry H))
    (hH' : ContDiff ℝ 2 (uncurry H'))
    (h : ∀ t, ω.hamiltonianVectorField (H t) = ω.hamiltonianVectorField (H' t))
    {x : ω.periodicOrbitsIn H K} {x' : ω.periodicOrbitsIn H' K'} (hx : x.val = x'.val) :
    floerDegree hH x = floerDegree hH' x' := by
  rw [floerDegree_def, floerDegree_def, ω.orbitConleyZehnderIndex_congr hH _ hH' _ h hx]

/-- The degree of an orbit is the same for `H + c(t)` as for `H`. -/
theorem floerDegree_addConst {c : ℝ → ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)) (x : ω.periodicOrbitsIn H K) :
    floerDegree hHc (periodicOrbitsIn.addConst c x) = floerDegree hH x :=
  floerDegree_congr hHc hH
    (fun t ↦ ω.hamiltonianVectorField_add_const (H t) (c t)) (periodicOrbitsIn.coe_addConst ..)

/-- **The degree of an orbit does not depend on the time origin**, for `H` of period one in time. -/
theorem floerDegree_rotate {hH : ContDiff ℝ 2 (uncurry H)} (hHp : Periodic H 1) (a : ℝ)
    (x : ω.periodicOrbitsIn H K) :
    floerDegree (hH.uncurry_comp_add_right a) (periodicOrbitsIn.rotate a x) = floerDegree hH x := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ ((ω.orbitConleyZehnderIndex_congr _ _ _ _ (fun _ ↦ rfl)
    (periodicOrbitsIn.coe_rotate a x)).trans (ω.orbitConleyZehnderIndex_comp_add_right hH hHp
      (periodicOrbitsIn.continuous x) (periodicOrbitsIn.periodic x) a))

end TauCeti.SymplecticForm
