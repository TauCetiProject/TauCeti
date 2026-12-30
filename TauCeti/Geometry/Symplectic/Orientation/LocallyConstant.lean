/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# The complex orientation is locally constant

The complex orientation of a complex structure `J` on a finite-dimensional real vector space
(`TauCeti.AlmostComplexStructure.orientation`) is the symplectic orientation of every symplectic
form which tames `J`, and taming a fixed form is an open condition on `J`
(`TauCeti.SymplecticForm.Tames.eventually_of_continuousAt`). So in a family of complex structures
on one vector space which is continuous at a point, the complex orientation is constant near that
point (`TauCeti.AlmostComplexStructure.eventually_orientation_eq_of_continuousAt`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press (2017), Section 2.5 (complex structures on vector spaces and their orientations).
-/

public section

open Filter Module
open scoped Topology

namespace TauCeti

/-- **The orientation of a complex structure is locally constant.** In a family of complex
structures on a finite-dimensional real vector space which is continuous at `x`, the structures at
points near `x` induce the orientation of the structure at `x`. -/
theorem AlmostComplexStructure.eventually_orientation_eq_of_continuousAt {X V : Type*}
    [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : X → AlmostComplexStructure V} {x : X}
    (hJ : ContinuousAt (fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap) x) {k : ℕ}
    (hk : finrank ℝ V = k) :
    ∀ᶠ y in 𝓝 x, (J y).orientation hk = (J x).orientation hk := by
  obtain ⟨σ, hσ⟩ := (J x).exists_tames
  filter_upwards [hσ.eventually_of_continuousAt hJ] with y hy
  rw [AlmostComplexStructure.orientation_eq_of_tames hy,
    AlmostComplexStructure.orientation_eq_of_tames hσ]

end TauCeti
