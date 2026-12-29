/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.LatticeChart

import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.SquareZero

/-!
# Checks for the lattice charts of the loop Grassmannian of `GL_n`

At pole order zero every point of the chart is the standard lattice. Over the dual numbers of a
nonzero ring, the lattice of `1 + ε X⁻¹` and the standard lattice are two distinct points of the
chart of pole order one, so the chart sees this nonreduced deformation.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry PowerSeries LaurentSeries

namespace TauCeti.AffineGrassmannian.LatticeChartExamples

open ProjectiveLattice

variable (R : Type u) [CommRing R]

/-- At pole order zero, every point of the chart is the standard lattice. -/
example (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (f : {f : Spec (.of A) ⟶ latticeChart R n 0 //
      f ≫ latticeChartToSpec R n 0 = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((latticeChartEquiv R n 0 A).symm f).val = standard A⟦X⟧ A⸨X⸩ (Fin n) :=
  isBounded_zero_iff.mp ((latticeChartEquiv R n 0 A).symm f).property

/-- Over the dual numbers of a nonzero ring, the lattice of `1 + ε X⁻¹` and the standard lattice
give distinct points of the chart of pole order one. -/
example [Nontrivial R] :
    latticeChartEquiv R 1 1 (DualNumber R)
        ⟨squareZeroLattice (Fin 1) (DualNumber.eps : DualNumber R) DualNumber.eps_mul_eps,
          isBounded_squareZeroLattice _ _⟩ ≠
      latticeChartEquiv R 1 1 (DualNumber R)
        ⟨standard (DualNumber R)⟦X⟧ (DualNumber R)⸨X⸩ (Fin 1),
          (isBounded_zero_iff.mpr rfl).mono zero_le_one⟩ := by
  have heps : (DualNumber.eps : DualNumber R) ≠ 0 := by
    intro h
    have h1 := congrArg TrivSqZeroExt.snd h
    exact one_ne_zero (by simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] using h1)
  exact (latticeChartEquiv R 1 1 (DualNumber R)).injective.ne fun h ↦
    squareZeroLattice_ne_standard DualNumber.eps_mul_eps heps (congrArg Subtype.val h)

end TauCeti.AffineGrassmannian.LatticeChartExamples
