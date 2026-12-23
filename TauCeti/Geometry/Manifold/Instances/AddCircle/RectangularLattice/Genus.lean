/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.Basic

/-!
# The genus of the Riemann surface `ℂ ⧸ (pℤ + qiℤ)`

For positive periods `p` and `q`, the compact Riemann surface `ℂ ⧸ (pℤ + qiℤ)` is homeomorphic,
through `[z] ↦ ([Re z], [Im z])` (`TauCeti.rectangularLatticeQuotientDiffeomorph`), to the product
of the circles `ℝ / pℤ` and `ℝ / qℤ`. Its topological genus is therefore that of the torus
(`TauCeti.RiemannSurface.genus_torus`), namely one.

## Main results

* `TauCeti.genus_rectangularLatticeQuotient`: the Riemann surface `ℂ ⧸ (pℤ + qiℤ)` has genus one.
-/

public section

noncomputable section

namespace TauCeti

variable (p q : ℝ) [Fact (0 < p)] [Fact (0 < q)]

/-- **The complex torus `ℂ ⧸ (pℤ + qiℤ)` has genus one.** Through `[z] ↦ ([Re z], [Im z])` it is
homeomorphic to the product of the circles `ℝ / pℤ` and `ℝ / qℤ`, whose Euler characteristic is
`0`. -/
@[simp]
theorem genus_rectangularLatticeQuotient :
    RiemannSurface.genus (ℂ ⧸ rectangularLattice p q) = 1 := by
  have (i : Fin 2) : NeZero (![p, q] i) := by
    fin_cases i
    · exact ⟨(Fact.out : 0 < p).ne'⟩
    · exact ⟨(Fact.out : 0 < q).ne'⟩
  let e : (ℂ ⧸ rectangularLattice p q) ≃ₜ ∀ i, AddCircle (![p, q] i) :=
    (rectangularLatticeQuotientDiffeomorph p q 0).toHomeomorph.trans
      (Homeomorph.piFinTwo fun i ↦ AddCircle (![p, q] i)).symm
  rw [e.toHomotopyEquiv.genus_eq, RiemannSurface.genus_torus]

end TauCeti
