/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage

/-!
# The product of a circle with a three-manifold has no exceptional spheres

Let `N` be a closed oriented three-manifold and give `(ℝ / Tℤ) × N` the product orientation. Its
integral intersection form is even
(`TauCeti.HomologicalOrientation.even_intersectionForm_self_addCircle_prod`), so no class has
square `-1`. Hence, for every almost complex structure `J`, the set `Exc_J` of embedded
`J`-holomorphic spheres of square `-1` is empty
(`TauCeti.exceptionalImages_addCircle_prod_eq_empty`), and every class is good for `J`
(`TauCeti.isGoodClass_of_even`). This is the topological reason why the comparison of
Seiberg–Witten and Gromov invariants for the products `(ℝ / Tℤ) × Y_φ` of symplectic suspensions
has no exceptional-sphere case.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (ℝ × F) (AddCircle T × N)] {I : ModelWithCorners ℝ (ℝ × F) (ℝ × F)}
  [IsManifold I ∞ (AddCircle T × N)]

/-- **`(ℝ / Tℤ) × N` has no exceptional spheres.** For a closed oriented three-manifold `N` and
the product orientation of `(ℝ / Tℤ) × N` of
`TauCeti.HomologicalOrientation.even_intersectionForm_self_addCircle_prod`, the intersection form
is even, so no almost complex structure `J` on `(ℝ / Tℤ) × N` has an embedded `J`-holomorphic
sphere of square `-1`, and every class is good for `J` (`TauCeti.isGoodClass_of_even`). -/
theorem exceptionalImages_addCircle_prod_eq_empty
    (J : SmoothAlmostComplexStructure I (AddCircle T × N)) (oN : HomologicalOrientation N F 3)
    (hN : Module.finrank ℝ F = 3) :
    exceptionalImages J ((HomologicalOrientation.prod (by simp)
      ((-AddCircle.orientation T).toHomologicalOrientation (by simp : Module.finrank ℝ ℝ = 0 + 1))
        oN).intersectionForm (by rw [Module.finrank_prod, hN]; simp) rfl) = ∅ :=
  exceptionalImages_eq_empty_of_even
    (HomologicalOrientation.even_intersectionForm_self_addCircle_prod oN hN)

end TauCeti
