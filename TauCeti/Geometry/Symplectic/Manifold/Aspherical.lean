/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern

/-!
# Symplectically aspherical and atoroidal manifolds

Hamiltonian Floer theory on a closed or convex symplectic manifold `(M, σ)` without sphere
bubbling is built under two standing conditions on the closed surfaces in `M`, each consisting of an
area condition and a Chern condition.

* `σ` is **symplectically aspherical** (`TauCeti.SmoothTwoForm.IsSymplecticallyAspherical`) when
  the symplectic area and the first Chern number of every sphere vanish: `σ` vanishes on spheres
  (`TauCeti.VanishesOnSpheres`), and the first Chern number `c₁ : π₂(M, x) → ℤ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom`) is zero at every point. Under this
  condition the action functional and the Conley–Zehnder grading are defined on contractible
  loops, through caps.
* `σ` is **symplectically atoroidal** (`TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal`) when the
  same holds for every torus: `σ` vanishes on tori (`TauCeti.VanishesOnTori`), and the first Chern
  number of every map of the torus
  (`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber`) is zero. Under this condition the
  action functional and the grading are defined on all free loops, through cylinders to a reference
  loop in each free homotopy class; the Conley–Zehnder index through such a cylinder does not
  depend on the cylinder
  (`TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal.torusClutchingNumber_eq_zero` supplies the
  hypothesis of `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero`).

Both conditions carry the nondegeneracy of `σ`, which the first Chern number needs. The area
conditions are stated on smooth maps of the square, along which the symplectic area is an integral,
and the Chern conditions on continuous maps of the square.

Atoroidality implies asphericity
(`TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal.isSymplecticallyAspherical`). On the area side a
sphere closes into a torus of the same area by a strip of zero area
(`TauCeti.VanishesOnTori.vanishesOnSpheres`); on the Chern side a sphere is a map of the torus whose
first Chern number is that of its class
(`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_firstChernHom`). The converse fails:
the standard symplectic torus is aspherical but not atoroidal
(`TauCeti.isSymplecticallyAspherical_torusSymplecticForm`,
`TauCeti.not_isSymplecticallyAtoroidal_torusSymplecticForm`), and cotangent bundles are atoroidal
(`TauCeti.CotangentBundle.isSymplecticallyAtoroidal_symplecticForm`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsSymplecticallyAspherical σ`: the area and the first Chern number of
  every sphere vanish.
* `TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal σ`: the area and the first Chern number of
  every torus vanish.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal.isSymplecticallyAspherical`: atoroidality
  implies asphericity.
* `TauCeti.SmoothTwoForm.IsSymplecticallyAtoroidal.torusClutchingNumber_eq_zero`: on an atoroidal
  manifold the tangent bundle has clutching number `0` on every map of the square, for every tame
  almost complex structure.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 (symplectically aspherical and
  atoroidal manifolds, `f^*[ω] = f^*(2c₁) = 0` on spheres and tori).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  the chapter on Floer homology (symplectically aspherical manifolds).
-/

public section

open Module
open scoped ContDiff Manifold Topology.Homotopy

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}

/-- A nondegenerate two-form `σ` is **symplectically aspherical** when the symplectic area and the
first Chern number of every sphere vanish: `σ` vanishes on spheres, and its first Chern number
`c₁ : π₂(M, x) → ℤ` is zero at every point `x`. -/
structure IsSymplecticallyAspherical (σ : SmoothTwoForm I M) : Prop where
  /-- The form is nondegenerate, so that its first Chern number is defined. -/
  isNondegenerate : σ.IsNondegenerate
  /-- The symplectic area of every sphere vanishes. -/
  vanishesOnSpheres : VanishesOnSpheres σ.val
  /-- The first Chern number of every sphere vanishes. -/
  firstChernHom_eq_zero (x : M) : isNondegenerate.firstChernHom x = 0

/-- A nondegenerate two-form `σ` is **symplectically atoroidal** when the symplectic area and the
first Chern number of every torus vanish: `σ` vanishes on tori, and its first Chern number is zero
on every map of the square agreeing on opposite edges. On other maps of the square the first Chern
number is `0` by definition
(`TauCeti.SmoothTwoForm.IsNondegenerate.torusChernNumber_eq_zero_of_not_periodic`), so the Chern
condition is stated for every map of the square. -/
structure IsSymplecticallyAtoroidal (σ : SmoothTwoForm I M) : Prop where
  /-- The form is nondegenerate, so that its first Chern number is defined. -/
  isNondegenerate : σ.IsNondegenerate
  /-- The symplectic area of every torus vanishes. -/
  vanishesOnTori : VanishesOnTori σ.val
  /-- The first Chern number of every torus vanishes. -/
  torusChernNumber_eq_zero (u : C(Fin 2 → unitInterval, M)) :
    isNondegenerate.torusChernNumber u = 0

namespace IsSymplecticallyAtoroidal

/-- **Atoroidality implies asphericity.** A sphere closes into a torus of the same symplectic area
(`TauCeti.VanishesOnTori.vanishesOnSpheres`), and a sphere is a map of the torus whose first Chern
number is that of its class in `π₂(M, x)`. -/
theorem isSymplecticallyAspherical (h : σ.IsSymplecticallyAtoroidal) :
    σ.IsSymplecticallyAspherical where
  isNondegenerate := h.isNondegenerate
  vanishesOnSpheres := h.vanishesOnTori.vanishesOnSpheres (σ.isSmoothForm.of_le (by simp))
  firstChernHom_eq_zero x := by
    refine AddMonoidHom.ext fun a ↦ ?_
    obtain ⟨p, hp⟩ := Quotient.exists_rep a.toMul
    rw [AddMonoidHom.zero_apply, ← ofMul_toMul a, ← hp,
      ← h.isNondegenerate.torusChernNumber_eq_firstChernHom, h.torusChernNumber_eq_zero]

variable {J : SmoothAlmostComplexStructure I M}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- On a symplectically atoroidal manifold the tangent bundle `(TM, J)` has clutching number `0` on
every map of the square, for every almost complex structure `J` tamed by `σ`, every complex model
fibre `G` and every smoothness level `n` at which `J` is regarded. This is the Chern condition
under which the Conley–Zehnder index of a loop through a cylinder to a reference loop does not
depend on the cylinder
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_of_torusClutchingNumber_eq_zero`). -/
theorem torusClutchingNumber_eq_zero (h : σ.IsSymplecticallyAtoroidal) (hJ : σ.Tames J) (n : ℕ∞)
    (u : C(Fin 2 → unitInterval, M)) :
    torusClutchingNumber G (J.toContMDiff n).toContinuousComplexStructure.Fiber u = 0 := by
  rw [← h.isNondegenerate.torusChernNumber_eq_torusClutchingNumber G hJ n u,
    h.torusChernNumber_eq_zero]

end IsSymplecticallyAtoroidal

end TauCeti.SmoothTwoForm
