/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.FreeLoop.PathClass
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace

/-!
# The path classes of Floer trajectories between contractible orbits

Let `H` be a one-periodic Hamiltonian on a symplectic manifold `(M, ω)` and `J` a one-periodic
family of almost complex structures. Every point of the moduli space
`TauCeti.SmoothTwoForm.FloerModuliSpace` of trajectories between contractible one-periodic orbits
is a point of the free-loop moduli space
(`TauCeti.SmoothTwoForm.FloerModuliSpace.toFreeLoopFloerModuliSpace`), and so has a path class in
the free loop space `𝓛M = C(AddCircle 1, M)` (`TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`),
the class `TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace.pathClass` of its path of loops.

A local system `L` on `𝓛M` can be transported along these classes. With weights on the moduli
spaces, this gives the Floer complex with coefficients in `L`, the complex
`TauCeti.LocalCoefficientSystem.twistedComplex` of the orbits at their points of `𝓛M`, with the
moduli spaces as connecting objects.

## Main definitions

* `TauCeti.SmoothTwoForm.FloerModuliSpace.toFreeLoopFloerModuliSpace`: the moduli space of
  trajectories between contractible orbits, in the free-loop moduli space.
* `TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`: the path class of a point of the moduli
  space.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §3.3.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
-/

public section

open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : C(ℝ × ℝ, M)}

/-! ### Trajectories between contractible orbits -/

section Contractible

variable {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

/-- A Floer trajectory from `x` to `y` is a Floer trajectory between their points
`TauCeti.orbitCircleLoop` of the free loop space. -/
theorem IsFloerTrajectory.isFreeLoopFloerTrajectory_orbitCircleLoop
    (hu : IsFloerTrajectory ω H J x y u) :
    IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ orbitCircleLoop x t)
      (fun t : ℝ ↦ orbitCircleLoop y t) u := by
  simpa only [orbitCircleLoop_coe] using hu.toIsFreeLoopFloerTrajectory

/-- A point of the moduli space of Floer trajectories between the contractible orbits `x` and `y`
is a point of the moduli space of Floer trajectories between their points
`TauCeti.orbitCircleLoop` of the free loop space: both are classes of the same trajectories under
translation. -/
noncomputable def FloerModuliSpace.toFreeLoopFloerModuliSpace :
    FloerModuliSpace ω H J x y →
      FreeLoopFloerModuliSpace ω H J (fun t : ℝ ↦ orbitCircleLoop x t)
        (fun t : ℝ ↦ orbitCircleLoop y t) :=
  Quotient.map
    (fun u ↦ ⟨u.val, mem_freeLoopFloerTrajectorySpace.2
      (mem_floerTrajectorySpace.1 u.property).isFreeLoopFloerTrajectory_orbitCircleLoop⟩)
    -- Both orbit relations relate two trajectories when one is a translate of the other.
    fun _ _ h ↦ Quotient.exact
      (FreeLoopFloerModuliSpace.mk_eq_mk_iff.2 (FloerModuliSpace.mk_eq_mk_iff.1 (Quotient.sound h)))

/-- The point of the free-loop moduli space of the class of a Floer trajectory is its class. -/
@[simp]
theorem FloerModuliSpace.toFreeLoopFloerModuliSpace_mk (u : floerTrajectorySpace ω H J x y) :
    FloerModuliSpace.toFreeLoopFloerModuliSpace (Quotient.mk _ u : FloerModuliSpace ω H J x y) =
      Quotient.mk _ ⟨u.val, mem_freeLoopFloerTrajectorySpace.2
        (mem_floerTrajectorySpace.1 u.property).isFreeLoopFloerTrajectory_orbitCircleLoop⟩ :=
  (rfl)

/-- **The path class of a point of the moduli space** of Floer trajectories between contractible
orbits: the homotopy class, relative to the ends, of the path from `x` to `y` in the free loop space
traced by any representative, that is the path class of the point of the free-loop moduli space. -/
noncomputable def FloerModuliSpace.pathClass (q : FloerModuliSpace ω H J x y) :
    Path.Homotopic.Quotient (orbitCircleLoop x) (orbitCircleLoop y) :=
  q.toFreeLoopFloerModuliSpace.pathClass

/-- The path class of a point of the moduli space is the path class of its point of the free-loop
moduli space. -/
theorem FloerModuliSpace.pathClass_def (q : FloerModuliSpace ω H J x y) :
    q.pathClass = q.toFreeLoopFloerModuliSpace.pathClass :=
  (rfl)

/-- The path class of the class of a Floer trajectory is the class of its path of loops. -/
@[simp]
theorem FloerModuliSpace.pathClass_mk (u : floerTrajectorySpace ω H J x y) :
    FloerModuliSpace.pathClass (Quotient.mk _ u : FloerModuliSpace ω H J x y) =
      .mk (IsFloerTrajectory.isFreeLoopFloerTrajectory_orbitCircleLoop
        (mem_floerTrajectorySpace.1 u.property)).loopPath := by
  rw [FloerModuliSpace.pathClass, FloerModuliSpace.toFreeLoopFloerModuliSpace_mk,
    FreeLoopFloerModuliSpace.pathClass_mk]

end Contractible

end TauCeti.SmoothTwoForm
