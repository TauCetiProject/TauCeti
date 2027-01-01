/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Path.Extend.Real
import TauCeti.Topology.Instances.AddCircle.Coe.Convergence
import TauCeti.Topology.Path.Extend.Homotopic

/-!
# The path classes of Floer trajectories in the free loop space

Let `H` be a one-periodic Hamiltonian on a symplectic manifold `(M, ω)` and `J` a one-periodic
family of almost complex structures. A Floer trajectory `u` from the loop `a` to the loop `b` is a
curve `s ↦ u(s, ·)` of loops with limits `a` and `b`, so it traces a path from `a` to `b` in the
free loop space `𝓛M = C(AddCircle 1, M)`. The loops need not be contractible.

* **Path classes.** Translating `u` in `s` does not change the homotopy class of its path, so every
  point of the moduli space `TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace` has a path class
  (`TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace.pathClass`). Every point of the moduli space
  `TauCeti.SmoothTwoForm.FloerModuliSpace` of trajectories between contractible one-periodic orbits
  is a point of the free-loop moduli space
  (`TauCeti.SmoothTwoForm.FloerModuliSpace.toFreeLoopFloerModuliSpace`), and so has a path class
  (`TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`).

A local system `L` on `𝓛M` can be transported along these classes. With weights on the moduli
spaces, this gives the Floer complex with coefficients in `L`, the complex
`TauCeti.LocalCoefficientSystem.twistedComplex` of the orbits at their points of `𝓛M`, with the
moduli spaces as connecting objects.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFreeLoopFloerTrajectory.loopPath`: the path of loops traced by a Floer
  trajectory.
* `TauCeti.SmoothTwoForm.FreeLoopFloerModuliSpace.pathClass`,
  `TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`: its homotopy class, on the moduli spaces.
* `TauCeti.SmoothTwoForm.FloerModuliSpace.toFreeLoopFloerModuliSpace`: the moduli space of
  trajectories between contractible orbits, in the free-loop moduli space.

## Main results

* `TauCeti.SmoothTwoForm.IsFreeLoopFloerTrajectory.homotopic_loopPath_of_translationFlow_eq`:
  translates trace homotopic paths.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §3.3.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
-/

public section

open Filter Function Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : C(ℝ × ℝ, M)}

/-! ### Trajectories between free loops -/

section FreeLoop

variable {a b : C(AddCircle (1 : ℝ), M)}

namespace IsFreeLoopFloerTrajectory

/-- The loops of a Floer trajectory from `a` converge to `a` in the free loop space as
`s → -∞`. -/
theorem tendsto_liftCurry_atBot
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u) :
    Tendsto (AddCircle.liftCurry u u.continuous hu.apply_add_one) atBot (𝓝 a) :=
  AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ by simpa using hu.tendsto_atBot t

/-- The loops of a Floer trajectory to `b` converge to `b` in the free loop space as `s → ∞`. -/
theorem tendsto_liftCurry_atTop
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u) :
    Tendsto (AddCircle.liftCurry u u.continuous hu.apply_add_one) atTop (𝓝 b) :=
  AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ by simpa using hu.tendsto_atTop t

/-- **The path of loops of a Floer trajectory.** A Floer trajectory `u` from `a` to `b` traces the
path `s ↦ u(s, ·)` from `a` to `b` in the free loop space, completed by its limits at `±∞`. -/
noncomputable def loopPath
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u) : Path a b :=
  .ofTendstoAtBotAtTop (AddCircle.liftCurry u u.continuous hu.apply_add_one).continuous
    hu.tendsto_liftCurry_atBot hu.tendsto_liftCurry_atTop

/-- The path of loops of a Floer trajectory is the path traced by its curve of loops. -/
theorem loopPath_def
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u) :
    hu.loopPath =
      .ofTendstoAtBotAtTop (AddCircle.liftCurry u u.continuous hu.apply_add_one).continuous
        hu.tendsto_liftCurry_atBot hu.tendsto_liftCurry_atTop :=
  (rfl)

/-- The path of loops of `u` passes through the loop `u(s, ·)` at the sigmoid of `s`. -/
@[simp]
theorem loopPath_apply_sigmoid
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u) (s : ℝ) :
    hu.loopPath (unitInterval.sigmoid s) =
      AddCircle.liftCurry u u.continuous hu.apply_add_one s :=
  Path.ofTendstoAtBotAtTop_apply_sigmoid ..

/-- **Translates trace homotopic paths** in the free loop space. -/
theorem homotopic_loopPath_of_translationFlow_eq {v : C(ℝ × ℝ, M)}
    (hu : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) u)
    (hv : IsFreeLoopFloerTrajectory ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) v) {c : ℝ}
    (h : translationFlow ((1, 0) : ℝ × ℝ) c u = v) : hu.loopPath.Homotopic hv.loopPath :=
  Path.homotopic_ofTendstoAtBotAtTop_comp_add_right c _ _ _ _ _ _ fun s ↦
    AddCircle.continuousMap_ext_coe fun t ↦ by simp [← h]

end IsFreeLoopFloerTrajectory

/-- **The path class of a point of the moduli space**: the homotopy class, relative to the ends, of
the path from `a` to `b` in the free loop space traced by any representative. -/
noncomputable def FreeLoopFloerModuliSpace.pathClass
    (q : FreeLoopFloerModuliSpace ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t)) :
    Path.Homotopic.Quotient a b :=
  Quotient.lift (fun u : freeLoopFloerTrajectorySpace ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t) ↦
      Path.Homotopic.Quotient.mk (mem_freeLoopFloerTrajectorySpace.1 u.property).loopPath)
    (fun u v h ↦ by
      obtain ⟨c, hc⟩ := FreeLoopFloerModuliSpace.mk_eq_mk_iff.1 (Quotient.sound h)
      exact (Path.Homotopic.Quotient.eq.2
        (IsFreeLoopFloerTrajectory.homotopic_loopPath_of_translationFlow_eq _ _ hc)).symm) q

/-- The path class of the class of a Floer trajectory is the class of its path of loops. -/
@[simp]
theorem FreeLoopFloerModuliSpace.pathClass_mk
    (u : freeLoopFloerTrajectorySpace ω H J (fun t : ℝ ↦ a t) (fun t : ℝ ↦ b t)) :
    FreeLoopFloerModuliSpace.pathClass
        (Quotient.mk _ u : FreeLoopFloerModuliSpace ω H J (fun t : ℝ ↦ a t) fun t : ℝ ↦ b t) =
      .mk (mem_freeLoopFloerTrajectorySpace.1 u.property).loopPath :=
  (rfl)

end FreeLoop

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
