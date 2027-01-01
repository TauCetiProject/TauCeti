/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.RecordEmbedding
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory

/-!
# Time-independent Floer trajectories and records of broken orbits

Let `ω` be a weakly exact two-form on a manifold `M` taming a smooth almost complex structure `J₀`,
and `H : M → ℝ` a `C²` function all of whose Floer trajectories for `J₀` are time-independent
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`). Let `φ` be the flow of a field `X`
with `J₀ X_H = ε X`, `ε > 0`. A point of `M` gives a constant loop, and the cylinder
`(s, t) ↦ φ (ε s) y` over its orbit. This file shows that these two maps embed the flow `φ`, with
its orbits between points and the function `-H`, in the translation flow on the maps of the plane,
with the Floer trajectories between loops and the action functional
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.isRecordEmbedding_orbitCylinder`). By
`Flow.IsRecordEmbedding.brokenRecordsHomeomorph`, the spaces of records of broken orbits of `φ` are
then homeomorphic to those of broken Floer trajectories. Compactness of `M` is not needed.

## Main results

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.isRecordEmbedding_orbitCylinder`: the
  constant loops and the cylinders over orbits form an embedding of flows with ends.

## References

* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {X : (x : M) → TangentSpace I x} {ε : ℝ} {φ : _root_.Flow ℝ M}

/-- **Orbits of `J₀ X_H` are Floer trajectories of `H`.** Let `ω` be weakly exact and tame `J₀`, let
all Floer trajectories of the autonomous Hamiltonian `H` for `J₀` be time-independent, and let `φ`
be the flow of a field `X` with `J₀ X_H = ε X`, for a constant `ε > 0`. Sending a point to the
constant loop, and to the cylinder over its orbit run at speed `ε`, embeds `φ`, with its orbits
between points and the function `-H`, in the translation flow on cylinders, with the Floer
trajectories between loops and the action functional. -/
theorem HasTimeIndependentFloerTrajectories.isRecordEmbedding_orbitCylinder
    (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
    (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) 2 H) (hε : 0 < ε)
    (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
    (hφ : ∀ y, IsMIntegralCurve (φ · y) X) :
    Flow.IsRecordEmbedding φ (-H) (-H) (fun p q y ↦ y ∈ φ.unstableSet p ∩ φ.stableSet q)
      (translationFlow ((1, 0) : ℝ × ℝ))
      (fun u ↦ contractibleLoopAction ω.val (fun _ ↦ H) fun t ↦ u (0, t))
      (contractibleLoopAction ω.val fun _ ↦ H)
      (fun x₀ x₁ u ↦ u ∈ floerTrajectorySpace ω (fun _ ↦ H)
        (fun _ ↦ J₀.almostComplexStructureAt) x₀ x₁)
      (fun p _ ↦ p) (φ.orbitCylinder ε) where
  isEmbedding := φ.isEmbedding_orbitCylinder ε
  end_injective _ _ h := congrFun h 0
  exists_flow_eq_iff {x x'} := by
    simp only [Flow.translationFlow_orbitCylinder]
    exact (mul_left_surjective₀ hε.ne').exists (p := fun t ↦ φ.orbitCylinder ε (φ t x) = x')
      |>.symm
  apply_eq x := by
    simp only [Flow.orbitCylinder_apply, mul_zero, Flow.map_zero_apply]
    exact hωe.contractibleLoopAction_const_autonomous x
  end_eq := hωe.contractibleLoopAction_const_autonomous
  rel {p q _} hy := (hti.image_orbitCylinder hJ hH hε hXH hφ p q).subset (mem_image_of_mem _ hy)
  exists_of_rel {x₀ x₁ u} hu := by
    have hu' := mem_floerTrajectorySpace.1 hu
    have h := hasTimeIndependentFloerTrajectories_iff.1 hti hu'
    -- The ends are constant loops, since the loops `u(s, ·)` converging to them are.
    have h₀ : (fun _ ↦ x₀ 0) = x₀ := funext fun t ↦ tendsto_nhds_unique
      (hu'.tendsto_apply_atBot 0) ((hu'.tendsto_apply_atBot t).congr fun s ↦ h s t)
    have h₁ : (fun _ ↦ x₁ 0) = x₁ := funext fun t ↦ tendsto_nhds_unique
      (hu'.tendsto_apply_atTop 0) ((hu'.tendsto_apply_atTop t).congr fun s ↦ h s t)
    rw [← h₀, ← h₁, ← hti.image_orbitCylinder hJ hH hε hXH hφ] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    exact ⟨x₀ 0, x₁ 0, y, hy, h₀, h₁, rfl⟩

end TauCeti.SmoothTwoForm
