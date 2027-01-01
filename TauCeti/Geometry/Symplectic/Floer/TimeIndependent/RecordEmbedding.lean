/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.RecordEmbedding
public import TauCeti.Dynamics.Flow.BrokenOrbit.Space
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification
import TauCeti.Topology.Homeomorph.SetCongr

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
`Flow.IsRecordEmbedding.brokenRecordsHomeomorph`, the spaces of broken orbits of `φ` are then
homeomorphic to the compactified moduli spaces of Floer trajectories
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenOrbitSpaceHomeomorph`).
Compactness of `M` is not needed, and neither are conditions on the critical points of `H`: if
`J₀ X_H` has a flow, one can take `X = J₀ X_H` and `ε = 1`.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenOrbitSpaceHomeomorph`: the
  homeomorphism from the spaces of broken orbits to the compactified Floer moduli spaces. It matches
  the boundaries (`brokenOrbitSpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff`) and the
  composition maps (`brokenOrbitSpaceHomeomorph_brokenOrbitSpaceComp`).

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
      (fun p _ ↦ p) (φ.timeChange ε).orbitCylinder where
  isEmbedding := (φ.timeChange ε).isEmbedding_orbitCylinder
  end_injective _ _ h := congrFun h 0
  exists_flow_eq_iff {x x'} := by
    simp only [Flow.translationFlow_orbitCylinder, Flow.timeChange_apply]
    exact (mul_left_surjective₀ hε.ne').exists
      (p := fun t ↦ (φ.timeChange ε).orbitCylinder (φ t x) = x') |>.symm
  apply_eq x := by
    simp only [Flow.orbitCylinder_apply, Flow.map_zero_apply]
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

/-! ### The homeomorphism of the spaces of broken orbits -/

namespace HasTimeIndependentFloerTrajectories

variable {ι : Type*} {c : ι → ℝ}
  (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val) (hH : ContMDiff I 𝓘(ℝ) 2 H) (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hφ : ∀ y, IsMIntegralCurve (φ · y) X) {p q r : M} {x₀ x₁ x₂ : ℝ → M}

variable (c) in
/-- **The compactified Floer moduli spaces are the spaces of broken orbits.** Let all Floer
trajectories of the autonomous Hamiltonian `H` for `J₀` be time-independent, and let `φ` be the flow
of a field `X` with `J₀ X_H = ε X`, `ε > 0`. The space of broken orbits of `φ` from `p` to `q`,
recorded on levels of `-H`, is homeomorphic to the compactified moduli space of Floer trajectories
of `H` from the constant loop at `p` to the constant loop at `q`. The record `w` of a broken orbit
corresponds to the family of the cylinders over the orbits of the points `w i`, run at speed `ε`. -/
noncomputable def brokenOrbitSpaceHomeomorph (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁) :
    Flow.brokenOrbitSpace φ (-H) c p q ≃ₜ floerBrokenTrajectorySpace ω (fun _ ↦ H)
      (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁ :=
  (Homeomorph.setCongr (Set.ext fun _ ↦
    Flow.mem_brokenOrbitSpace.trans Flow.mem_brokenRecords.symm)).trans <|
  ((hti.isRecordEmbedding_orbitCylinder hJ hωe hH hε hXH hφ).brokenRecordsHomeomorph c hp hq).trans
  (Homeomorph.setCongr (Set.ext fun _ ↦ Flow.mem_brokenRecords.trans
    mem_floerBrokenTrajectorySpace.symm))

/-- The record of the image of a broken orbit is the image of its record. -/
theorem coe_brokenOrbitSpaceHomeomorph_eq_mapRecord (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : Flow.brokenOrbitSpace φ (-H) c p q) :
    (hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq w).val =
      (hti.isRecordEmbedding_orbitCylinder hJ hωe hH hε hXH hφ).mapRecord hp hq w.val := by
  rw [brokenOrbitSpaceHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply, Homeomorph.setCongr_apply]
  exact Flow.IsRecordEmbedding.coe_brokenRecordsHomeomorph_apply _ hp hq _

/-- On the level `i`, the Floer trajectory of the record `w` is the cylinder over the orbit of
`w i`. -/
@[simp]
theorem brokenOrbitSpaceHomeomorph_apply (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁)
    (w : Flow.brokenOrbitSpace φ (-H) c p q) (i : floerLevels ω (fun _ ↦ H) c x₀ x₁) (z : ℝ × ℝ) :
    (hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq w).val i z =
      φ (ε * z.1) (w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).subset i.property⟩) := by
  rw [coe_brokenOrbitSpaceHomeomorph_eq_mapRecord, Flow.IsRecordEmbedding.mapRecord_apply,
    Flow.orbitCylinder_apply, Flow.timeChange_apply]

/-- On the level `i`, the broken orbit of a record `w` of Floer trajectories is the value of `w i`
at the origin. -/
@[simp]
theorem brokenOrbitSpaceHomeomorph_symm_apply (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁)
    (w : floerBrokenTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁)
    (i : c ⁻¹' Ioo ((-H) q) ((-H) p)) :
    ((hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq).symm w).val i =
      w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).superset i.property⟩ (0, 0) := by
  obtain ⟨w, rfl⟩ := (hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq).surjective w
  rw [Homeomorph.symm_apply_apply, brokenOrbitSpaceHomeomorph_apply, mul_zero,
    Flow.map_zero_apply]

/-- **The homeomorphism matches the boundaries**: a Floer trajectory is unbroken exactly when the
corresponding broken orbit is. -/
theorem brokenOrbitSpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff
    (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁) {w : Flow.brokenOrbitSpace φ (-H) c p q} :
    hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq w ∈
        floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c
          x₀ x₁ ↔
      w ∈ Flow.brokenOrbitSpaceBoundary φ (-H) c p q := by
  rw [mem_floerBrokenTrajectorySpaceBoundary, Flow.mem_brokenOrbitSpaceBoundary, not_iff_not,
    coe_brokenOrbitSpaceHomeomorph_eq_mapRecord]
  refine (mem_floerTrajectoryRecords.trans ?_).trans
    (((hti.isRecordEmbedding_orbitCylinder hJ hωe hH hε hXH hφ).mapRecord_mem_unbrokenRecords_iff
      hp hq (w := w.val)).trans ?_)
  · rw [Flow.mem_unbrokenRecords]
  · exact Flow.mem_unbrokenRecords.trans Flow.mem_orbitRecords.symm

/-- **The homeomorphisms commute with the composition maps**: the Floer trajectory of a composite at
a point `r` is the composite, at the constant loop at `r`, of the Floer trajectories of its
factors. -/
theorem brokenOrbitSpaceHomeomorph_brokenOrbitSpaceComp (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (hr : (fun _ ↦ r) = x₂) (hc : ∀ i, c i ≠ (-H) r)
    (hlt : (-H) r ∈ Ioo ((-H) q) ((-H) p))
    (u : Flow.brokenOrbitSpace φ (-H) c p r) (v : Flow.brokenOrbitSpace φ (-H) c r q) :
    hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hq
        (Flow.brokenOrbitSpaceComp φ (-H) hc hlt (u, v)) =
      floerBrokenTrajectorySpaceComp ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt)
        (fun i ↦ by rw [← hr, hωe.contractibleLoopAction_const_autonomous]; exact hc i)
        (by rw [hωe.Ioo_contractibleLoopAction_eq_of_const_eq hp hq, ← hr,
          hωe.contractibleLoopAction_const_autonomous]; exact hlt)
        (hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hp hr u,
          hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hφ hr hq v) :=
  Subtype.ext <| by
    rw [coe_brokenOrbitSpaceHomeomorph_eq_mapRecord, Flow.coe_brokenOrbitSpaceComp_apply,
      coe_floerBrokenTrajectorySpaceComp_apply, coe_brokenOrbitSpaceHomeomorph_eq_mapRecord,
      coe_brokenOrbitSpaceHomeomorph_eq_mapRecord,
      Flow.IsRecordEmbedding.mapRecord_concatLevelRecords _ hp hq hr]

end HasTimeIndependentFloerTrajectories

end TauCeti.SmoothTwoForm
