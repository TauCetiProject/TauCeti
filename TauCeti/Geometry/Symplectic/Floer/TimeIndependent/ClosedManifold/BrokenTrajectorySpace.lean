/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.RecordEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The compactified Floer moduli spaces of a small autonomous Hamiltonian

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a smooth function such that every Floer trajectory `u(s, t)` of the
autonomous Hamiltonian `H` for `J₀` is independent of `t`
(`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`). This holds for the small positive
multiples of a fixed smooth function
(`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul`).

The contractible one-periodic orbits of `H` are then the constant loops at its critical points
(`orbitEquivCriticalPoints`), with action `-H`, and the Floer trajectories are the maps
`(s, t) ↦ γ(s)` for the connecting orbits `γ` of `J₀ X_H`. So let `X` be a pseudo-gradient adapted
to the function `-H`, with `J₀ X_H = ε X` for a constant `ε > 0`. This file shows that the
compactified moduli space of Floer trajectories of `H` between two orbits is homeomorphic to the
space of broken trajectories of `X` between the corresponding critical points, both recorded on the
same levels (`brokenTrajectorySpaceHomeomorph`): a family `w` of points on the levels corresponds to
the family of the cylinders `(s, t) ↦ φ (ε s) (w i)`, for the flow `φ` of `X`. The homeomorphisms
match the boundaries, and the composition maps
(`brokenTrajectorySpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff`,
`brokenTrajectorySpaceHomeomorph_morseBrokenTrajectorySpaceComp`). These declarations are in the
namespace `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories`.

This is the case of the flow of an adapted field in the homeomorphism
`TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenOrbitSpaceHomeomorph`, which holds
for the flow of any field `X` with `J₀ X_H = ε X`, `ε > 0`, in particular for `X = J₀ X_H`, and so
without any condition on the critical points of `H`. That `X` is adapted is used here only to speak
of the trajectory spaces of Morse theory and of their chain systems. It is a condition on `H`, and
not only on `J₀` and `ε`: the linear part of an adapted field at a critical point `p` has the
eigenvalues `±1`, so `J₀ X_H = ε X` forces the Hessian of `H` at `p` to have determinant `±ε²ⁿ` in a
symplectic basis, where `2n` is the dimension of `M`. In particular the absolute value of this
determinant is the same at all critical points. A generic Morse function does not satisfy this, and
neither do its multiples.

For the spaces of unbroken trajectories, see
`TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.TrajectorySpace`. The
homeomorphism needs `H` only of class `C²`; smoothness is assumed for the statements on orbits and
composition maps.

## Main definitions

* `TauCeti.SmoothTwoForm.HasTimeIndependentFloerTrajectories.brokenTrajectorySpaceHomeomorph`: the
  homeomorphism from the Morse to the Floer trajectory spaces.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
* J.-F. Barraud and O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on compactified moduli spaces and their composition maps.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {ι : Type*} {c : ι → ℝ}

namespace HasTimeIndependentFloerTrajectories

variable (hti : ω.HasTimeIndependentFloerTrajectories H J₀) (hJ : ω.Tames J₀)
  (hωe : IsWeaklyExact ω.val) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 H)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ε : ℝ} (hε : 0 < ε)
  (hXH : ∀ x, J₀ x (ω.hamiltonianVectorField H x) = ε • X x)
  (hX : IsAdaptedPseudoGradient (-H) X)
  {p q : M} {x₀ x₁ : ℝ → M}

variable (c) in
/-- **The compactified Floer moduli spaces are the spaces of broken Morse trajectories.** Let all
Floer trajectories of the autonomous Hamiltonian `H` for `J₀` be time-independent, and let `X` be a
pseudo-gradient adapted to `-H` with `J₀ X_H = ε X`, `ε > 0`. The space of broken trajectories of
`X` from `p` to `q` is homeomorphic to the compactified moduli space of Floer trajectories of `H`
from the constant loop at `p` to the constant loop at `q`. The record `w` of a broken trajectory
corresponds to the family of the cylinders over the orbits of the points `w i`, run at speed
`ε`.

This is `brokenOrbitSpaceHomeomorph` for the flow of `X`. That homeomorphism does not need `X` to be
adapted, which restricts `H`: see the introduction of this file. -/
noncomputable def brokenTrajectorySpaceHomeomorph (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) :
    hX.morseBrokenTrajectorySpace c p q ≃ₜ floerBrokenTrajectorySpace ω (fun _ ↦ H)
      (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁ :=
  (Homeomorph.setCongr (hX.morseBrokenTrajectorySpace_eq_brokenOrbitSpace c p q)).trans
    (hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hX.isMIntegralCurve_flow hp hq)

/-- The image of a broken trajectory of `X` is its image as a broken orbit of the flow of `X`. -/
private theorem brokenTrajectorySpaceHomeomorph_eq (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : hX.morseBrokenTrajectorySpace c p q) :
    hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w =
      hti.brokenOrbitSpaceHomeomorph c hJ hωe hH hε hXH hX.isMIntegralCurve_flow hp hq
        ⟨w.val, (hX.morseBrokenTrajectorySpace_eq_brokenOrbitSpace c p q).subset w.property⟩ := by
  rw [brokenTrajectorySpaceHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply]

/-- On the level `i`, the Floer trajectory of the record `w` is the cylinder over the orbit of
`w i`. -/
@[simp]
theorem brokenTrajectorySpaceHomeomorph_apply (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : hX.morseBrokenTrajectorySpace c p q)
    (i : floerLevels ω (fun _ ↦ H) c x₀ x₁) (z : ℝ × ℝ) :
    (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w).val i z =
      hX.flow (ε * z.1) (w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).subset i.property⟩) := by
  rw [brokenTrajectorySpaceHomeomorph_eq, brokenOrbitSpaceHomeomorph_apply]

/-- On the level `i`, the broken trajectory of a record `w` of Floer trajectories is the value of
`w i` at the origin. -/
@[simp]
theorem brokenTrajectorySpaceHomeomorph_symm_apply (hp : (fun _ ↦ p) = x₀)
    (hq : (fun _ ↦ q) = x₁) (w : floerBrokenTrajectorySpace ω (fun _ ↦ H)
      (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁) (i : c ⁻¹' Ioo ((-H) q) ((-H) p)) :
    ((hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq).symm w).val i =
      w.val ⟨i, (floerLevels_eq_of_const_eq hωe hp hq).superset i.property⟩ (0, 0) := by
  obtain ⟨w, rfl⟩ := (hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq).surjective w
  rw [Homeomorph.symm_apply_apply, brokenTrajectorySpaceHomeomorph_apply, mul_zero,
    Flow.map_zero_apply]

/-- **The homeomorphism matches the boundaries**: a Floer trajectory is unbroken exactly when the
corresponding broken trajectory of `X` is. -/
theorem brokenTrajectorySpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff
    (hp : (fun _ ↦ p) = x₀) (hq : (fun _ ↦ q) = x₁) {w : hX.morseBrokenTrajectorySpace c p q} :
    hti.brokenTrajectorySpaceHomeomorph c hJ hωe hH hε hXH hX hp hq w ∈
        floerBrokenTrajectorySpaceBoundary ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c
          x₀ x₁ ↔
      w ∈ hX.morseBrokenTrajectorySpaceBoundary c p q := by
  rw [brokenTrajectorySpaceHomeomorph_eq,
    brokenOrbitSpaceHomeomorph_mem_floerBrokenTrajectorySpaceBoundary_iff,
    Flow.mem_brokenOrbitSpaceBoundary,
    IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpaceBoundary,
    IsAdaptedPseudoGradient.mem_orbitRecords_flow_iff,
    and_iff_right (IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpace.1 w.property).1]

/-- **The homeomorphisms commute with the composition maps**: the Floer trajectory of a composite at
a critical point `q` is the composite, at the constant loop at `q`, of the Floer trajectories of its
factors. -/
theorem brokenTrajectorySpaceHomeomorph_morseBrokenTrajectorySpaceComp
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hc : ∀ i (p : criticalPoints 𝓘(ℝ, E) (-H)), c i ≠ (-H) p)
    {p q r : criticalPoints 𝓘(ℝ, E) (-H)}
    {x y z : contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1}
    (hp : (fun _ ↦ (p : M)) = x.val) (hq : (fun _ ↦ (q : M)) = y.val)
    (hr : (fun _ ↦ (r : M)) = z.val) (u : hX.morseBrokenTrajectorySpace c p q)
    (v : hX.morseBrokenTrajectorySpace c q r) :
    hti.brokenTrajectorySpaceHomeomorph c hJ hωe (hH.of_le (by simp)) hε hXH hX hp hr
        (hX.morseBrokenTrajectorySpaceComp hc p q r (u, v)) =
      hJ.autonomousBrokenTrajectorySpaceComp hωe hH
        (hti.ne_contractibleLoopAction hJ.isNondegenerate hH hωe hc) x y z
        (hti.brokenTrajectorySpaceHomeomorph c hJ hωe (hH.of_le (by simp)) hε hXH hX hp hq u,
          hti.brokenTrajectorySpaceHomeomorph c hJ hωe (hH.of_le (by simp)) hε hXH hX hq hr v) :=
  Subtype.ext <| by
    rw [brokenTrajectorySpaceHomeomorph_eq, coe_brokenOrbitSpaceHomeomorph_eq_mapRecord,
      IsAdaptedPseudoGradient.coe_morseBrokenTrajectorySpaceComp_apply,
      Flow.IsRecordEmbedding.mapRecord_concatLevelRecords _ hp hr hq]
    refine .trans ?_ (coe_floerBrokenTrajectorySpaceOrbitComp_apply ..).symm
    rw [brokenTrajectorySpaceHomeomorph_eq, brokenTrajectorySpaceHomeomorph_eq,
      coe_brokenOrbitSpaceHomeomorph_eq_mapRecord, coe_brokenOrbitSpaceHomeomorph_eq_mapRecord]

end HasTimeIndependentFloerTrajectories

end TauCeti.SmoothTwoForm
