/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealBoundary.Displacement
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Centralizers of subgroups with at least three limit points

The centralizer in the full `PGL(2, ℝ)` of a subgroup of `PSL(2, ℝ)` fixes its limit set
pointwise: commuting transformations have constant displacement along each subgroup orbit.
Three distinct limit points therefore force the centralizer to be trivial, both in `PGL(2, ℝ)`
and in `PSL(2, ℝ)`. No discreteness or torsion hypothesis is required.

## References

The selection of three points indexed by `Fin 3` follows
`LowDimensionalTopology/Geometry/GeodesicRigidity/Chapter03/ProjectiveLineAgreement.lean`
in [lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
released under Apache 2.0. Its complex Möbius centralizer criterion in
`Geometry/DiscreteGroups/Elementary/Mobius.lean` supplies a related elementary-group argument;
the proof here instead uses the native real projective action, including orientation reversal.
-/

public section

open MulAction Set UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace Subgroup

variable (Γ : Subgroup PSL(2, ℝ))

/-- The centralizer of the image of a subgroup in the full projective linear group fixes its
limit set pointwise. -/
theorem centralizer_map_toPGL_le_fixingSubgroup_limitSet :
    centralizer (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL : Set PGL(2, ℝ)) ≤
      fixingSubgroup PGL(2, ℝ) Γ.limitSet := by
  intro a ha
  rw [mem_fixingSubgroup_iff]
  intro ξ hξ
  rw [Γ.limitSet_eq_idealBoundary_orbit UpperHalfPlane.I] at hξ
  refine a.smul_eq_self_of_mem_idealBoundary_of_dist_le
    (C := dist UpperHalfPlane.I (a • UpperHalfPlane.I)) ?_ hξ
  rintro _ ⟨γ, rfl⟩
  simp only [Subgroup.smul_def]
  have hcomm := mem_centralizer_iff.1 ha _ (mem_map_of_mem
    Matrix.ProjectiveSpecialLinearGroup.toPGL γ.property)
  have hs : a • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
      (γ : PSL(2, ℝ)) • (a • UpperHalfPlane.I) := by
    rw [← UpperHalfPlane.toPGL_smul, ← mul_smul, ← hcomm, mul_smul,
      UpperHalfPlane.toPGL_smul]
  rw [hs, dist_smul]

/-- A subgroup with at least three limit points has trivial centralizer in the full `PGL(2, ℝ)`.
In particular, orientation-reversing transformations cannot centralize such a subgroup. -/
theorem centralizer_map_toPGL_eq_bot_of_three_le_encard_limitSet
    (hΓ : 3 ≤ Γ.limitSet.encard) :
    centralizer (Γ.map Matrix.ProjectiveSpecialLinearGroup.toPGL : Set PGL(2, ℝ)) = ⊥ := by
  obtain ⟨p, hp, hinj⟩ := (Set.le_encard_iff_exists_fin_injective Γ.limitSet 3).1 hΓ
  have hthree : {p 0, p 1, p 2} ⊆ Γ.limitSet := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp 0, hp 1, hp 2⟩
  apply bot_unique
  refine Γ.centralizer_map_toPGL_le_fixingSubgroup_limitSet.trans ?_
  rw [← OnePoint.fixingSubgroup_pgl_eq_bot
    (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
    (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hinj.ne (by decide : (1 : Fin 3) ≠ 2))]
  exact fixingSubgroup_antitone PGL(2, ℝ) (OnePoint ℝ) hthree

/-- A subgroup with at least three limit points has trivial centralizer in `PSL(2, ℝ)`. -/
theorem centralizer_eq_bot_of_three_le_encard_limitSet (hΓ : 3 ≤ Γ.limitSet.encard) :
    centralizer (Γ : Set PSL(2, ℝ)) = ⊥ := by
  apply (map_eq_bot_iff_of_injective _
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective).1
  apply bot_unique
  simpa only [← coe_map, Γ.centralizer_map_toPGL_eq_bot_of_three_le_encard_limitSet hΓ] using
    map_centralizer_le_centralizer_image (Γ : Set PSL(2, ℝ))
      Matrix.ProjectiveSpecialLinearGroup.toPGL

end Subgroup
