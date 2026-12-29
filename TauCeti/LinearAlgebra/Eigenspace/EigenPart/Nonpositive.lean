/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
public import TauCeti.Algebra.Group.Units.Conjugation

/-!
# Nonpositive weights of an endomorphism

For positive real eigenvalues, the weight is the logarithm of the eigenvalue.
Thus nonpositive weights correspond to eigenvalues in `(0, 1]`. This interval
is closed under multiplication in any ordered field. For conjugation by a unit
`s`, the corresponding subspace is closed under multiplication and stable under
conjugation by `s` and its inverse.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- The sum of the eigenspaces with positive eigenvalue at most one. -/
noncomputable def nonpositiveWeightSpace (F : Module.End K V) : Submodule K V :=
  F.eigenPart ⊤ (fun r ↦ 0 < r ∧ r ≤ 1)

theorem nonpositiveWeightSpace_def (F : Module.End K V) :
    F.nonpositiveWeightSpace = F.eigenPart ⊤ (fun r ↦ 0 < r ∧ r ≤ 1) := (rfl)

/-- To include the nonpositive weight space, it suffices to include each eigenspace
with eigenvalue in `(0, 1]`. -/
theorem nonpositiveWeightSpace_le_iff {F : Module.End K V} {U : Submodule K V} :
    F.nonpositiveWeightSpace ≤ U ↔ ∀ r, 0 < r ∧ r ≤ 1 → F.eigenspace r ≤ U := by
  rw [nonpositiveWeightSpace_def, eigenPart_def, top_inf_eq, iSup₂_le_iff]

/-- The nonpositive weight space and the expanding eigenspaces have zero intersection. -/
theorem disjoint_nonpositiveWeightSpace_eigenPart (F : Module.End K V) :
    Disjoint F.nonpositiveWeightSpace (F.eigenPart ⊤ (1 < ·)) := by
  rw [nonpositiveWeightSpace_def]
  exact F.disjoint_eigenPart ⊤ (fun _ h ↦ h.2.not_gt)

end Module.End

namespace Units

open Module.End

variable {K E : Type*} [Field K] [LinearOrder K] [Ring E] [Algebra K E] {s : Eˣ}

/-- Under conjugation, products of vectors of nonpositive weight have nonpositive weight. -/
theorem mul_mem_nonpositiveWeightSpace [IsStrictOrderedRing K] {x y : E}
    (hx : x ∈ (conjLinear K s).nonpositiveWeightSpace)
    (hy : y ∈ (conjLinear K s).nonpositiveWeightSpace) :
    x * y ∈ (conjLinear K s).nonpositiveWeightSpace := by
  let F := conjLinear K s
  let W := F.nonpositiveWeightSpace
  have h : W ≤ W.comap (LinearMap.mulRight K y) := by
    refine nonpositiveWeightSpace_le_iff.mpr fun r hr u hu ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have h' : W ≤ W.comap (LinearMap.mulLeft K u) := by
      refine nonpositiveWeightSpace_le_iff.mpr fun t ht v hv ↦ ?_
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      unfold W
      rw [nonpositiveWeightSpace_def]
      refine mem_eigenPart_of_mem_eigenspace Submodule.mem_top (r := r * t) ?_
        ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2⟩
      have hm : F (u * v) = F u * F v := by simp only [F, conjLinear_eq_smul, smul_mul']
      rw [mem_eigenspace_iff, hm, mem_eigenspace_iff.mp hu, mem_eigenspace_iff.mp hv,
        smul_mul_assoc, mul_smul_comm, mul_smul]
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply] using h' hy
  simpa only [Submodule.mem_comap, LinearMap.mulRight_apply] using h hx

variable (K) in
/-- Conjugation by `s` preserves its nonpositive weight space in both directions. -/
theorem mem_conjStabilizer_nonpositiveWeightSpace (s : Eˣ) :
    s ∈ Submodule.conjStabilizer (conjLinear K s).nonpositiveWeightSpace := by
  rw [Submodule.mem_conjStabilizer_iff]
  constructor
  · rw [nonpositiveWeightSpace_def]
    exact eigenPart_mem_invtSubmodule (D := ⊤) (fun _ _ ↦ trivial) _
  let F := conjLinear K s
  let W := F.nonpositiveWeightSpace
  have h : W ≤ W.comap (conjLinear K s⁻¹) := by
    refine nonpositiveWeightSpace_le_iff.mpr fun r hr x hx ↦ ?_
    rw [Submodule.mem_comap]
    unfold W
    rw [nonpositiveWeightSpace_def]
    refine mem_eigenPart_of_mem_eigenspace Submodule.mem_top ?_ hr
    have he : F * conjLinear K s⁻¹ = conjLinear K s⁻¹ * F := by
      simp only [F, ← map_mul, inv_mul_cancel, mul_inv_cancel]
    rw [mem_eigenspace_iff, ← mul_apply_eq_comp, he, mul_apply_eq_comp,
      mem_eigenspace_iff.mp hx, map_smul]
  exact fun _ hx ↦ h hx

end Units
