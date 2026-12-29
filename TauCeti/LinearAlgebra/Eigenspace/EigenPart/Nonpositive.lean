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

A map that commutes with an endomorphism preserves each sum of its eigenspaces.
For conjugation by a unit, products of vectors from two such sums belong to
the sum for the products of the corresponding eigenvalues.

For positive real eigenvalues, the weight is the logarithm of the eigenvalue.
Thus nonpositive weights correspond to eigenvalues in `(0, 1]`. This interval
is closed under multiplication in any ordered field. For conjugation by a unit
`s`, the corresponding subspace is closed under multiplication and stable under
conjugation by `s` and its inverse.
-/

public section

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- To bound a sum of eigenspaces from above, test each of its summands. -/
theorem eigenPart_top_le_iff {F : Module.End K V} {p : K → Prop} {U : Submodule K V} :
    F.eigenPart ⊤ p ≤ U ↔ ∀ r, p r → F.eigenspace r ≤ U := by
  rw [eigenPart_def, top_inf_eq, iSup₂_le_iff]

/-- A map that commutes with `F` preserves every sum of eigenspaces of `F`. -/
theorem _root_.Commute.eigenPart_mem_invtSubmodule {F G : Module.End K V}
    (h : Commute F G) (p : K → Prop) : F.eigenPart ⊤ p ∈ G.invtSubmodule := by
  rw [mem_invtSubmodule, eigenPart_top_le_iff]
  intro r hr x hx
  rw [Submodule.mem_comap]
  exact mem_eigenPart_of_mem_eigenspace Submodule.mem_top
    (mapsTo_genEigenspace_of_comm h r 1 hx) hr

variable [Preorder K]

/-- The sum of the eigenspaces with positive eigenvalue at most one. -/
noncomputable def nonpositiveWeightSpace (F : Module.End K V) : Submodule K V :=
  F.eigenPart ⊤ (fun r ↦ 0 < r ∧ r ≤ 1)

theorem nonpositiveWeightSpace_def (F : Module.End K V) :
    F.nonpositiveWeightSpace = F.eigenPart ⊤ (fun r ↦ 0 < r ∧ r ≤ 1) := (rfl)

/-- Every eigenspace with eigenvalue in `(0, 1]` lies in the nonpositive weight space. -/
theorem mem_nonpositiveWeightSpace_of_mem_eigenspace {F : Module.End K V} {x : V} {r : K}
    (hx : x ∈ F.eigenspace r) (h₀ : 0 < r) (h₁ : r ≤ 1) : x ∈ F.nonpositiveWeightSpace := by
  rw [nonpositiveWeightSpace_def]
  exact mem_eigenPart_of_mem_eigenspace Submodule.mem_top hx ⟨h₀, h₁⟩

/-- The nonpositive weight space of `F` is invariant under `F`. -/
theorem nonpositiveWeightSpace_mem_invtSubmodule (F : Module.End K V) :
    F.nonpositiveWeightSpace ∈ F.invtSubmodule := by
  rw [nonpositiveWeightSpace_def]
  exact (Commute.refl F).eigenPart_mem_invtSubmodule _

/-- To include the nonpositive weight space, it suffices to include each eigenspace
with eigenvalue in `(0, 1]`. -/
theorem nonpositiveWeightSpace_le_iff {F : Module.End K V} {U : Submodule K V} :
    F.nonpositiveWeightSpace ≤ U ↔ ∀ r, 0 < r ∧ r ≤ 1 → F.eigenspace r ≤ U := by
  rw [nonpositiveWeightSpace_def, eigenPart_top_le_iff]

/-- The nonpositive weight space and the expanding eigenspaces have zero intersection. -/
theorem disjoint_nonpositiveWeightSpace_eigenPart (F : Module.End K V) :
    Disjoint F.nonpositiveWeightSpace (F.eigenPart ⊤ (1 < ·)) := by
  rw [nonpositiveWeightSpace_def]
  exact F.disjoint_eigenPart ⊤ (fun _ h ↦ h.2.not_gt)

end Module.End

namespace Units

open Module.End

variable {K E : Type*} [Field K] [Ring E] [Algebra K E] {s : Eˣ}

/-- Conjugation by a unit and its inverse preserve each sum of its eigenspaces. -/
theorem mem_conjStabilizer_eigenPart (s : Eˣ) (p : K → Prop) :
    s ∈ ((conjLinear K s).eigenPart ⊤ p).conjStabilizer :=
  Submodule.mem_conjStabilizer_iff.mpr
    ⟨(Commute.refl (conjLinear K s)).eigenPart_mem_invtSubmodule p,
      ((Commute.inv_right_self s).map (conjLinear K)).eigenPart_mem_invtSubmodule p⟩

/-- If products of eigenvalues from `p` and `q` satisfy `m`, products of vectors
from the corresponding sums of eigenspaces lie in the sum for `m`. -/
theorem mul_mem_eigenPart {p q m : K → Prop} {x y : E} (h : ∀ r t, p r → q t → m (r * t))
    (hx : x ∈ (conjLinear K s).eigenPart ⊤ p) (hy : y ∈ (conjLinear K s).eigenPart ⊤ q) :
    x * y ∈ (conjLinear K s).eigenPart ⊤ m := by
  let F := conjLinear K s
  let W := F.eigenPart ⊤ m
  have hx' : F.eigenPart ⊤ p ≤ W.comap (LinearMap.mulRight K y) := by
    refine eigenPart_top_le_iff.mpr fun r hr u hu ↦ ?_
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    have hy' : F.eigenPart ⊤ q ≤ W.comap (LinearMap.mulLeft K u) := by
      refine eigenPart_top_le_iff.mpr fun t ht v hv ↦ ?_
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      refine mem_eigenPart_of_mem_eigenspace Submodule.mem_top ?_ (h r t hr ht)
      have hm : F (u * v) = F u * F v := by simp only [F, conjLinear_eq_smul, smul_mul']
      rw [mem_eigenspace_iff, hm, mem_eigenspace_iff.mp hu, mem_eigenspace_iff.mp hv,
        smul_mul_assoc, mul_smul_comm, mul_smul]
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply] using hy' hy
  simpa only [Submodule.mem_comap, LinearMap.mulRight_apply] using hx' hx

/-- Under conjugation, products of vectors of nonpositive weight have nonpositive weight. -/
theorem mul_mem_nonpositiveWeightSpace [PartialOrder K] [IsStrictOrderedRing K] {x y : E}
    (hx : x ∈ (conjLinear K s).nonpositiveWeightSpace)
    (hy : y ∈ (conjLinear K s).nonpositiveWeightSpace) :
    x * y ∈ (conjLinear K s).nonpositiveWeightSpace :=
  mul_mem_eigenPart (fun _ _ hr ht ↦
    ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2⟩) hx hy

variable (K) in
/-- Conjugation by `s` preserves its nonpositive weight space in both directions. -/
theorem mem_conjStabilizer_nonpositiveWeightSpace [Preorder K] (s : Eˣ) :
    s ∈ Submodule.conjStabilizer (conjLinear K s).nonpositiveWeightSpace :=
  mem_conjStabilizer_eigenPart s (fun r : K ↦ 0 < r ∧ r ≤ 1)

end Units
