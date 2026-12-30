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

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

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
  exact eigenPart_mem_invtSubmodule (fun _ _ ↦ Submodule.mem_top) _

/-- To include the nonpositive weight space, it suffices to include each eigenspace
with eigenvalue in `(0, 1]`. -/
theorem nonpositiveWeightSpace_le_iff {F : Module.End K V} {U : Submodule K V} :
    F.nonpositiveWeightSpace ≤ U ↔ ∀ r, 0 < r ∧ r ≤ 1 → F.eigenspace r ≤ U := by
  rw [nonpositiveWeightSpace_def, eigenPart_top_le_iff]

end Module.End

namespace Units

open Module.End

variable {K E : Type*} [Field K] [Ring E] [Algebra K E] {s : Eˣ}

/-- Conjugation by a unit and its inverse preserve each sum of its eigenspaces. -/
theorem mem_conjStabilizer_eigenPart (s : Eˣ) (p : K → Prop) :
    s ∈ ((conjLinear K s).eigenPart ⊤ p).conjStabilizer :=
  Submodule.mem_conjStabilizer_iff.mpr
    ⟨(conjLinear K s).mem_invtSubmodule_iff_forall_mem_of_mem.mp
      (eigenPart_mem_invtSubmodule (fun _ _ ↦ Submodule.mem_top) p),
      (conjLinear K s⁻¹).mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (((Commute.inv_right_self s).map (conjLinear K)).eigenPart_mem_invtSubmodule
          (invtSubmodule.top_mem _) p)⟩

/-- Under conjugation, products of vectors of nonpositive weight have nonpositive weight. -/
theorem mul_mem_nonpositiveWeightSpace [PartialOrder K] [IsStrictOrderedRing K] {x y : E}
    (hx : x ∈ (conjLinear K s).nonpositiveWeightSpace)
    (hy : y ∈ (conjLinear K s).nonpositiveWeightSpace) :
    x * y ∈ (conjLinear K s).nonpositiveWeightSpace := by
  let f := MulSemiringAction.toAlgHom K E (ConjAct.toConjAct s)
  have he : conjLinear K s = f.toLinearMap := by
    ext z
    rw [conjLinear_eq_smul, AlgHom.toLinearMap_apply, MulSemiringAction.toAlgHom_apply]
  rw [nonpositiveWeightSpace_def, he] at hx hy ⊢
  exact f.mul_mem_eigenPart (fun _ _ hr ht ↦
    ⟨mul_pos hr.1 ht.1, (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2⟩) hx hy

variable (K) in
/-- Conjugation by `s` preserves its nonpositive weight space in both directions. -/
theorem mem_conjStabilizer_nonpositiveWeightSpace [Preorder K] (s : Eˣ) :
    s ∈ Submodule.conjStabilizer (conjLinear K s).nonpositiveWeightSpace :=
  mem_conjStabilizer_eigenPart s (fun r : K ↦ 0 < r ∧ r ≤ 1)

end Units
