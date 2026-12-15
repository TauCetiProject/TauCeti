/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Conjugation

/-!
# A normal subgroup transverse to a given normal subgroup

For a normal subgroup `N` of `H`, consider the subgroup of elements that
act trivially on the Lie algebra of `N` modulo the solvable radical of
the ambient Lie algebra. Its Lie algebra and that of `N` span the ambient
Lie algebra because the corresponding ideals are complementary modulo
the radical.
-/

@[expose] public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N : Subgroup Aˣ} {x : A} {g : Aˣ}

/-- The elements of `H` that act trivially on the Lie algebra of `N`
modulo the solvable radical of the Lie algebra of `H`. -/
noncomputable def radicalSlice (H N : Subgroup Aˣ) : Subgroup Aˣ :=
  conjugationKernel H N.linearLieSubalgebra.toSubmodule (matrixRadical H)
    (fun _ hg _ hx ↦ conj_mem_matrixRadical hg hx)

/-- Test membership in the slice by conjugation on matrices. -/
theorem mem_radicalSlice_iff :
    g ∈ radicalSlice H N ↔ g ∈ H ∧
      ∀ y ∈ N.linearLieSubalgebra, g.val * y * g.inv - y ∈ matrixRadical H :=
  mem_conjugationKernel_iff

/-- The slice is a subgroup of the ambient group. -/
theorem radicalSlice_le (H N : Subgroup Aˣ) : radicalSlice H N ≤ H :=
  fun _ h ↦ (mem_radicalSlice_iff.mp h).1

/-- The slice is closed in the group of units. -/
theorem isClosed_radicalSlice (hH : IsClosed (H : Set Aˣ)) (N : Subgroup Aˣ) :
    IsClosed (radicalSlice H N : Set Aˣ) :=
  isClosed_conjugationKernel hH

/-- The ambient group normalizes the slice if it normalizes `N`. -/
theorem le_normalizer_radicalSlice (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    H ≤ Subgroup.normalizer (radicalSlice H N : Set Aˣ) :=
  le_normalizer_conjugationKernel fun _ hg _ hx ↦
    Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hg) hx

private noncomputable def matrixLieIdeal (hH : IsClosed (H : Set Aˣ))
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) : LieIdeal ℝ H.linearLieSubalgebra where
  toSubmodule := N.linearLieSubalgebra.toSubmodule.comap H.linearLieSubalgebra.toSubmodule.subtype
  lie_mem {x y} hy := by
    change x.val * y.val - y.val * x.val ∈ N.linearLieSubalgebra.toSubmodule
    exact commutator_mem_of_conj_mem hH
      (fun _ hg _ hz ↦ Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hg) hz)
      x.property hy

/-- The slice and the original normal subgroup together supply every
direction in the ambient Lie algebra. -/
theorem linearLieSubalgebra_le_sup_radicalSlice (hH : IsClosed (H : Set Aˣ))
    (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    H.linearLieSubalgebra.toSubmodule ≤ N.linearLieSubalgebra.toSubmodule ⊔
      (radicalSlice H N).linearLieSubalgebra.toSubmodule := by
  intro x hx
  let I := matrixLieIdeal hH hn
  let u : H.linearLieSubalgebra := ⟨x, hx⟩
  obtain ⟨v, hv, hcomm⟩ := LieIdeal.exists_sub_lie_mem_radical I u
  refine Submodule.mem_sup.mpr ⟨v.val, hv, x - v.val, ?_, add_sub_cancel _ _⟩
  apply mem_linearLieSubalgebra_conjugationKernel hH
    (H.linearLieSubalgebra.sub_mem hx v.property)
  intro z hz
  let w : H.linearLieSubalgebra := ⟨z, Subgroup.linearLieSubalgebra_mono hle hz⟩
  exact ⟨⁅u - v, w⁆, hcomm w hz, rfl⟩

end Subgroup
