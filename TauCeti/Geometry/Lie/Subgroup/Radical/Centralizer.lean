/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Basic
import TauCeti.Algebra.Lie.Solvable.Complement

/-!
# A normal subgroup transverse to a given normal subgroup

For a normal subgroup `N` of a closed subgroup `H`, consider the elements of `H` that
act trivially on the Lie algebra of `N` modulo the solvable radical of
the ambient Lie algebra. Its Lie algebra and that of `N` span the ambient
Lie algebra because the corresponding ideals are complementary modulo
the radical.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {H N : Subgroup Aˣ} {x : A} {g : Aˣ}

/-- The elements of `H` that act trivially on the Lie algebra of `N`
modulo the solvable radical of the Lie algebra of `H`. -/
noncomputable def centralizerModRadical (H N : Subgroup Aˣ) : Subgroup Aˣ :=
  conjugationKernel H N.linearLieSubalgebra.toSubmodule (linearLieSubalgebraRadical H)
    (fun _ hg _ hx ↦ conj_mem_linearLieSubalgebraRadical (Subgroup.le_normalizer hg) hx)

theorem centralizerModRadical_def (H N : Subgroup Aˣ) :
    centralizerModRadical H N =
      conjugationKernel H N.linearLieSubalgebra.toSubmodule (linearLieSubalgebraRadical H)
        (fun _ hg _ hx ↦ conj_mem_linearLieSubalgebraRadical (Subgroup.le_normalizer hg) hx) :=
  (rfl)

/-- Test membership in the centralizer modulo the radical by conjugation on the Lie algebra. -/
theorem mem_centralizerModRadical_iff :
    g ∈ centralizerModRadical H N ↔ g ∈ H ∧
      ∀ y ∈ N.linearLieSubalgebra, g.val * y * ↑(g⁻¹) - y ∈ linearLieSubalgebraRadical H := by
  rw [centralizerModRadical_def]
  exact mem_conjugationKernel_iff

/-- The centralizer modulo the radical is a subgroup of the ambient group. -/
theorem centralizerModRadical_le (H N : Subgroup Aˣ) : centralizerModRadical H N ≤ H :=
  fun _ h ↦ (mem_centralizerModRadical_iff.mp h).1

/-- The centralizer modulo the radical is closed when the ambient subgroup is closed. -/
theorem isClosed_centralizerModRadical (hH : IsClosed (H : Set Aˣ)) (N : Subgroup Aˣ) :
    IsClosed (centralizerModRadical H N : Set Aˣ) := by
  rw [centralizerModRadical_def]
  exact isClosed_conjugationKernel hH (linearLieSubalgebraRadical H).isClosed_of_finiteDimensional

/-- The ambient group normalizes the centralizer modulo the radical if it normalizes `N`. -/
theorem le_normalizer_centralizerModRadical (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    H ≤ Subgroup.normalizer (centralizerModRadical H N : Set Aˣ) := by
  rw [centralizerModRadical_def]
  exact le_normalizer_conjugationKernel fun _ hg _ hx ↦
    Subgroup.conj_mem_linearLieSubalgebra_of_mem_normalizer (hn hg) hx

/-- For closed `H`, a vector of its Lie algebra belongs to the Lie algebra of this centralizer
exactly when its brackets with the Lie algebra of `N` lie in the radical. -/
theorem mem_linearLieSubalgebra_centralizerModRadical_iff (hH : IsClosed (H : Set Aˣ)) :
    x ∈ (centralizerModRadical H N).linearLieSubalgebra ↔ x ∈ H.linearLieSubalgebra ∧
      ∀ y ∈ N.linearLieSubalgebra, x * y - y * x ∈ linearLieSubalgebraRadical H := by
  rw [centralizerModRadical_def]
  exact mem_linearLieSubalgebra_conjugationKernel_iff hH

/-- For closed `H`, the centralizer and the original normal subgroup together supply every
direction in the ambient Lie algebra. -/
theorem linearLieSubalgebra_le_sup_centralizerModRadical (hH : IsClosed (H : Set Aˣ))
    (hle : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set Aˣ)) :
    H.linearLieSubalgebra.toSubmodule ≤ N.linearLieSubalgebra.toSubmodule ⊔
      (centralizerModRadical H N).linearLieSubalgebra.toSubmodule := by
  intro x hx
  have hn' := linearLieSubalgebra_le_normalizer hn
  let I := N.linearLieSubalgebra.idealOfLeNormalizer hn'
  let u : H.linearLieSubalgebra := ⟨x, hx⟩
  obtain ⟨v, hv, hcomm⟩ := LieIdeal.exists_sub_lie_mem_radical I u
  have hv' := (LieSubalgebra.mem_idealOfLeNormalizer hn').mp hv
  refine Submodule.mem_sup.mpr ⟨v.val, hv', x - v.val, ?_, add_sub_cancel _ _⟩
  refine (mem_linearLieSubalgebra_centralizerModRadical_iff hH).mpr
    ⟨H.linearLieSubalgebra.sub_mem hx v.property, ?_⟩
  intro z hz
  let w : H.linearLieSubalgebra := ⟨z, Subgroup.linearLieSubalgebra_mono hle hz⟩
  have hw : w ∈ I := (LieSubalgebra.mem_idealOfLeNormalizer hn').mpr hz
  refine mem_linearLieSubalgebraRadical_iff.mpr ⟨⁅u - v, w⁆, hcomm w hw, ?_⟩
  -- Subtraction in the Lie subalgebra uses subtraction of the underlying elements.
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  rfl

end Subgroup
