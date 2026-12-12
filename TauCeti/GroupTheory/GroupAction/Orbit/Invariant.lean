/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Invariance and saturation under a group action

An invariant block is exactly a set that equals its saturation under the orbit quotient.
This identifies invariance under the action with invariance for the associated setoid.

For any scalar action, invariant blocks are exactly the carriers of `SubMulAction`s.
`MulAction.IsInvariantBlock.toSubMulAction` bundles an invariant set as a sub-action.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

/-- A set is invariant under a group action exactly when it equals the pullback of its image in
the orbit quotient. -/
theorem isInvariantBlock_iff_preimage_image_quotientMk {G X : Type*} [Group G] [MulAction G X]
    {A : Set X} :
    MulAction.IsInvariantBlock G A ↔
      Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' A) = A := by
  refine ⟨fun hA => (subset_preimage_image _ _).antisymm' ?_, fun hA g => ?_⟩
  · rintro x ⟨a, ha, hax⟩
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
      (Quotient.exact hax.symm))
    exact hA g (smul_mem_smul_set ha)
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hA]
    exact ⟨a, ha, (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit a g))).symm⟩

end TauCeti

namespace SubMulAction

variable {𝕜 M : Type*} [SMul 𝕜 M]

/-- The carrier of a `SubMulAction` is invariant under all scalars. -/
theorem isInvariantBlock (p : SubMulAction 𝕜 M) : MulAction.IsInvariantBlock 𝕜 (p : Set M) := by
  rintro c _ ⟨x, hx, rfl⟩
  exact p.smul_mem c hx

end SubMulAction

namespace MulAction.IsInvariantBlock

variable {𝕜 M : Type*}

section SMul

variable [SMul 𝕜 M] {s : Set M}

/-- A set invariant under all scalars, as a `SubMulAction`. -/
def toSubMulAction (h : IsInvariantBlock 𝕜 s) : SubMulAction 𝕜 M where
  carrier := s
  smul_mem' c _ hx := h c (smul_mem_smul_set hx)

@[simp]
theorem coe_toSubMulAction (h : IsInvariantBlock 𝕜 s) : (h.toSubMulAction : Set M) = s :=
  (rfl)

@[simp]
theorem mem_toSubMulAction (h : IsInvariantBlock 𝕜 s) {x : M} :
    x ∈ h.toSubMulAction ↔ x ∈ s :=
  Iff.rfl

end SMul

end MulAction.IsInvariantBlock

variable {𝕜 M : Type*}

/-- A set is invariant under all scalars if and only if it is the carrier of a `SubMulAction`. -/
theorem MulAction.isInvariantBlock_iff_exists_subMulAction [SMul 𝕜 M] {s : Set M} :
    MulAction.IsInvariantBlock 𝕜 s ↔ ∃ p : SubMulAction 𝕜 M, (p : Set M) = s :=
  ⟨fun h ↦ ⟨h.toSubMulAction, rfl⟩, by rintro ⟨p, rfl⟩; exact p.isInvariantBlock⟩
