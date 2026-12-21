/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Component.Assembly
public import TauCeti.Combinatorics.Network.Flow

/-!
# Bounded terminal assignments on weak components

A bounded `s`–`t` assignment (`TauCeti.BoundedFlow`) is conserved away from its two terminals.
Since total excess vanishes on every weakly connected component, a terminal whose component does
not contain the other terminal is itself conserved, so the value of the assignment is zero. On the
component containing both terminals the assignment restricts to a bounded `s`–`t` assignment of
the same value, and on every other component it restricts to a bounded circulation.

The analogous splitting over the two summands of a disjoint union of arrow families is in
`TauCeti.Combinatorics.Network.DisjointSum`.

## Main declarations

* `TauCeti.BoundedFlow.val_eq_zero_of_weaklyConnectedComponent_ne`: terminals in different weak
  components force value zero.
* `TauCeti.BoundedFlow.restrictComponent`: restriction to the weak component of both terminals.
* `TauCeti.BoundedFlow.restrictComponentCirculation`: restriction to any other weak component, as a
  bounded circulation.

## References

* D. P. Bertsekas, *Linear Network Optimization*, Section 1.1.3.
-/

public section

namespace TauCeti

open _root_.Quiver

universe u u' v v' w

namespace BoundedFlow

section Component

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ x y, Fintype (Q x y)] [AddCommGroup K] [Preorder K]
variable {lo hi : Assignment Q K} {s t : V}

/-- A bounded terminal assignment whose terminals lie in different weak components has value
zero. -/
theorem val_eq_zero_of_weaklyConnectedComponent_ne (f : BoundedFlow lo hi s t)
    (h : @WeaklyConnectedComponent.mk V ⟨Q⟩ s ≠ @WeaklyConnectedComponent.mk V ⟨Q⟩ t) :
    f.val = 0 := by
  let C := @WeaklyConnectedComponent.mk V ⟨Q⟩ t
  have hsum := sum_excessAt (f.toFun.restrictComponent C)
  rw [Fintype.sum_eq_single (⟨t, rfl⟩ : Quiver.ComponentVertex Q C) fun x hx ↦ by
    rw [Assignment.excessAt_restrictComponent]
    exact f.conserve x.val (fun hxs ↦ h (hxs ▸ x.property)) fun hxt ↦ hx (Subtype.ext hxt)]
    at hsum
  rwa [Assignment.excessAt_restrictComponent, ← val_def] at hsum

variable (C : @WeaklyConnectedComponent V ⟨Q⟩)

/-- Restrict a bounded terminal assignment to the weak component containing both terminals. -/
def restrictComponent (f : BoundedFlow lo hi s t) (hs : @WeaklyConnectedComponent.mk V ⟨Q⟩ s = C)
    (ht : @WeaklyConnectedComponent.mk V ⟨Q⟩ t = C) :
    BoundedFlow (lo.restrictComponent C) (hi.restrictComponent C) ⟨s, hs⟩ ⟨t, ht⟩ where
  toFun := f.toFun.restrictComponent C
  mem_Icc := (Assignment.mem_Icc_iff_forall_restrictComponent _ _ _).1 f.mem_Icc C
  conserve x hxs hxt := by
    rw [Assignment.excessAt_restrictComponent]
    exact f.conserve x.val (fun h ↦ hxs (Subtype.ext h)) fun h ↦ hxt (Subtype.ext h)

@[simp]
theorem restrictComponent_toFun (f : BoundedFlow lo hi s t)
    (hs : @WeaklyConnectedComponent.mk V ⟨Q⟩ s = C)
    (ht : @WeaklyConnectedComponent.mk V ⟨Q⟩ t = C) :
    (f.restrictComponent C hs ht).toFun = f.toFun.restrictComponent C :=
  (rfl)

/-- Restriction to the weak component of the terminals preserves the value. -/
@[simp]
theorem val_restrictComponent (f : BoundedFlow lo hi s t)
    (hs : @WeaklyConnectedComponent.mk V ⟨Q⟩ s = C)
    (ht : @WeaklyConnectedComponent.mk V ⟨Q⟩ t = C) :
    (f.restrictComponent C hs ht).val = f.val := by
  rw [val_def, restrictComponent_toFun, Assignment.excessAt_restrictComponent, ← val_def]

/-- A bounded terminal assignment restricts to a circulation on every weak component that does not
contain both terminals. -/
theorem isCirculation_restrictComponent (f : BoundedFlow lo hi s t)
    (h : @WeaklyConnectedComponent.mk V ⟨Q⟩ s ≠ C ∨ @WeaklyConnectedComponent.mk V ⟨Q⟩ t ≠ C) :
    IsCirculation (f.toFun.restrictComponent C) := by
  classical
  rw [isCirculation_iff]
  intro x
  rw [Assignment.excessAt_restrictComponent]
  by_cases hst : @WeaklyConnectedComponent.mk V ⟨Q⟩ s = @WeaklyConnectedComponent.mk V ⟨Q⟩ t
  · -- Both terminals lie in one component other than `C`, so neither is the vertex `x` of `C`.
    have hs : @WeaklyConnectedComponent.mk V ⟨Q⟩ s ≠ C := h.elim id (hst ▸ ·)
    exact f.conserve x.val (fun hxs ↦ hs (hxs ▸ x.property))
      fun hxt ↦ hs (hst.trans (hxt ▸ x.property))
  · simp [f.excessAt_eq_single_sub_single, f.val_eq_zero_of_weaklyConnectedComponent_ne hst]

/-- Restrict a bounded terminal assignment to a weak component that does not contain both
terminals, as a bounded circulation. -/
def restrictComponentCirculation (f : BoundedFlow lo hi s t)
    (h : @WeaklyConnectedComponent.mk V ⟨Q⟩ s ≠ C ∨ @WeaklyConnectedComponent.mk V ⟨Q⟩ t ≠ C) :
    ExcessFlow (lo.restrictComponent C) (hi.restrictComponent C) 0 :=
  ⟨f.toFun.restrictComponent C,
    (Assignment.mem_Icc_iff_forall_restrictComponent _ _ _).1 f.mem_Icc C,
    funext ((isCirculation_iff _).1 (f.isCirculation_restrictComponent C h))⟩

@[simp]
theorem restrictComponentCirculation_val (f : BoundedFlow lo hi s t)
    (h : @WeaklyConnectedComponent.mk V ⟨Q⟩ s ≠ C ∨ @WeaklyConnectedComponent.mk V ⟨Q⟩ t ≠ C) :
    (f.restrictComponentCirculation C h).val = f.toFun.restrictComponent C :=
  (rfl)

end Component

end BoundedFlow

end TauCeti
