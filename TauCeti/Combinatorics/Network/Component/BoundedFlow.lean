/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Component.Basic
public import TauCeti.Combinatorics.Network.DisjointUnion
public import TauCeti.Combinatorics.Network.Flow

/-!
# Bounded terminal assignments on weak components and disjoint unions

A bounded `s`–`t` assignment (`TauCeti.BoundedFlow`) is conserved away from its two terminals.
Since total excess vanishes on every weakly connected component, a terminal whose component does
not contain the other terminal is itself conserved, so the value of the assignment is zero. On the
component containing both terminals the assignment restricts to a bounded `s`–`t` assignment of
the same value, and on every other component it restricts to a bounded circulation.

The same splitting holds on the disjoint union of two arrow families, with the summands in place of
the components. With both terminals in one summand, bounded terminal assignments are exactly pairs
of a bounded terminal assignment on that summand, of the same value, and a bounded circulation on
the other. With one terminal in each summand, they are exactly pairs of bounded circulations, and
their value is zero. Terminal exchange (`TauCeti.BoundedFlow.swap`) gives the case of a source in
the right summand and a sink in the left one.

## Main declarations

* `TauCeti.BoundedFlow.val_eq_zero_of_weaklyConnectedComponent_ne`: terminals in different weak
  components force value zero.
* `TauCeti.BoundedFlow.restrictComponent`: restriction to the weak component of both terminals.
* `TauCeti.BoundedFlow.isCirculation_restrictComponent`: restriction to any other weak component is
  a circulation.
* `TauCeti.BoundedFlow.restrictEquivInl`, `TauCeti.BoundedFlow.restrictEquivInr`: terminals in one
  summand of a disjoint union.
* `TauCeti.BoundedFlow.restrictEquivInlInr`: one terminal in each summand.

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
  mem_Icc := ⟨fun _ _ e ↦ by simpa only [Assignment.restrictComponent_apply] using f.lower_le e,
    fun _ _ e ↦ by simpa only [Assignment.restrictComponent_apply] using f.le_upper e⟩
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

end Component

section DisjointUnion

variable {V : Type u} {W : Type u'} {Q : V → V → Type v} {R : W → W → Type v'} {K : Type w}
variable [Fintype V] [Fintype W] [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (R x y)]
variable [AddCommGroup K] [Preorder K]

/-- A bounded terminal assignment on a disjoint union with both terminals in the left summand is
equivalent to a bounded terminal assignment on the left summand together with a bounded
circulation on the right summand. -/
def restrictEquivInl (lo hi : Assignment (DisjointUnionHom Q R) K) (s t : V) :
    BoundedFlow lo hi (.inl s) (.inl t) ≃
      BoundedFlow lo.restrictLeft hi.restrictLeft s t ×
        ExcessFlow lo.restrictRight hi.restrictRight 0 where
  toFun f :=
    (⟨f.toFun.restrictLeft,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).1,
        fun x hxs hxt ↦ by
          rw [excessAt_restrictLeft]
          exact f.conserve _ (fun h ↦ hxs (Sum.inl_injective h))
            fun h ↦ hxt (Sum.inl_injective h)⟩,
      ⟨f.toFun.restrictRight,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).2,
        funext fun x ↦ by
          rw [excessAt_restrictRight]
          exact f.conserve _ Sum.inr_ne_inl Sum.inr_ne_inl⟩)
  invFun p :=
    ⟨p.1.toFun.disjointUnion p.2.val,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x hxs hxt ↦ by
        rcases x with x | x
        · rw [excessAt_disjointUnion_inl]
          exact p.1.conserve x (fun h ↦ hxs (congrArg _ h)) fun h ↦ hxt (congrArg _ h)
        · rw [excessAt_disjointUnion_inr, p.2.excessAt_eq, Pi.zero_apply]⟩
  left_inv f := BoundedFlow.ext f.toFun.disjointUnion_restrictLeft_restrictRight
  right_inv _ := Prod.ext (BoundedFlow.ext rfl) (Subtype.ext rfl)

@[simp]
theorem restrictEquivInl_apply_fst_toFun {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : V} (f : BoundedFlow lo hi (.inl s) (.inl t)) :
    (restrictEquivInl lo hi s t f).1.toFun = f.toFun.restrictLeft :=
  (rfl)

@[simp]
theorem restrictEquivInl_apply_snd_val {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : V} (f : BoundedFlow lo hi (.inl s) (.inl t)) :
    (restrictEquivInl lo hi s t f).2.val = f.toFun.restrictRight :=
  (rfl)

@[simp]
theorem restrictEquivInl_symm_apply_toFun (lo hi : Assignment (DisjointUnionHom Q R) K)
    (s t : V) (p : BoundedFlow lo.restrictLeft hi.restrictLeft s t ×
      ExcessFlow lo.restrictRight hi.restrictRight 0) :
    ((restrictEquivInl lo hi s t).symm p).toFun = p.1.toFun.disjointUnion p.2.val :=
  (rfl)

/-- Restriction to the left summand containing both terminals preserves the value. -/
@[simp]
theorem val_restrictEquivInl_apply_fst {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : V} (f : BoundedFlow lo hi (.inl s) (.inl t)) :
    (restrictEquivInl lo hi s t f).1.val = f.val := by
  rw [val_def, restrictEquivInl_apply_fst_toFun, excessAt_restrictLeft, ← val_def]

/-- Assembling a bounded terminal assignment on the left summand with a bounded circulation on the
right summand preserves the value. -/
@[simp]
theorem val_restrictEquivInl_symm_apply (lo hi : Assignment (DisjointUnionHom Q R) K)
    (s t : V) (p : BoundedFlow lo.restrictLeft hi.restrictLeft s t ×
      ExcessFlow lo.restrictRight hi.restrictRight 0) :
    ((restrictEquivInl lo hi s t).symm p).val = p.1.val := by
  rw [val_def, restrictEquivInl_symm_apply_toFun, excessAt_disjointUnion_inl, ← val_def]

/-- A bounded terminal assignment on a disjoint union with both terminals in the right summand is
equivalent to a bounded circulation on the left summand together with a bounded terminal
assignment on the right summand. -/
def restrictEquivInr (lo hi : Assignment (DisjointUnionHom Q R) K) (s t : W) :
    BoundedFlow lo hi (.inr s) (.inr t) ≃
      ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
        BoundedFlow lo.restrictRight hi.restrictRight s t where
  toFun f :=
    (⟨f.toFun.restrictLeft,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).1,
        funext fun x ↦ by
          rw [excessAt_restrictLeft]
          exact f.conserve _ Sum.inl_ne_inr Sum.inl_ne_inr⟩,
      ⟨f.toFun.restrictRight,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).2,
        fun x hxs hxt ↦ by
          rw [excessAt_restrictRight]
          exact f.conserve _ (fun h ↦ hxs (Sum.inr_injective h))
            fun h ↦ hxt (Sum.inr_injective h)⟩)
  invFun p :=
    ⟨p.1.val.disjointUnion p.2.toFun,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x hxs hxt ↦ by
        rcases x with x | x
        · rw [excessAt_disjointUnion_inl, p.1.excessAt_eq, Pi.zero_apply]
        · rw [excessAt_disjointUnion_inr]
          exact p.2.conserve x (fun h ↦ hxs (congrArg _ h)) fun h ↦ hxt (congrArg _ h)⟩
  left_inv f := BoundedFlow.ext f.toFun.disjointUnion_restrictLeft_restrictRight
  right_inv _ := Prod.ext (Subtype.ext rfl) (BoundedFlow.ext rfl)

@[simp]
theorem restrictEquivInr_apply_fst_val {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : W} (f : BoundedFlow lo hi (.inr s) (.inr t)) :
    (restrictEquivInr lo hi s t f).1.val = f.toFun.restrictLeft :=
  (rfl)

@[simp]
theorem restrictEquivInr_apply_snd_toFun {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : W} (f : BoundedFlow lo hi (.inr s) (.inr t)) :
    (restrictEquivInr lo hi s t f).2.toFun = f.toFun.restrictRight :=
  (rfl)

@[simp]
theorem restrictEquivInr_symm_apply_toFun (lo hi : Assignment (DisjointUnionHom Q R) K)
    (s t : W) (p : ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
      BoundedFlow lo.restrictRight hi.restrictRight s t) :
    ((restrictEquivInr lo hi s t).symm p).toFun = p.1.val.disjointUnion p.2.toFun :=
  (rfl)

/-- Restriction to the right summand containing both terminals preserves the value. -/
@[simp]
theorem val_restrictEquivInr_apply_snd {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s t : W} (f : BoundedFlow lo hi (.inr s) (.inr t)) :
    (restrictEquivInr lo hi s t f).2.val = f.val := by
  rw [val_def, restrictEquivInr_apply_snd_toFun, excessAt_restrictRight, ← val_def]

/-- Assembling a bounded circulation on the left summand with a bounded terminal assignment on the
right summand preserves the value. -/
@[simp]
theorem val_restrictEquivInr_symm_apply (lo hi : Assignment (DisjointUnionHom Q R) K)
    (s t : W) (p : ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
      BoundedFlow lo.restrictRight hi.restrictRight s t) :
    ((restrictEquivInr lo hi s t).symm p).val = p.2.val := by
  rw [val_def, restrictEquivInr_symm_apply_toFun, excessAt_disjointUnion_inr, ← val_def]

/-- A bounded terminal assignment on a disjoint union with its source in the left summand and its
sink in the right summand has value zero. -/
theorem val_eq_zero_of_inl_inr {lo hi : Assignment (DisjointUnionHom Q R) K} {s : V} {t : W}
    (f : BoundedFlow lo hi (.inl s) (.inr t)) : f.val = 0 := by
  have hsum := sum_excessAt f.toFun.restrictRight
  rw [Fintype.sum_eq_single t fun x hx ↦ by
    rw [excessAt_restrictRight]
    exact f.conserve _ Sum.inr_ne_inl fun h ↦ hx (Sum.inr_injective h)] at hsum
  rwa [excessAt_restrictRight, ← val_def] at hsum

/-- A bounded terminal assignment on a disjoint union with its source in the left summand and its
sink in the right summand is equivalent to a pair of bounded circulations on the two summands. -/
def restrictEquivInlInr (lo hi : Assignment (DisjointUnionHom Q R) K) (s : V) (t : W) :
    BoundedFlow lo hi (.inl s) (.inr t) ≃
      ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
        ExcessFlow lo.restrictRight hi.restrictRight 0 where
  toFun f :=
    (⟨f.toFun.restrictLeft,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).1,
        funext fun x ↦ by
          rw [excessAt_restrictLeft, Pi.zero_apply]
          by_cases hx : x = s
          · rw [hx, excessAt_source, f.val_eq_zero_of_inl_inr, neg_zero]
          · exact f.conserve _ (fun h ↦ hx (Sum.inl_injective h)) Sum.inl_ne_inr⟩,
      ⟨f.toFun.restrictRight,
        ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).2,
        funext fun x ↦ by
          rw [excessAt_restrictRight, Pi.zero_apply]
          by_cases hx : x = t
          · rw [hx, ← val_def, f.val_eq_zero_of_inl_inr]
          · exact f.conserve _ Sum.inr_ne_inl fun h ↦ hx (Sum.inr_injective h)⟩)
  invFun p :=
    ⟨p.1.val.disjointUnion p.2.val,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x _ _ ↦ by
        rcases x with x | x
        · rw [excessAt_disjointUnion_inl, p.1.excessAt_eq, Pi.zero_apply]
        · rw [excessAt_disjointUnion_inr, p.2.excessAt_eq, Pi.zero_apply]⟩
  left_inv f := BoundedFlow.ext f.toFun.disjointUnion_restrictLeft_restrictRight
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

@[simp]
theorem restrictEquivInlInr_apply_fst_val {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s : V} {t : W} (f : BoundedFlow lo hi (.inl s) (.inr t)) :
    (restrictEquivInlInr lo hi s t f).1.val = f.toFun.restrictLeft :=
  (rfl)

@[simp]
theorem restrictEquivInlInr_apply_snd_val {lo hi : Assignment (DisjointUnionHom Q R) K}
    {s : V} {t : W} (f : BoundedFlow lo hi (.inl s) (.inr t)) :
    (restrictEquivInlInr lo hi s t f).2.val = f.toFun.restrictRight :=
  (rfl)

@[simp]
theorem restrictEquivInlInr_symm_apply_toFun (lo hi : Assignment (DisjointUnionHom Q R) K)
    (s : V) (t : W) (p : ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
      ExcessFlow lo.restrictRight hi.restrictRight 0) :
    ((restrictEquivInlInr lo hi s t).symm p).toFun = p.1.val.disjointUnion p.2.val :=
  (rfl)

end DisjointUnion

end BoundedFlow

end TauCeti
