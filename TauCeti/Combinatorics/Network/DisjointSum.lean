/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.DisjointUnion
public import TauCeti.Combinatorics.Network.Flow

/-!
# Componentwise restriction of assignments on disjoint sums of networks

`TauCeti.DisjointUnionHom` forms the disjoint sum of two arrow families, which may live in
different universes. It retains the arrows inside each summand and has no arrows between the
summands. Exact- and interval-excess assignments on it split into their two components through
`TauCeti.ExcessFlow.restrictEquiv` and `TauCeti.ExcessIntervalFlow.restrictEquiv`.

This file adds the remaining componentwise facts used when assignments on disconnected
components are combined or restricted: extensionality through both restrictions, bounds of an
arbitrary assignment against combined bounds, arrow sums over arbitrary vertex sets of the
disjoint sum, and restriction of circulations.

Bounded terminal assignments (`TauCeti.BoundedFlow`) split over the summands too. With both
terminals in one summand, they are exactly pairs of a bounded terminal assignment on that summand,
of the same value, and a bounded circulation on the other. With one terminal in each summand, they
are exactly pairs of bounded circulations, and their value is zero. Terminal exchange
(`TauCeti.BoundedFlow.swap`) gives the case of a source in the right summand and a sink in the
left one.

## Main declarations

* `TauCeti.BoundedFlow.restrictEquivInl`, `TauCeti.BoundedFlow.restrictEquivInr`: terminals in one
  summand.
* `TauCeti.BoundedFlow.restrictEquivInlInr`: one terminal in each summand.
* `TauCeti.BoundedFlow.val_eq_zero_of_inl_inr`: one terminal in each summand forces value zero.

## References

* D. P. Bertsekas, *Linear Network Optimization*, Section 1.1.3.
-/

public section

namespace TauCeti

universe u u' v v' w

variable {V : Type u} {W : Type u'} {Q : V → V → Type v} {R : W → W → Type v'} {K : Type w}

namespace Assignment

/-- Assignments on a disjoint sum agree when their restrictions to both summands agree. -/
theorem ext_restrictLeft_restrictRight {f g : Assignment (DisjointUnionHom Q R) K}
    (hl : f.restrictLeft = g.restrictLeft) (hr : f.restrictRight = g.restrictRight) : f = g :=
  eq_iff_restrictLeft_restrictRight.2 ⟨hl, hr⟩

/-- An assignment on a disjoint sum respects combined bounds exactly when both of its
restrictions respect the corresponding bounds. -/
theorem mem_Icc_disjointUnion_iff [Preorder K] {lo₁ hi₁ : Assignment Q K}
    {lo₂ hi₂ : Assignment R K} {f : Assignment (DisjointUnionHom Q R) K} :
    f ∈ Set.Icc (lo₁.disjointUnion lo₂) (hi₁.disjointUnion hi₂) ↔
      f.restrictLeft ∈ Set.Icc lo₁ hi₁ ∧ f.restrictRight ∈ Set.Icc lo₂ hi₂ := by
  simpa only [restrictLeft_disjointUnion, restrictRight_disjointUnion] using
    mem_Icc_iff_restrictLeft_restrictRight f (lo₁.disjointUnion lo₂) (hi₁.disjointUnion hi₂)

end Assignment

section ArrowSum

variable [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (R x y)] [AddCommMonoid K]

/-- An arrow sum of combined assignments between arbitrary vertex sets of the disjoint sum
splits into the summand arrow sums between their left and right parts. -/
theorem arrowSum_disjointUnion_eq_add_toLeft_toRight (f : Assignment Q K)
    (g : Assignment R K) (S T : Finset (V ⊕ W)) :
    arrowSum (f.disjointUnion g) S T =
      arrowSum f S.toLeft T.toLeft + arrowSum g S.toRight T.toRight := by
  simpa only [Assignment.restrictLeft_disjointUnion, Assignment.restrictRight_disjointUnion]
    using arrowSum_eq_add_restrictLeft_restrictRight (f.disjointUnion g) S T

end ArrowSum

section Circulation

variable [Fintype V] [Fintype W] [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (R x y)]
  [AddCommGroup K] {f : Assignment (DisjointUnionHom Q R) K}

/-- The restriction of a circulation on a disjoint sum to its left summand is a circulation. -/
theorem IsCirculation.restrictLeft (hf : IsCirculation f) : IsCirculation f.restrictLeft :=
  ((isCirculation_iff_restrictLeft_restrictRight f).1 hf).1

/-- The restriction of a circulation on a disjoint sum to its right summand is a circulation. -/
theorem IsCirculation.restrictRight (hf : IsCirculation f) : IsCirculation f.restrictRight :=
  ((isCirculation_iff_restrictLeft_restrictRight f).1 hf).2

end Circulation

namespace BoundedFlow

variable [Fintype V] [Fintype W] [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (R x y)]
variable [AddCommGroup K] [Preorder K]

section Restrict

variable {lo hi : Assignment (DisjointUnionHom Q R) K} {s t : V ⊕ W}

/-- The left restriction of a bounded terminal assignment on a disjoint sum respects the left
restrictions of the bounds. -/
theorem restrictLeft_mem_Icc (f : BoundedFlow lo hi s t) :
    f.toFun.restrictLeft ∈ Set.Icc lo.restrictLeft hi.restrictLeft :=
  ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).1

/-- The right restriction of a bounded terminal assignment on a disjoint sum respects the right
restrictions of the bounds. -/
theorem restrictRight_mem_Icc (f : BoundedFlow lo hi s t) :
    f.toFun.restrictRight ∈ Set.Icc lo.restrictRight hi.restrictRight :=
  ((Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).1 f.mem_Icc).2

/-- The left restriction of a bounded terminal assignment is conserved at every left vertex other
than the terminals. -/
theorem excessAt_restrictLeft_eq_zero (f : BoundedFlow lo hi s t) {x : V} (hs : .inl x ≠ s)
    (ht : .inl x ≠ t) : excessAt f.toFun.restrictLeft x = 0 := by
  rw [excessAt_restrictLeft]
  exact f.conserve _ hs ht

/-- The right restriction of a bounded terminal assignment is conserved at every right vertex
other than the terminals. -/
theorem excessAt_restrictRight_eq_zero (f : BoundedFlow lo hi s t) {x : W} (hs : .inr x ≠ s)
    (ht : .inr x ≠ t) : excessAt f.toFun.restrictRight x = 0 := by
  rw [excessAt_restrictRight]
  exact f.conserve _ hs ht

end Restrict

section Terminals

variable {lo hi : Assignment (DisjointUnionHom Q R) K}

/-- With both terminals in the left summand, the right restriction is a circulation. -/
theorem isCirculation_restrictRight_of_inl_inl {s t : V}
    (f : BoundedFlow lo hi (.inl s) (.inl t)) : IsCirculation f.toFun.restrictRight :=
  (isCirculation_iff _).2 fun _ ↦
    f.excessAt_restrictRight_eq_zero Sum.inr_ne_inl Sum.inr_ne_inl

/-- With both terminals in the right summand, the left restriction is a circulation. -/
theorem isCirculation_restrictLeft_of_inr_inr {s t : W}
    (f : BoundedFlow lo hi (.inr s) (.inr t)) : IsCirculation f.toFun.restrictLeft :=
  (isCirculation_iff _).2 fun _ ↦
    f.excessAt_restrictLeft_eq_zero Sum.inl_ne_inr Sum.inl_ne_inr

/-- A bounded terminal assignment on a disjoint union with its source in the left summand and its
sink in the right summand has value zero. -/
@[simp]
theorem val_eq_zero_of_inl_inr {s : V} {t : W} (f : BoundedFlow lo hi (.inl s) (.inr t)) :
    f.val = 0 := by
  have hsum := sum_excessAt f.toFun.restrictRight
  rw [Fintype.sum_eq_single t fun _ hx ↦
    f.excessAt_restrictRight_eq_zero Sum.inr_ne_inl (Sum.inr_injective.ne hx)] at hsum
  rwa [excessAt_restrictRight, ← val_def] at hsum

/-- With its source in the left summand and its sink in the right summand, the left restriction
is a circulation. -/
theorem isCirculation_restrictLeft_of_inl_inr {s : V} {t : W}
    (f : BoundedFlow lo hi (.inl s) (.inr t)) : IsCirculation f.toFun.restrictLeft := by
  refine (isCirculation_iff _).2 fun x ↦ ?_
  by_cases hx : x = s
  · rw [hx, excessAt_restrictLeft, excessAt_source, f.val_eq_zero_of_inl_inr, neg_zero]
  · exact f.excessAt_restrictLeft_eq_zero (Sum.inl_injective.ne hx) Sum.inl_ne_inr

/-- With its source in the left summand and its sink in the right summand, the right restriction
is a circulation. -/
theorem isCirculation_restrictRight_of_inl_inr {s : V} {t : W}
    (f : BoundedFlow lo hi (.inl s) (.inr t)) : IsCirculation f.toFun.restrictRight := by
  refine (isCirculation_iff _).2 fun x ↦ ?_
  by_cases hx : x = t
  · rw [hx, excessAt_restrictRight, ← val_def, f.val_eq_zero_of_inl_inr]
  · exact f.excessAt_restrictRight_eq_zero Sum.inr_ne_inl (Sum.inr_injective.ne hx)

end Terminals

/-- A bounded terminal assignment on a disjoint union with both terminals in the left summand is
equivalent to a bounded terminal assignment on the left summand together with a bounded
circulation on the right summand. -/
def restrictEquivInl (lo hi : Assignment (DisjointUnionHom Q R) K) (s t : V) :
    BoundedFlow lo hi (.inl s) (.inl t) ≃
      BoundedFlow lo.restrictLeft hi.restrictLeft s t ×
        ExcessFlow lo.restrictRight hi.restrictRight 0 where
  toFun f :=
    (⟨f.toFun.restrictLeft, f.restrictLeft_mem_Icc, fun _ hxs hxt ↦
        f.excessAt_restrictLeft_eq_zero (Sum.inl_injective.ne hxs) (Sum.inl_injective.ne hxt)⟩,
      ⟨f.toFun.restrictRight, f.restrictRight_mem_Icc,
        funext ((isCirculation_iff _).1 f.isCirculation_restrictRight_of_inl_inl)⟩)
  invFun p :=
    ⟨p.1.toFun.disjointUnion p.2.val,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x hxs hxt ↦ by
        rcases x with x | x
        · rw [excessAt_disjointUnion_inl]
          exact p.1.conserve x (fun h ↦ hxs (congrArg _ h)) fun h ↦ hxt (congrArg _ h)
        · simp⟩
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
    (⟨f.toFun.restrictLeft, f.restrictLeft_mem_Icc,
        funext ((isCirculation_iff _).1 f.isCirculation_restrictLeft_of_inr_inr)⟩,
      ⟨f.toFun.restrictRight, f.restrictRight_mem_Icc, fun _ hxs hxt ↦
        f.excessAt_restrictRight_eq_zero (Sum.inr_injective.ne hxs) (Sum.inr_injective.ne hxt)⟩)
  invFun p :=
    ⟨p.1.val.disjointUnion p.2.toFun,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x hxs hxt ↦ by
        rcases x with x | x
        · simp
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
sink in the right summand is equivalent to a pair of bounded circulations on the two summands. -/
def restrictEquivInlInr (lo hi : Assignment (DisjointUnionHom Q R) K) (s : V) (t : W) :
    BoundedFlow lo hi (.inl s) (.inr t) ≃
      ExcessFlow lo.restrictLeft hi.restrictLeft 0 ×
        ExcessFlow lo.restrictRight hi.restrictRight 0 where
  toFun f :=
    (⟨f.toFun.restrictLeft, f.restrictLeft_mem_Icc,
        funext ((isCirculation_iff _).1 f.isCirculation_restrictLeft_of_inl_inr)⟩,
      ⟨f.toFun.restrictRight, f.restrictRight_mem_Icc,
        funext ((isCirculation_iff _).1 f.isCirculation_restrictRight_of_inl_inr)⟩)
  invFun p :=
    ⟨p.1.val.disjointUnion p.2.val,
      (Assignment.mem_Icc_iff_restrictLeft_restrictRight _ _ _).2 ⟨p.1.mem_Icc, p.2.mem_Icc⟩,
      fun x _ _ ↦ by rcases x with x | x <;> simp⟩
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

end BoundedFlow

end TauCeti
