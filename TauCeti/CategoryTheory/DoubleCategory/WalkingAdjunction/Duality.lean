/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Cell reversal in the walking adjunction

Exchanging the two objects and the generating arrows exchanges the unit with the
counit and reverses 2-cells. This identifies the two endomorphism categories up to
opposite, and likewise identifies the two mixed hom-categories up to opposite.
Consequently a simplex description of either member of each pair determines the
other. Free paths retain their order: only composition of 2-cells is reversed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Quiver WalkingAdjunctionQuiver

/-- Exchange the two objects of the walking adjunction. -/
@[expose]
def swap : WalkingAdjunction → WalkingAdjunction
  | Obj.plus => Obj.minus
  | Obj.minus => Obj.plus

@[simp]
theorem swap_swap (a : WalkingAdjunction) : swap (swap a) = a := by cases a <;> rfl

/-- The generator exchange on the walking-adjunction quiver. -/
@[expose]
def swapQuiver : Obj ⥤q Obj where
  obj := swap
  map := fun e ↦ match e with
    | .f => .g
    | .g => .f

/-- Exchange `f` and `g` in a free path, without reversing their order.
The generator and path maps compute so the exchanged unit and counit have their
literal singleton-path boundaries. -/
@[expose]
def swapPath {a b : WalkingAdjunction} (p : a ⟶ b) : swap a ⟶ swap b :=
  swapQuiver.mapPath p

/-- Exchanging the generators preserves the length of a path. -/
@[simp]
theorem length_swapPath {a b : WalkingAdjunction} (p : a ⟶ b) :
    (swapPath p).length = p.length :=
  Prefunctor.length_mapPath swapQuiver p

@[simp]
theorem swapPath_id (a : WalkingAdjunction) : swapPath (𝟙 a) = 𝟙 (swap a) := (rfl)

@[simp]
theorem swapPath_comp {a b c : WalkingAdjunction} (p : a ⟶ b) (q : b ⟶ c) :
    swapPath (p ≫ q) = swapPath p ≫ swapPath q :=
  swapQuiver.mapPath_comp p q

@[simp]
theorem swap_plus : swap plus = minus := (rfl)

@[simp]
theorem swap_minus : swap minus = plus := (rfl)

@[simp]
theorem swapPath_f : swapPath f = g := (rfl)

@[simp]
theorem swapPath_g : swapPath g = f := (rfl)

/-- The exchange keeps the number of alternating pairs in each of the four path types. -/
@[simp]
theorem swapPath_normalPath (a b : WalkingAdjunction) (n : ℕ) :
    swapPath (normalPath a b n) = normalPath (swap a) (swap b) n := by
  apply WalkingAdjunctionQuiver.length_injective
  calc
    _ = (normalPath a b n).length := length_swapPath _
    _ = _ := by cases a <;> cases b <;> simp [swap]

/-- Exchanging generators commutes with repetition of any endopath. -/
@[simp]
theorem swapPath_loopPow {a : WalkingAdjunction} (p : a ⟶ a) (n : ℕ) :
    swapPath (p.loopPow n) = (swapPath p).loopPow n :=
  swapQuiver.mapPath_loopPow p n

/-- Exchanging the generators sends this alternating path to its opposite-endpoint form. -/
theorem swapPath_loopPow_g_f (n : ℕ) :
    swapPath ((g ≫ f).loopPow n) = (f ≫ g).loopPow n := by
  rw [swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]
  -- The exchanged endpoint constructors compute to plus and minus.
  rfl

/-- Exchanging the generators sends this alternating path to its opposite-endpoint form. -/
theorem swapPath_loopPow_f_g (n : ℕ) :
    swapPath ((f ≫ g).loopPow n) = (g ≫ f).loopPow n := by
  rw [swapPath_loopPow, swapPath_comp, swapPath_f, swapPath_g]
  -- The exchanged endpoint constructors compute to plus and minus.
  rfl

/-- Exchanging the generators sends this alternating path to its opposite-endpoint form. -/
theorem swapPath_loopPow_f_g_comp_f (n : ℕ) :
    swapPath ((f ≫ g).loopPow n ≫ f) = g ≫ (f ≫ g).loopPow n := by
  rw [swapPath_comp, swapPath_loopPow_f_g, swapPath_f]
  exact loopPow_g_f_comp_g n

/-- Exchanging the generators sends this alternating path to its opposite-endpoint form. -/
theorem swapPath_loopPow_g_f_comp_g (n : ℕ) :
    swapPath ((g ≫ f).loopPow n ≫ g) = (f ≫ g).loopPow n ≫ f := by
  rw [swapPath_comp, swapPath_loopPow, swapPath_comp, swapPath_g, swapPath_f]
  -- The exchanged endpoint constructors compute to plus and minus.
  rfl

/-- Swapping a path twice recovers the original path, with its endpoint equalities. -/
private theorem swapPath_swapPath {a b : WalkingAdjunction} (p : a ⟶ b) :
    HEq (swapPath (swapPath p)) p := by
  have h := Prefunctor.cast_mapPath_mapPath swapQuiver swapQuiver swap_swap
    (by intro a b e; cases e <;> rfl) p
  exact (Path.cast_eq_iff_heq (U := Obj) (swap_swap a) (swap_swap b) _ p).mp h

/-- Reverse a formal cell, exchanging the unit and counit. -/
private def Raw.dual : {a b : WalkingAdjunction} → {p q : a ⟶ b} →
    Raw p q → Raw (swapPath q) (swapPath p)
  | _, _, _, _, .id p => .id (swapPath p)
  | _, _, _, _, .unit => Raw.counit
  | _, _, _, _, .counit => Raw.unit
  | _, _, _, _, .comp α β => β.dual.comp α.dual
  | _, _, _, _, .whiskerLeft p α =>
      (Raw.whiskerLeft (swapPath p) α.dual).cast (by simp) (by simp)
  | _, _, _, _, .whiskerRight α p =>
      (α.dual.whiskerRight (swapPath p)).cast (by simp) (by simp)

private theorem Raw.dual_cast {a b : WalkingAdjunction} {p p' q q' : a ⟶ b}
    (hp : p = p') (hq : q = q') (α : Raw p q) :
    (α.cast hp hq).dual = α.dual.cast (congrArg swapPath hq) (congrArg swapPath hp) := by
  subst hp hq
  simp only [Raw.cast_rfl]

open CategoryTheory.Bicategory

attribute [local simp] Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso
  Strict.associator_eqToIso

private theorem Raw.dual_comp_whiskerLeft {a b c d : WalkingAdjunction}
    (p : a ⟶ b) (q : b ⟶ c) {r t : c ⟶ d} (α : Raw r t) :
    (Raw.whiskerLeft (p ≫ q) α).dual.mk =
      ((Raw.whiskerLeft p (Raw.whiskerLeft q α)).cast
        (Path.comp_assoc p q r).symm (Path.comp_assoc p q t).symm).dual.mk := by
  apply eq_of_heq
  simp only [Raw.dual, Raw.dual_cast, Raw.mk_cast, Raw.mk_whiskerLeft,
    Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff]
  exact (congr_arg_heq (fun t ↦ t ◁ α.dual.mk) (swapPath_comp p q)).trans
    (by simp)

private theorem Raw.dual_whiskerRight_comp {a b c d : WalkingAdjunction}
    {p q : a ⟶ b} (α : Raw p q) (r : b ⟶ c) (t : c ⟶ d) :
    (α.whiskerRight (r ≫ t)).dual.mk =
      (((α.whiskerRight r).whiskerRight t).cast
        (Path.comp_assoc p r t) (Path.comp_assoc q r t)).dual.mk := by
  apply eq_of_heq
  simp only [Raw.dual, Raw.dual_cast, Raw.mk_cast, Raw.mk_whiskerRight,
    Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff]
  exact (congr_arg_heq (fun t ↦ α.dual.mk ▷ t) (swapPath_comp r t)).trans (by simp)

private theorem Rel.dual_sound {a b : WalkingAdjunction} {p q : a ⟶ b}
    {α β : Raw p q} (h : Rel α β) : α.dual.mk = β.dual.mk := by
  induction h with
  | comp_left α α' β _ ih => simp only [Raw.dual, Raw.mk_comp, ih]
  | comp_right α β β' _ ih => simp only [Raw.dual, Raw.mk_comp, ih]
  | id_comp α => simp [Raw.dual]
  | comp_id α => simp [Raw.dual]
  | assoc α β γ => simp [Raw.dual, Category.assoc]
  | whiskerLeft p α β _ ih => simp [Raw.dual, Raw.mk_cast, ih]
  | whiskerRight α β p _ ih => simp [Raw.dual, Raw.mk_cast, ih]
  | whiskerLeft_id p q => simp [Raw.dual, Raw.mk_cast]
  | whiskerLeft_comp p α β => simp [Raw.dual, Raw.mk_cast]
  | id_whiskerLeft α =>
      apply eq_of_heq
      simp only [Raw.dual, Raw.dual_cast, Raw.mk_cast, Raw.mk_whiskerLeft,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
        heq_comp_eqToHom_iff]
      exact (congr_arg_heq (fun t ↦ t ◁ α.dual.mk) (swapPath_id _)).trans
        (by simp)
  | comp_whiskerLeft p q α => exact Raw.dual_comp_whiskerLeft p q α
  | id_whiskerRight p q => simp [Raw.dual, Raw.mk_cast]
  | comp_whiskerRight α β p => simp [Raw.dual, Raw.mk_cast]
  | whiskerRight_id α =>
      apply eq_of_heq
      simp only [Raw.dual, Raw.dual_cast, Raw.mk_cast, Raw.mk_whiskerRight,
        eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff,
        heq_comp_eqToHom_iff]
      exact (congr_arg_heq (fun t ↦ α.dual.mk ▷ t) (swapPath_id _)).trans (by simp)
  | whiskerRight_comp α p q => exact Raw.dual_whiskerRight_comp α p q
  | whisker_assoc p α q =>
      apply eq_of_heq
      simp [Raw.dual, Raw.dual_cast, Raw.mk_cast, eqToHom_whiskerRight, Category.assoc]
  | exchange α β =>
      simp only [Raw.dual, Raw.mk_cast, Raw.mk_comp, Raw.mk_whiskerLeft,
        Raw.mk_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      congr 1
      simp only [← Category.assoc]
      rw [← whisker_exchange]
  | left_triangle =>
      exact Quot.sound Rel.right_triangle
  | right_triangle =>
      exact Quot.sound Rel.left_triangle

/-- Reverse a 2-cell and exchange the two generating objects and arrows. -/
def dualCell {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    swapPath q ⟶ swapPath p :=
  Quot.lift (fun α : Raw p q ↦ α.dual.mk) (fun _ _ h ↦ Rel.dual_sound h) α

private theorem dualCell_mk {a b : WalkingAdjunction} {p q : a ⟶ b} (α : Raw p q) :
    dualCell α.mk = α.dual.mk := (rfl)

@[simp]
theorem dualCell_id {a b : WalkingAdjunction} (p : a ⟶ b) :
    dualCell (𝟙 p) = 𝟙 (swapPath p) := (rfl)

/-- Reversing an equality transport gives the reversed transport on swapped paths. -/
@[simp]
theorem dualCell_eqToHom {a b : WalkingAdjunction} {p q : a ⟶ b} (h : p = q) :
    dualCell (eqToHom h) = eqToHom (congrArg swapPath h.symm) := by
  subst h
  exact dualCell_id p

@[simp]
theorem dualCell_comp {a b : WalkingAdjunction} {p q r : a ⟶ b}
    (α : p ⟶ q) (β : q ⟶ r) : dualCell (α ≫ β) = dualCell β ≫ dualCell α := by
  induction α using Quot.ind with
  | _ α => induction β using Quot.ind with
    | _ β => rfl

@[simp]
theorem dualCell_unit : dualCell unit = counit := by
  rw [← Raw.mk_unit, dualCell_mk]
  exact Raw.mk_counit

@[simp]
theorem dualCell_counit : dualCell counit = unit := by
  rw [← Raw.mk_counit, dualCell_mk]
  exact Raw.mk_unit

/-- Cell reversal commutes with left whiskering, with the path comparison transports. -/
@[simp]
theorem dualCell_whiskerLeft {a b c : WalkingAdjunction} (p : a ⟶ b)
    {q r : b ⟶ c} (α : q ⟶ r) :
    dualCell (p ◁ α) = eqToHom (swapPath_comp p r) ≫
      swapPath p ◁ dualCell α ≫ eqToHom (swapPath_comp p q).symm := by
  induction α using Quot.ind with
  | _ α => exact Raw.mk_cast _ _ _

/-- Cell reversal commutes with right whiskering, with the path comparison transports. -/
@[simp]
theorem dualCell_whiskerRight {a b c : WalkingAdjunction} {p q : a ⟶ b}
    (α : p ⟶ q) (r : b ⟶ c) :
    dualCell (α ▷ r) = eqToHom (swapPath_comp q r) ≫
      dualCell α ▷ swapPath r ≫ eqToHom (swapPath_comp p r).symm := by
  induction α using Quot.ind with
  | _ α => exact Raw.mk_cast _ _ _

/-- Cell reversal commutes with double whiskering up to boundary equality. -/
theorem dualCell_whiskerLeft_whiskerRight_heq {a b c d : WalkingAdjunction}
    (l : a ⟶ b) {u v : b ⟶ c} (α : u ⟶ v) (r : c ⟶ d) :
    dualCell ((l ◁ α) ▷ r) ≍ (swapPath l ◁ dualCell α) ▷ swapPath r := by
  rw [dualCell_whiskerRight, dualCell_whiskerLeft]
  simp only [Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

private theorem Raw.cast_heq {a b : WalkingAdjunction} {p p' q q' : a ⟶ b}
    (hp : p = p') (hq : q = q') (α : Raw p q) : HEq (α.cast hp hq) α := by
  subst hp hq
  rfl

private theorem Raw.dual_dual {a b : WalkingAdjunction} {p q : a ⟶ b} (α : Raw p q) :
    HEq α.dual.dual α := by
  induction α with
  | id p =>
      dsimp only [Raw.dual]
      congr! <;> first | exact swap_swap _ | exact swapPath_swapPath _
  | unit => rfl
  | counit => rfl
  | comp α β ihα ihβ =>
      simp only [Raw.dual]
      congr! <;> first | exact swap_swap _ | exact swapPath_swapPath _
  | whiskerLeft p α ih =>
      simp only [Raw.dual, Raw.dual_cast]
      refine (Raw.cast_heq _ _ _).trans ?_
      refine (Raw.cast_heq _ _ _).trans ?_
      congr! <;> first | exact swap_swap _ | exact swapPath_swapPath _
  | whiskerRight α p ih =>
      simp only [Raw.dual, Raw.dual_cast]
      refine (Raw.cast_heq _ _ _).trans ?_
      refine (Raw.cast_heq _ _ _).trans ?_
      congr! <;> first | exact swap_swap _ | exact swapPath_swapPath _

/-- Reversing cells twice recovers the full cell, including its boundary transports. -/
private theorem dualCell_dualCell {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    HEq (dualCell (dualCell α)) α := by
  induction α using Quot.ind with
  | _ α =>
      erw [dualCell_mk]
      dsimp only [Raw.mk]
      congr! <;> first
        | exact swap_swap _
        | exact swapPath_swapPath _
        | exact Raw.dual_dual _

/-- The functor reversing cells and exchanging the endpoints of a hom-category.
Its object and map fields compute for the dependent formulas of ordinal interpretations. -/
@[expose]
def dualHom (a b : WalkingAdjunction) : (a ⟶ b) ⥤ (swap a ⟶ swap b)ᵒᵖ where
  obj p := Opposite.op (swapPath p)
  map α := (dualCell α).op
  map_id p := by simp
  map_comp α β := by simp

@[simp]
theorem dualHom_obj (a b : WalkingAdjunction) (p : a ⟶ b) :
    (dualHom a b).obj p = Opposite.op (swapPath p) := (rfl)

@[simp]
theorem dualHom_map {a b : WalkingAdjunction} {p q : a ⟶ b} (α : p ⟶ q) :
    (dualHom a b).map α = eqToHom (dualHom_obj a b p) ≫
      (dualCell α).op ≫ eqToHom (dualHom_obj a b q).symm := by
  dsimp only [dualHom]
  erw [eqToHom_refl]
  simp

/-- Cell reversal intertwines postcomposition with opposite postcomposition by the
exchanged path. -/
theorem postcomp_comp_dualHom {a b c : WalkingAdjunction} (r : b ⟶ c) :
    postcomp a r ⋙ dualHom a c = dualHom a b ⋙ (postcomp (swap a) (swapPath r)).op := by
  refine CategoryTheory.Functor.ext (fun p ↦ congrArg Opposite.op (swapPath_comp p r)) ?_
  intro p q α
  apply Quiver.Hom.unop_inj
  simp only [Functor.comp_map, Functor.op_map, unop_comp, eqToHom_unop]
  -- Unfold `dualHom` and `postcomp` to reduce both sides to `dualCell` and right whiskering.
  dsimp only [dualHom, postcomp]
  rw [Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op, dualCell_whiskerRight]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  -- Match the opposite `eqToHom` boundary across the swapped endpoint wrapper.
  erw [eqToHom_unop, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- Cell reversal intertwines precomposition with opposite precomposition by the
exchanged path. -/
theorem precomp_comp_dualHom {a b c : WalkingAdjunction} (r : a ⟶ b) :
    precomp c r ⋙ dualHom a c = dualHom b c ⋙ (precomp (swap c) (swapPath r)).op := by
  refine CategoryTheory.Functor.ext (fun p ↦ congrArg Opposite.op (swapPath_comp r p)) ?_
  intro p q α
  apply Quiver.Hom.unop_inj
  simp only [Functor.comp_map, Functor.op_map, unop_comp, eqToHom_unop]
  -- Unfold the reversal and precomposition maps at their arbitrary endpoints.
  dsimp only [dualHom, precomp]
  rw [Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op, dualCell_whiskerLeft]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  -- The opposite boundary transports use the exchanged endpoint instances.
  erw [eqToHom_unop, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- The inverse hom functor, using the same exchange a second time. -/
def dualHomInverse : (a b : WalkingAdjunction) → (swap a ⟶ swap b)ᵒᵖ ⥤ (a ⟶ b)
  | Obj.plus, Obj.plus => (dualHom minus minus).leftOp
  | Obj.plus, Obj.minus => (dualHom minus plus).leftOp
  | Obj.minus, Obj.plus => (dualHom plus minus).leftOp
  | Obj.minus, Obj.minus => (dualHom plus plus).leftOp

/-- On negative endopaths, the inverse reversal is positive reversal with
the opposite moved from the target to the source. -/
theorem dualHomInverse_minus_minus :
    dualHomInverse minus minus = (dualHom plus plus).leftOp := (rfl)

/-- On the positive-to-negative hom-category, inverse cell reversal is
negative-to-positive reversal with the opposite moved to the source. -/
theorem dualHomInverse_plus_minus :
    dualHomInverse plus minus = (dualHom minus plus).leftOp := (rfl)

/-- The inverse exchanges generators again and transports the endpoint involutions. -/
@[simp]
theorem dualHomInverse_obj (a b : WalkingAdjunction) (p : (swap a ⟶ swap b)ᵒᵖ) :
    (dualHomInverse a b).obj p =
      (swapPath (Opposite.unop p)).cast (swap_swap a) (swap_swap b) := by
  cases a <;> cases b <;> rfl

/-- The inverse reverses a cell again, transporting its endpoints and path boundaries. -/
@[simp]
theorem dualHomInverse_map {a b : WalkingAdjunction}
    {p q : (swap a ⟶ swap b)ᵒᵖ} (α : p ⟶ q) :
    (dualHomInverse a b).map α = eqToHom (dualHomInverse_obj a b p) ≫
      cast (by cases a <;> cases b <;> rfl) (dualCell α.unop) ≫
        eqToHom (dualHomInverse_obj a b q).symm := by
  cases a <;> cases b
  all_goals
    -- Fixing the endpoints reduces the transports and opposite wrappers to identities.
    exact ((Category.id_comp (dualCell α.unop ≫ 𝟙 _)).trans (Category.comp_id _)).symm

/-- Exchanging objects and reversing cells is a strict isomorphism on hom-categories.
In particular, the two endomorphism categories are opposite, as are the mixed hom-categories. -/
def homDuality (a b : WalkingAdjunction) : IsoCat (a ⟶ b) (swap a ⟶ swap b)ᵒᵖ where
  functor := dualHom a b
  inverse := dualHomInverse a b
  unit_eq := by
    symm
    refine Functor.hext ?_ ?_
    · intro p
      cases a <;> cases b
      all_goals exact eq_of_heq (swapPath_swapPath p)
    · intro p q α
      cases a <;> cases b
      all_goals exact dualCell_dualCell α
  counit_eq := by
    refine Functor.hext ?_ ?_
    · intro p
      cases a <;> cases b
      all_goals exact congrArg Opposite.op (eq_of_heq (swapPath_swapPath (Opposite.unop p)))
    · rintro ⟨p⟩ ⟨q⟩ ⟨α⟩
      cases a <;> cases b
      all_goals
        -- Unpack the opposite wrappers to apply the cell involution.
        dsimp only [dualHomInverse, dualHom, Functor.comp, Functor.id, Functor.leftOp,
          Quiver.Hom.op, Quiver.Hom.unop]
        congr! <;> first
          | exact eq_of_heq (swapPath_swapPath _)
          | exact dualCell_dualCell α

@[simp]
theorem homDuality_functor (a b : WalkingAdjunction) :
    (homDuality a b).functor = dualHom a b := (rfl)

@[simp]
theorem homDuality_inverse (a b : WalkingAdjunction) :
    (homDuality a b).inverse = dualHomInverse a b := (rfl)

/-- Applying cell reversal after its inverse is the identity functor. -/
@[simp]
theorem dualHomInverse_comp_dualHom (a b : WalkingAdjunction) :
    dualHomInverse a b ⋙ dualHom a b = 𝟭 (swap a ⟶ swap b)ᵒᵖ :=
  (homDuality a b).counit_eq

/-- Applying the inverse of cell reversal after cell reversal is the identity functor. -/
@[simp]
theorem dualHom_comp_dualHomInverse (a b : WalkingAdjunction) :
    dualHom a b ⋙ dualHomInverse a b = 𝟭 (a ⟶ b) :=
  (homDuality a b).unit_eq.symm

/-- Cell reversal is an isomorphism on every walking-adjunction hom-category. -/
instance (a b : WalkingAdjunction) : (dualHom a b).IsIso :=
  (homDuality a b).isIso_functor

end TauCeti.WalkingAdjunction
