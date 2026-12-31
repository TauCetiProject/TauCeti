/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.Data.Fin.Parity
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Open 1-trusses and the augmented simplex category

An *open* 1-truss is one whose two frame-endpoints are regular: both ends of the subdivided
interval are open intervals. An open 1-truss with `k` singular elements is said to have
*length* `k`; it then has `2k + 1` elements, and `k = 0` is the trivial open 1-truss, a single
open interval.

A bordism between open 1-trusses has no singular endpoint to constrain, so singular
determination says that such a bordism is the same thing as a monotone map of the singular
elements. Numbering those elements in frame order therefore identifies the full subcategory of
open objects of `TBord` with the augmented simplex category: the open 1-truss of length `k`
corresponds to the object with `k` elements, and a bordism corresponds to its singular
function.

* `OneTruss.IsOpen`: both frame-endpoints are regular.
* `OneTruss.card_eq_two_mul_card_sing_add_one`: an open 1-truss with `k` singular elements has
  `2k + 1` elements.
* `OneTruss.IsSingFun.of_monotone_of_isOpen`: if the source is open, every frame-monotone map
  of singular elements is a singular function.
* `TBord.Open`: the full subcategory of open objects of `TBord`.
* `TBord.Open.toSimplex`: the functor sending an open 1-truss to the number of its singular
  elements, and a bordism to its singular function.
* `TBord.Open.equivAugmentedSimplexCategory`: this functor is an equivalence.
* `TBord.Open.framePos_regFun_div_two`: under this correspondence the regular function of a
  bordism is the regular dual of its singular function.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Terminology 2.12, and the comparison of open 1-trusses with the augmented simplex category
  in §2.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace OneTruss

variable {T : Type u} {S : Type*} [PartialOrder T] [PartialOrder S]

/-! ### Open 1-trusses -/

/-- A 1-truss is **open** when both of its frame-endpoints are regular. -/
def IsOpen [Fintype T] [Nonempty T] (t : OneTruss T) : Prop :=
  t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg

variable {t : OneTruss T} {s : OneTruss S}

/-- A 1-truss is open if and only if both of its frame-endpoints are regular. -/
@[simp]
lemma isOpen_iff [Fintype T] [Nonempty T] :
    t.IsOpen ↔ t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg :=
  Iff.rfl

/-- An open 1-truss has no singular frame-minimum. -/
lemma notMem_sing_endMin_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMin ∉ t.sing :=
  notMem_sing_iff.2 h.1

/-- An open 1-truss has no singular frame-maximum. -/
lemma notMem_sing_endMax_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMax ∉ t.sing :=
  notMem_sing_iff.2 h.2

/-- No singular element of an open 1-truss is the frame-minimum. -/
lemma not_isMin_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMin (t.toFrame (a : T)) := fun ha =>
  notMem_sing_endMin_of_isOpen h <| (t.isMin_toFrame_iff.1 ha) ▸ a.property

/-- No singular element of an open 1-truss is the frame-maximum. -/
lemma not_isMax_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMax (t.toFrame (a : T)) := fun ha =>
  notMem_sing_endMax_of_isOpen h <| (t.isMax_toFrame_iff.1 ha) ▸ a.property

/-- An open coordinate 1-truss is `𝕋(n, 1)` with `n` odd. -/
lemma coord_isOpen_iff {n : ℕ} {d : Fin 2} [NeZero n] :
    (coord n d).IsOpen ↔ d = 1 ∧ Odd n := by
  have hmin : (coord n d).endMin ∈ (coord n d).reg ↔ d = 1 := by
    rw [mem_reg_iff, coord_dim_endMin]
  have hmax : (coord n d).endMax ∈ (coord n d).reg ↔ ((d : ℕ) + (n - 1)) % 2 = 1 := by
    rw [mem_reg_iff, Fin.ext_iff, val_coord_dim, coord_endMax, Equiv.apply_symm_apply, Fin.val_one]
  refine ⟨fun h => ?_, fun ⟨hd, hn⟩ => ⟨hmin.2 hd, hmax.2 ?_⟩⟩
  · have hd : d = 1 := hmin.1 h.1
    subst hd
    refine ⟨rfl, Nat.odd_iff.2 ?_⟩
    have := hmax.1 h.2
    have hn0 : 0 < n := Nat.pos_of_neZero n
    omega
  · subst hd
    have hn0 : 0 < n := Nat.pos_of_neZero n
    have : n % 2 = 1 := Nat.odd_iff.1 hn
    omega

/-! ### Singular elements of an open 1-truss -/

/-- In an open 1-truss, an element is singular exactly when its frame position is odd. -/
lemma mem_sing_iff_odd_framePos [Fintype T] [Nonempty T] (h : t.IsOpen) {a : T} :
    a ∈ t.sing ↔ Odd (t.framePos (t.toFrame a) : ℕ) := by
  have hdim : t.dim t.endMin = 1 := mem_reg_iff.1 h.1
  rw [mem_sing_iff, ← Fin.val_eq_zero_iff, t.val_dim_eq_add_framePos_mod_two, hdim]
  simp [Nat.odd_iff]
  omega

/-- In an open 1-truss, an element is regular exactly when its frame position is even. -/
lemma mem_reg_iff_even_framePos [Fintype T] [Nonempty T] (h : t.IsOpen) {a : T} :
    a ∈ t.reg ↔ (t.framePos (t.toFrame a) : ℕ) % 2 = 0 := by
  rw [← notMem_sing_iff, t.mem_sing_iff_odd_framePos h, Nat.odd_iff]
  omega

/-- Numbering of the singular elements of an open 1-truss with `2k + 1` elements. -/
@[expose]
noncomputable def openSingEquivFin [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : t.sing ≃ Fin k :=
  { toFun a :=
      Fin.oddFinEquiv k ⟨Fin.cast hk (t.framePos (t.toFrame a.val)),
        (t.mem_sing_iff_odd_framePos h).1 a.property⟩
    invFun i :=
      ⟨t.toFrame.symm (t.framePos.symm (Fin.cast hk.symm ((Fin.oddFinEquiv k).symm i).val)), by
        rw [t.mem_sing_iff_odd_framePos h]
        -- The frame position of the constructed element is `2i + 1`, which is odd.
        simp⟩
    left_inv a := Subtype.ext <| by simp
    right_inv i := by simp }

/-- An open 1-truss with `2k + 1` elements has `k` singular elements. -/
lemma card_sing_of_card_eq [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : Fintype.card t.sing = k := by
  rw [Fintype.card_congr (t.openSingEquivFin h hk), Fintype.card_fin]

/-- An open 1-truss has odd cardinality. -/
lemma odd_card_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) : Odd (Fintype.card T) := by
  have hmax : (t.dim t.endMax : ℕ) = 1 := by
    rw [← Fin.val_one]
    exact congrArg Fin.val (mem_reg_iff.1 h.2)
  have hmin : (t.dim t.endMin : ℕ) = 1 := by
    rw [← Fin.val_one]
    exact congrArg Fin.val (mem_reg_iff.1 h.1)
  have hdim := t.val_dim_eq_add_framePos_mod_two t.endMax
  have hpos : 0 < Fintype.card T := Fintype.card_pos
  have hfp : (t.framePos (t.toFrame t.endMax) : ℕ) = Fintype.card T - 1 := by simp
  rw [hmax, hmin, hfp] at hdim
  rw [Nat.odd_iff]
  omega

/-- An open 1-truss with `k` singular elements has `2k + 1` elements. -/
lemma card_eq_two_mul_card_sing_add_one [Fintype T] [Nonempty T] (h : t.IsOpen) :
    Fintype.card T = 2 * Fintype.card t.sing + 1 := by
  obtain ⟨k, hk⟩ := t.odd_card_of_isOpen h
  have hcard : Fintype.card T = 2 * k + 1 := by omega
  rw [hcard, t.card_sing_of_card_eq h hcard]

/-- The numbering of a singular element of an open 1-truss is half its frame position. -/
@[simp]
lemma openSingEquivFin_val [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) (a : t.sing) :
    (t.openSingEquivFin h hk a : ℕ) = (t.framePos (t.toFrame a.val) : ℕ) / 2 :=
  (rfl)

/-- The numbering of singular elements of an open 1-truss is monotone for the frame order. -/
lemma openSingEquivFin_le_iff [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) {a b : t.sing} :
    t.openSingEquivFin h hk a ≤ t.openSingEquivFin h hk b ↔
      t.toFrame a.val ≤ t.toFrame b.val := by
  have ha : Odd (t.framePos (t.toFrame a.val) : ℕ) := (t.mem_sing_iff_odd_framePos h).1 a.property
  have hb : Odd (t.framePos (t.toFrame b.val) : ℕ) := (t.mem_sing_iff_odd_framePos h).1 b.property
  rw [Fin.le_iff_val_le_val, openSingEquivFin_val, openSingEquivFin_val, ← t.framePos.le_iff_le,
    Fin.le_iff_val_le_val]
  rw [Nat.odd_iff] at ha hb
  omega

/-! ### Singular functions from an open 1-truss -/

/-- If the source is open, a frame-monotone map of singular elements is a singular function:
there is no singular endpoint to constrain. -/
lemma IsSingFun.of_monotone_of_isOpen [Fintype T] [Nonempty T] (ht : t.IsOpen)
    {f : t.sing → s.sing}
    (hf : ∀ ⦃a b : t.sing⦄, t.toFrame (a : T) ≤ t.toFrame (b : T) →
      s.toFrame (f a : S) ≤ s.toFrame (f b : S)) :
    t.IsSingFun s f where
  mono := hf
  isMin _ ha := (not_isMin_toFrame_of_mem_sing_of_isOpen ht ha).elim
  isMax _ ha := (not_isMax_toFrame_of_mem_sing_of_isOpen ht ha).elim

/-- If the source is open, a singular function is exactly a frame-monotone map of singular
elements. -/
lemma isSingFun_iff_monotone_of_isOpen [Fintype T] [Nonempty T] (ht : t.IsOpen)
    {f : t.sing → s.sing} :
    t.IsSingFun s f ↔
      ∀ ⦃a b : t.sing⦄, t.toFrame (a : T) ≤ t.toFrame (b : T) →
        s.toFrame (f a : S) ≤ s.toFrame (f b : S) :=
  ⟨fun hf => hf.mono, IsSingFun.of_monotone_of_isOpen ht⟩

end OneTruss

/-! ### The open subcategory of `TBord` -/

namespace TBord

open OneTruss

/-- An object of `TBord` is open when its underlying 1-truss is open. -/
def IsOpen (X : TBord) : Prop :=
  X.truss.IsOpen

/-- An object of `TBord` is open if and only if its first element is regular and it has an
odd number of elements. -/
lemma isOpen_iff (X : TBord) : X.IsOpen ↔ X.dim = 1 ∧ Odd X.card :=
  coord_isOpen_iff

/-- The open 1-truss of length `k`: the coordinate 1-truss `𝕋(2k + 1, 1)`. -/
@[expose]
def openOfCard (k : ℕ) : TBord :=
  ⟨2 * k + 1, 1, Nat.succ_ne_zero _⟩

@[simp]
lemma openOfCard_card (k : ℕ) : (openOfCard k).card = 2 * k + 1 :=
  (rfl)

@[simp]
lemma openOfCard_dim (k : ℕ) : (openOfCard k).dim = 1 :=
  (rfl)

/-- The coordinate 1-truss `𝕋(2k + 1, 1)` is open. -/
lemma isOpen_openOfCard (k : ℕ) : (openOfCard k).IsOpen :=
  (isOpen_iff _).2 ⟨rfl, odd_two_mul_add_one _⟩

/-- The open 1-truss of length `0` is the trivial open 1-truss. -/
lemma openOfCard_zero : openOfCard 0 = trivialOpen :=
  TBord.ext ((openOfCard_card 0).trans trivialOpen_card.symm)
    ((openOfCard_dim 0).trans trivialOpen_dim.symm)

/-- The length of an object of `TBord`: the number of its singular elements. For an open
object this is the length of the corresponding open 1-truss. -/
noncomputable def length (X : TBord) : ℕ :=
  Fintype.card X.truss.sing

@[simp]
lemma length_eq (X : TBord) : length X = Fintype.card X.truss.sing :=
  (rfl)

/-- The open 1-truss `𝕋(2k + 1, 1)` has length `k`. -/
lemma length_openOfCard (k : ℕ) : length (openOfCard k) = k := by
  have h : Fintype.card (openOfCard k).Carrier = 2 * k + 1 := Coord.card
  simpa [length] using (openOfCard k).truss.card_sing_of_card_eq (isOpen_openOfCard k) h

/-- An open object of `TBord` of length `k` has `2k + 1` elements. -/
lemma card_eq_two_mul_length_add_one {X : TBord} (h : X.IsOpen) :
    X.card = 2 * length X + 1 := by
  simpa [length, Coord.card] using X.truss.card_eq_two_mul_card_sing_add_one h

/-- The first element of an open object of `TBord` is regular. -/
lemma dim_eq_one_of_isOpen {X : TBord} (h : X.IsOpen) : X.dim = 1 :=
  ((isOpen_iff X).1 h).1

/-- An open object of `TBord` is the open 1-truss of its length. -/
lemma eq_openOfCard_length {X : TBord} (h : X.IsOpen) : X = openOfCard (length X) :=
  TBord.ext (card_eq_two_mul_length_add_one h) (dim_eq_one_of_isOpen h)

/-- The carrier of an open object of `TBord` of length `k` has `2k + 1` elements. -/
lemma card_carrier_eq_two_mul_length_add_one {X : TBord} (h : X.IsOpen) :
    Fintype.card X.Carrier = 2 * length X + 1 := by
  rw [Coord.card, card_eq_two_mul_length_add_one h]

/-- The open objects of `TBord`. -/
def openProperty : ObjectProperty TBord :=
  IsOpen

/-- Membership in the open objects of `TBord`. -/
@[simp]
lemma openProperty_iff (X : TBord) : openProperty X ↔ X.IsOpen :=
  Iff.rfl

/-- The full subcategory of open 1-trusses in `TBord`. -/
abbrev Open : Type :=
  openProperty.FullSubcategory

namespace Open

/-- The open 1-truss of length `k`, as an object of the open subcategory. -/
def ofLength (k : ℕ) : Open :=
  ⟨openOfCard k, isOpen_openOfCard k⟩

/-- The open 1-truss of length `k`, as an object of the open subcategory, is `openOfCard k`. -/
lemma ofLength_def (k : ℕ) : ofLength k = ⟨openOfCard k, isOpen_openOfCard k⟩ :=
  (rfl)

@[simp]
lemma ofLength_obj (k : ℕ) : (ofLength k).obj = openOfCard k :=
  (rfl)

lemma length_ofLength (k : ℕ) : length (ofLength k).obj = k :=
  length_openOfCard k

/-- Numbering of the singular elements of an open object of `TBord`. -/
noncomputable def singEquivFin (X : Open) : X.obj.truss.sing ≃ Fin (length X.obj) :=
  X.obj.truss.openSingEquivFin X.property (card_carrier_eq_two_mul_length_add_one X.property)

/-- The numbering of the singular elements of an open object of `TBord` is the numbering of the
underlying open 1-truss. -/
lemma singEquivFin_def (X : Open) :
    singEquivFin X =
      X.obj.truss.openSingEquivFin X.property (card_carrier_eq_two_mul_length_add_one X.property) :=
  (rfl)

/-- The numbering of the singular elements of an open object of `TBord` reflects and preserves the
frame order. -/
lemma singEquivFin_le_iff (X : Open) {a b : X.obj.truss.sing} :
    singEquivFin X a ≤ singEquivFin X b ↔
      X.obj.truss.toFrame a.val ≤ X.obj.truss.toFrame b.val :=
  X.obj.truss.openSingEquivFin_le_iff X.property _

/-- The numbering of a singular element of an open object of `TBord` is half its frame
position. -/
@[simp]
lemma singEquivFin_val (X : Open) (a : X.obj.truss.sing) :
    (singEquivFin X a : ℕ) = (X.obj.truss.framePos (X.obj.truss.toFrame a.val) : ℕ) / 2 :=
  X.obj.truss.openSingEquivFin_val X.property _ a

/-- The monotone map of finite ordinals underlying a bordism of open 1-trusses. -/
noncomputable def singOrderHom {X Y : Open} (f : X ⟶ Y) :
    Fin (length X.obj) →o Fin (length Y.obj) where
  toFun i :=
    singEquivFin Y (f.hom.isBordism.singFun ((singEquivFin X).symm i))
  monotone' i j hij := by
    refine (singEquivFin_le_iff Y).2 ?_
    refine f.hom.isBordism.isSingFun.mono ?_
    exact (singEquivFin_le_iff X).1 (by simpa using hij)

@[simp]
lemma singOrderHom_apply {X Y : Open} (f : X ⟶ Y) (a : X.obj.truss.sing) :
    singOrderHom f (singEquivFin X a) =
      singEquivFin Y (f.hom.isBordism.singFun a) :=
  congrArg (singEquivFin Y) (congrArg f.hom.isBordism.singFun
    ((singEquivFin X).symm_apply_apply a))

/-- The monotone map underlying a bordism of open 1-trusses, evaluated at an arbitrary index. -/
lemma singOrderHom_apply_index {X Y : Open} (f : X ⟶ Y) (i : Fin (length X.obj)) :
    singOrderHom f i =
      singEquivFin Y (f.hom.isBordism.singFun ((singEquivFin X).symm i)) :=
  -- This is the defining function of `singOrderHom`.
  (rfl)

/-- The singular function of a bordism of open 1-trusses recovered from its monotone map of
finite ordinals. -/
lemma singFun_eq_of_singOrderHom {X Y : Open} (f : X ⟶ Y) (a : X.obj.truss.sing) :
    f.hom.isBordism.singFun a =
      (singEquivFin Y).symm (singOrderHom f (singEquivFin X a)) := by
  simp [singOrderHom_apply]

/-- The singular function of an open 1-truss determined by a monotone map of finite ordinals. -/
@[expose]
noncomputable def singFunOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) : X.obj.truss.sing → Y.obj.truss.sing :=
  fun a => (singEquivFin Y).symm (g (singEquivFin X a))

/-- The map of singular elements induced by a monotone map of finite ordinals is a singular function
when the source is open. -/
lemma isSingFun_singFunOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) :
    X.obj.truss.IsSingFun Y.obj.truss (singFunOfSingOrderHom g) :=
  IsSingFun.of_monotone_of_isOpen X.property fun {_ _} hab =>
    (singEquivFin_le_iff Y).1 <| by
      simpa [singFunOfSingOrderHom] using g.mono ((singEquivFin_le_iff X).2 hab)

/-- A monotone map of finite ordinals determines a bordism of the corresponding open
1-trusses. -/
@[expose]
noncomputable def homOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) : X ⟶ Y :=
  ObjectProperty.homMk ⟨_, (isSingFun_singFunOfSingOrderHom g).isBordism⟩

/-- The bordism induced by a monotone map of finite ordinals has the corresponding singular
function. -/
lemma singFun_homOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) (a : X.obj.truss.sing) :
    (homOfSingOrderHom g).hom.isBordism.singFun a =
      (singEquivFin Y).symm (g (singEquivFin X a)) :=
  congrFun (isSingFun_singFunOfSingOrderHom g).singFun_isBordism a

/-- Every monotone map of finite ordinals is the map underlying the bordism it induces. -/
@[simp]
lemma singOrderHom_homOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) :
    singOrderHom (homOfSingOrderHom g) = g := by
  ext i
  simp [singOrderHom, singFun_homOfSingOrderHom]

/-- A bordism of open 1-trusses is recovered from its monotone map of finite ordinals. -/
@[simp]
lemma homOfSingOrderHom_singOrderHom {X Y : Open} (f : X ⟶ Y) :
    homOfSingOrderHom (singOrderHom f) = f := by
  refine ObjectProperty.hom_ext _ (Hom.ext_singFun ?_)
  ext a
  rw [singFun_homOfSingOrderHom, ← singFun_eq_of_singOrderHom]

/-- The identity bordism induces the identity map of finite ordinals. -/
@[simp]
lemma singOrderHom_id (X : Open) : singOrderHom (𝟙 X) = OrderHom.id := by
  ext i
  rw [singOrderHom_apply_index, ObjectProperty.FullSubcategory.id_hom, singFun_id, id_eq,
    Equiv.apply_symm_apply, OrderHom.id_coe, id_eq]

/-- The monotone map of a composite of bordisms is the composite of their monotone maps. -/
@[simp]
lemma singOrderHom_comp {X Y Z : Open} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singOrderHom (f ≫ g) = (singOrderHom g).comp (singOrderHom f) := by
  ext i
  rw [singOrderHom_apply_index, ObjectProperty.FullSubcategory.comp_hom, singFun_comp,
    Function.comp_apply, OrderHom.comp_coe, Function.comp_apply, singOrderHom_apply_index,
    singOrderHom_apply_index, Equiv.symm_apply_apply]

/-- The functor sending an open 1-truss of length `k` to the object of the augmented simplex
category with `k` elements, and a bordism to its singular function. -/
@[expose]
noncomputable def toSimplex : Open ⥤ _root_.AugmentedSimplexCategory where
  obj X := TauCeti.AugmentedSimplexCategory.ofCard (length X.obj)
  map f := TauCeti.AugmentedSimplexCategory.homOfOrderHom (singOrderHom f)
  map_id X := by
    refine _root_.AugmentedSimplexCategory.hom_ext ?_
    ext i
    rw [TauCeti.AugmentedSimplexCategory.toOrderHom_homOfOrderHom_apply, singOrderHom_id,
      _root_.AugmentedSimplexCategory.toOrderHom_id]
    simp
  map_comp {X Y Z} f g := by
    rw [singOrderHom_comp]
    exact TauCeti.AugmentedSimplexCategory.homOfOrderHom_comp (singOrderHom f) (singOrderHom g)

@[simp]
lemma toSimplex_obj (X : Open) :
    toSimplex.obj X = TauCeti.AugmentedSimplexCategory.ofCard (length X.obj) :=
  (rfl)

/-- The functor to the augmented simplex category sends a bordism to the morphism given by its
singular function. -/
@[simp]
lemma toSimplex_map_eq {X Y : Open} (f : X ⟶ Y) :
    toSimplex.map f = TauCeti.AugmentedSimplexCategory.homOfOrderHom (singOrderHom f) :=
  (rfl)

/-- The open 1-truss of length equal to the cardinality of an augmented ordinal is sent to that
augmented ordinal. -/
lemma toSimplex_obj_ofLength (Y : _root_.AugmentedSimplexCategory) :
    toSimplex.obj (ofLength (_root_.AugmentedSimplexCategory.card Y)) = Y := by
  rw [toSimplex_obj, length_ofLength, _root_.AugmentedSimplexCategory.ofCard_card]

instance : toSimplex.Faithful where
  map_injective {X Y} f g h := by
    have := congrArg _root_.AugmentedSimplexCategory.toOrderHom h
    rw [toSimplex_map_eq, toSimplex_map_eq] at this
    have hfg : singOrderHom f = singOrderHom g := by
      ext i
      have hf := TauCeti.AugmentedSimplexCategory.toOrderHom_homOfOrderHom_apply (singOrderHom f)
        (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm i)
      have hg := TauCeti.AugmentedSimplexCategory.toOrderHom_homOfOrderHom_apply (singOrderHom g)
        (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm i)
      have := congrArg (fun φ => (φ (Fin.cast
        (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm i) : ℕ)) this
      simp only [Fin.cast_cast, Fin.cast_eq_self] at hf hg
      exact hf.symm.trans (this.trans hg)
    rw [← homOfSingOrderHom_singOrderHom f, ← homOfSingOrderHom_singOrderHom g, hfg]

instance : toSimplex.Full where
  map_surjective {X Y} φ := by
    refine ⟨homOfSingOrderHom (X := X) (Y := Y) ?_, ?_⟩
    · exact
        { toFun i :=
            Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length Y.obj))
              (_root_.AugmentedSimplexCategory.toOrderHom φ
                (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm i))
          monotone' := fun {_ _} hij =>
            (Fin.cast_le_cast
              (eq := TauCeti.AugmentedSimplexCategory.card_ofCard (length Y.obj))).2
              ((_root_.AugmentedSimplexCategory.toOrderHom φ).monotone
                ((Fin.cast_le_cast
                  (eq := (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm)).2
                  hij)) }
    · refine _root_.AugmentedSimplexCategory.hom_ext ?_
      ext i
      erw [toSimplex_map_eq, TauCeti.AugmentedSimplexCategory.toOrderHom_homOfOrderHom_apply,
        singOrderHom_homOfSingOrderHom]
      -- `toSimplex.obj` is not unfolded at implicit transparency, so the casts must be cancelled
      -- after stating the numerical equality explicitly.
      change
        (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length Y.obj))
            (_root_.AugmentedSimplexCategory.toOrderHom φ
              (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)).symm
                (Fin.cast (TauCeti.AugmentedSimplexCategory.card_ofCard (length X.obj)) i))) :
          ℕ) =
          (_root_.AugmentedSimplexCategory.toOrderHom φ i : ℕ)
      erw [Fin.val_cast, Fin.cast_cast, Fin.cast_eq_self]

instance : toSimplex.EssSurj where
  mem_essImage Y :=
    ⟨ofLength (_root_.AugmentedSimplexCategory.card Y),
      ⟨eqToIso (toSimplex_obj_ofLength Y)⟩⟩

instance : toSimplex.IsEquivalence where

/-- **Open 1-trusses and the augmented simplex category.** Sending an open 1-truss of length
`k` to the object with `k` elements, and a bordism to its singular function, is an equivalence
of categories. -/
@[expose]
noncomputable def equivAugmentedSimplexCategory :
    Open ≌ _root_.AugmentedSimplexCategory :=
  toSimplex.asEquivalence

/-- The forward functor of the equivalence is `toSimplex`. -/
@[simp]
lemma equivAugmentedSimplexCategory_functor :
    equivAugmentedSimplexCategory.functor = toSimplex :=
  -- `Functor.asEquivalence` has the original functor as its forward functor by definition.
  (rfl)

/-! ### The regular function -/

/-- For a bordism between open 1-trusses, the regular function is the regular dual of the singular
function. Regular elements are numbered by half their frame position: if `b` is the `m`-th
regular element of the target, the index of the regular element related to `b` is the number of
singular elements of the source whose image under the singular function has index less than `m`. -/
theorem framePos_regFun_div_two {X Y : Open} (f : X ⟶ Y) (b : Y.obj.truss.reg) :
    (X.obj.truss.framePos
        (X.obj.truss.toFrame (f.hom.isBordism.regFun b : X.obj.Carrier)) : ℕ) / 2 =
      (Finset.univ.filter fun i : Fin (length X.obj) =>
        ((singOrderHom f i : Fin (length Y.obj)) : ℕ) <
          (Y.obj.truss.framePos (Y.obj.truss.toFrame (b : Y.obj.Carrier)) : ℕ) / 2).card := by
  have hrel : X.obj.truss.singRel Y.obj.truss f.hom.isBordism.singFun
      (f.hom.isBordism.regFun b) b :=
    f.hom.isBordism.rel_iff_singRel.1 (f.hom.isBordism.rel_regFun b)
  have ha := (X.obj.truss.mem_reg_iff_even_framePos X.property).1
    (f.hom.isBordism.regFun b).property
  have hb := (Y.obj.truss.mem_reg_iff_even_framePos Y.property).1 b.property
  have hbound :
      (X.obj.truss.framePos
        (X.obj.truss.toFrame (f.hom.isBordism.regFun b : X.obj.Carrier)) : ℕ) / 2 ≤
        length X.obj := by
    have _hlt := (X.obj.truss.framePos
      (X.obj.truss.toFrame (f.hom.isBordism.regFun b : X.obj.Carrier))).isLt
    have hc := card_carrier_eq_two_mul_length_add_one X.property
    omega
  rw [← min_eq_right hbound, ← Fin.card_filter_val_lt (n := length X.obj)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨c, rfl⟩ := (singEquivFin X).surjective i
  rw [singOrderHom_apply, singEquivFin_val, singEquivFin_val]
  have hco := Nat.odd_iff.1
    ((X.obj.truss.mem_sing_iff_odd_framePos X.property).1 c.property)
  have hfco := Nat.odd_iff.1
    ((Y.obj.truss.mem_sing_iff_odd_framePos Y.property).1
      (f.hom.isBordism.singFun c).property)
  have h := singRel_iff.1 hrel c
  simp only [← X.obj.truss.framePos.le_iff_le, ← Y.obj.truss.framePos.le_iff_le,
    Fin.le_iff_val_le_val] at h
  constructor <;> intro hi <;> omega

/-- There is no bordism from the open 1-truss of length `1` to the open 1-truss of length
`0`: its singular function would be a map from a nonempty set to the empty set. -/
lemma isEmpty_hom_ofLength_one_zero : IsEmpty (ofLength 1 ⟶ ofLength 0) :=
  ⟨fun f =>
    (Fin.cast (length_ofLength 0) (singOrderHom f (Fin.cast (length_ofLength 1).symm 0))).elim0⟩

/-- There is a unique bordism from the open 1-truss of length `0` to the open 1-truss of
length `1`. -/
noncomputable instance uniqueHomOfLengthZeroOne : Unique (ofLength 0 ⟶ ofLength 1) where
  default :=
    homOfSingOrderHom
      { toFun i := (Fin.cast (length_ofLength 0) i).elim0
        monotone' i := (Fin.cast (length_ofLength 0) i).elim0 }
  uniq f := by
    rw [← homOfSingOrderHom_singOrderHom f]
    congr 1
    ext i
    exact (Fin.cast (length_ofLength 0) i).elim0

end Open

end TBord

end TauCeti
