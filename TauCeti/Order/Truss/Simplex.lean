/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.CutDuality
public import Mathlib.CategoryTheory.Equivalence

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

* `TBord.Open.toAugmentedSimplexCategory`: the functor sending an open 1-truss to the number of
  its singular elements, and a bordism to its singular function.
* `TBord.Open.equivAugmentedSimplexCategory`: this functor is an equivalence.
* `TBord.Open.framePos_regFun_div_two`: under this correspondence the regular function of a
  bordism is the regular dual of its singular function, in the sense of Wraith's equivalence
  `Δ₊ ≃ Δ₌ᵒᵖ`.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Terminology 2.12, and the comparison of open 1-trusses with the augmented simplex category
  in §2.4.
* L. Heidemann, D. Reutter and J. Vicary, *Zigzag normalisation for associative n-categories*,
  LICS 2022, arXiv:2205.08952, §2: the regular dual of a monotone map (Wraith's equivalence
  `Δ₊ ≃ Δ₌ᵒᵖ`).
-/

public section

open CategoryTheory

namespace TauCeti

namespace TBord

open OneTruss

namespace Open

/-- Numbering of the singular elements of an open object of `TBord`. -/
noncomputable def singEquivFin (X : Open) : X.obj.truss.sing ≃ Fin (length X.obj) :=
  X.obj.truss.openSingEquivFin (isOpen_truss X)
    (card_carrier_eq_two_mul_length_add_one X.property)

/-- The numbering of the singular elements of an open object of `TBord` reflects and preserves the
frame order. -/
lemma singEquivFin_le_iff (X : Open) {a b : X.obj.truss.sing} :
    singEquivFin X a ≤ singEquivFin X b ↔
      X.obj.truss.toFrame a.val ≤ X.obj.truss.toFrame b.val :=
  X.obj.truss.openSingEquivFin_le_iff (isOpen_truss X) _

/-- The numbering of a singular element of an open object of `TBord` is half its frame
position. -/
@[simp]
lemma singEquivFin_val (X : Open) (a : X.obj.truss.sing) :
    (singEquivFin X a : ℕ) = (X.obj.truss.framePos (X.obj.truss.toFrame a.val) : ℕ) / 2 :=
  X.obj.truss.openSingEquivFin_val (isOpen_truss X) _ a

/-- The `i`-th singular element of an open object of `TBord` has frame position `2i + 1`. -/
lemma framePos_singEquivFin_symm (X : Open) (i : Fin (length X.obj)) :
    (X.obj.truss.framePos
      (X.obj.truss.toFrame ((singEquivFin X).symm i).val) : ℕ) = 2 * i + 1 :=
  X.obj.truss.framePos_openSingEquivFin_symm (isOpen_truss X) _ i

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
lemma singOrderHom_singEquivFin {X Y : Open} (f : X ⟶ Y) (a : X.obj.truss.sing) :
    singOrderHom f (singEquivFin X a) =
      singEquivFin Y (f.hom.isBordism.singFun a) :=
  congrArg (singEquivFin Y) (congrArg f.hom.isBordism.singFun
    ((singEquivFin X).symm_apply_apply a))

/-- The monotone map underlying a bordism of open 1-trusses, evaluated at an arbitrary index. -/
lemma singOrderHom_apply {X Y : Open} (f : X ⟶ Y) (i : Fin (length X.obj)) :
    singOrderHom f i =
      singEquivFin Y (f.hom.isBordism.singFun ((singEquivFin X).symm i)) :=
  -- This is the defining function of `singOrderHom`.
  (rfl)

/-- The singular function of a bordism of open 1-trusses recovered from its monotone map of
finite ordinals. -/
lemma singFun_eq_singEquivFin_symm_singOrderHom {X Y : Open} (f : X ⟶ Y) (a : X.obj.truss.sing) :
    f.hom.isBordism.singFun a =
      (singEquivFin Y).symm (singOrderHom f (singEquivFin X a)) := by
  simp [singOrderHom_singEquivFin]

/-- The singular function of an open 1-truss determined by a monotone map of finite ordinals. -/
private noncomputable def singFunOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) : X.obj.truss.sing → Y.obj.truss.sing :=
  fun a => (singEquivFin Y).symm (g (singEquivFin X a))

/-- The map of singular elements induced by a monotone map of finite ordinals is a singular function
when the source is open. -/
private lemma isSingFun_singFunOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) :
    X.obj.truss.IsSingFun Y.obj.truss (singFunOfSingOrderHom g) :=
  IsSingFun.of_monotone_of_isOpen (isOpen_truss X) fun {_ _} hab =>
    (singEquivFin_le_iff Y).1 <| by
      simpa [singFunOfSingOrderHom] using g.mono ((singEquivFin_le_iff X).2 hab)

/-- A monotone map of finite ordinals determines a bordism of the corresponding open
1-trusses. -/
noncomputable def homOfSingOrderHom {X Y : Open}
    (g : Fin (length X.obj) →o Fin (length Y.obj)) : X ⟶ Y :=
  ObjectProperty.homMk ⟨_, (isSingFun_singFunOfSingOrderHom g).isBordism⟩

/-- The bordism induced by a monotone map of finite ordinals has the corresponding singular
function. -/
@[simp]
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
  simp [singOrderHom]

/-- A bordism of open 1-trusses is recovered from its monotone map of finite ordinals. -/
@[simp]
lemma homOfSingOrderHom_singOrderHom {X Y : Open} (f : X ⟶ Y) :
    homOfSingOrderHom (singOrderHom f) = f := by
  refine ObjectProperty.hom_ext _ (Hom.ext_singFun ?_)
  ext a
  rw [singFun_homOfSingOrderHom, ← singFun_eq_singEquivFin_symm_singOrderHom]

/-- The identity bordism induces the identity map of finite ordinals. -/
@[simp]
lemma singOrderHom_id (X : Open) : singOrderHom (𝟙 X) = OrderHom.id := by
  ext i
  simp [singOrderHom_apply]

/-- The monotone map of a composite of bordisms is the composite of their monotone maps. -/
@[simp]
lemma singOrderHom_comp {X Y Z : Open} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singOrderHom (f ≫ g) = (singOrderHom g).comp (singOrderHom f) := by
  ext i
  simp [singOrderHom_apply, singFun_comp]

/-- The functor sending an open 1-truss of length `k` to the object of the augmented simplex
category with `k` elements, and a bordism to its singular function. -/
@[expose]
noncomputable def toAugmentedSimplexCategory : Open ⥤ _root_.AugmentedSimplexCategory where
  obj X := TauCeti.AugmentedSimplexCategory.ofCard (length X.obj)
  map f := TauCeti.AugmentedSimplexCategory.homOfOrderHom (singOrderHom f)
  map_id X := by
    rw [singOrderHom_id]
    exact TauCeti.AugmentedSimplexCategory.homOfOrderHom_id _
  map_comp {X Y Z} f g := by
    rw [singOrderHom_comp]
    exact TauCeti.AugmentedSimplexCategory.homOfOrderHom_comp (singOrderHom f) (singOrderHom g)

@[simp]
lemma toAugmentedSimplexCategory_obj (X : Open) :
    toAugmentedSimplexCategory.obj X = TauCeti.AugmentedSimplexCategory.ofCard (length X.obj) :=
  (rfl)

/-- The functor to the augmented simplex category sends a bordism to the morphism given by its
singular function. -/
@[simp]
lemma toAugmentedSimplexCategory_map {X Y : Open} (f : X ⟶ Y) :
    toAugmentedSimplexCategory.map f =
      TauCeti.AugmentedSimplexCategory.homOfOrderHom (singOrderHom f) :=
  (rfl)

/-- The open 1-truss of length equal to the cardinality of an augmented ordinal is sent to that
augmented ordinal. -/
lemma toAugmentedSimplexCategory_obj_ofLength (Y : _root_.AugmentedSimplexCategory) :
    toAugmentedSimplexCategory.obj (ofLength (_root_.AugmentedSimplexCategory.card Y)) = Y := by
  rw [toAugmentedSimplexCategory_obj, length_ofLength, _root_.AugmentedSimplexCategory.ofCard_card]

instance : toAugmentedSimplexCategory.Faithful where
  map_injective {X Y} f g h := by
    let e := TauCeti.AugmentedSimplexCategory.homEquivOrderHom (length X.obj) (length Y.obj)
    have key (k : X ⟶ Y) : e (toAugmentedSimplexCategory.map k) = singOrderHom k := by
      rw [toAugmentedSimplexCategory_map,
        ← TauCeti.AugmentedSimplexCategory.homEquivOrderHom_symm_apply]
      exact e.apply_symm_apply _
    have hfg : singOrderHom f = singOrderHom g := by
      rw [← key f, ← key g, h]
    rw [← homOfSingOrderHom_singOrderHom f, ← homOfSingOrderHom_singOrderHom g, hfg]

instance : toAugmentedSimplexCategory.Full where
  map_surjective {X Y} φ := by
    let e := TauCeti.AugmentedSimplexCategory.homEquivOrderHom (length X.obj) (length Y.obj)
    refine ⟨homOfSingOrderHom (e φ), ?_⟩
    rw [toAugmentedSimplexCategory_map, singOrderHom_homOfSingOrderHom,
      ← TauCeti.AugmentedSimplexCategory.homEquivOrderHom_symm_apply]
    exact e.symm_apply_apply φ

instance : toAugmentedSimplexCategory.EssSurj where
  mem_essImage Y :=
    ⟨ofLength (_root_.AugmentedSimplexCategory.card Y),
      ⟨eqToIso (toAugmentedSimplexCategory_obj_ofLength Y)⟩⟩

instance : toAugmentedSimplexCategory.IsEquivalence where

/-- **Open 1-trusses and the augmented simplex category.** Sending an open 1-truss of length
`k` to the object with `k` elements, and a bordism to its singular function, is an equivalence
of categories. -/
noncomputable def equivAugmentedSimplexCategory :
    Open ≌ _root_.AugmentedSimplexCategory :=
  toAugmentedSimplexCategory.asEquivalence

/-- The forward functor of the equivalence is `toAugmentedSimplexCategory`. -/
@[simp]
lemma equivAugmentedSimplexCategory_functor :
    equivAugmentedSimplexCategory.functor = toAugmentedSimplexCategory :=
  -- `Functor.asEquivalence` has the original functor as its forward functor by definition.
  (rfl)

/-- The inverse equivalence sends an augmented ordinal to the open 1-truss whose length is the
cardinality of that ordinal. -/
@[simp]
lemma equivAugmentedSimplexCategory_inverse_obj (Y : _root_.AugmentedSimplexCategory) :
    equivAugmentedSimplexCategory.inverse.obj Y =
      ofLength (_root_.AugmentedSimplexCategory.card Y) := by
  have he : Nonempty
      (toAugmentedSimplexCategory.obj (equivAugmentedSimplexCategory.inverse.obj Y) ≅ Y) := by
    rw [← equivAugmentedSimplexCategory_functor]
    exact ⟨equivAugmentedSimplexCategory.counitIso.app Y⟩
  have hY := _root_.AugmentedSimplexCategory.skeletal he
  have hl : length (equivAugmentedSimplexCategory.inverse.obj Y).obj =
      _root_.AugmentedSimplexCategory.card Y := by
    have := congrArg _root_.AugmentedSimplexCategory.card hY
    rwa [toAugmentedSimplexCategory_obj, TauCeti.AugmentedSimplexCategory.card_ofCard] at this
  apply ObjectProperty.FullSubcategory.ext
  rw [ofLength_obj, ← hl]
  exact eq_openOfLength_length (equivAugmentedSimplexCategory.inverse.obj Y).property

/-! ### The regular function -/

/-- Half the frame position of an element of an open object of `TBord` is at most its length. -/
lemma framePos_div_two_le_length (X : Open) (a : X.obj.Carrier) :
    (X.obj.truss.framePos (X.obj.truss.toFrame a) : ℕ) / 2 ≤ length X.obj := by
  have := (X.obj.truss.framePos (X.obj.truss.toFrame a)).isLt
  have := card_carrier_eq_two_mul_length_add_one X.property
  omega

/-- Singular elements of an open object of `TBord` have odd frame positions. -/
lemma framePos_mod_two_eq_one_of_mem_sing (X : Open) (a : X.obj.truss.sing) :
    (X.obj.truss.framePos (X.obj.truss.toFrame a) : ℕ) % 2 = 1 :=
  Nat.odd_iff.1 <| (X.obj.truss.mem_sing_iff_odd_framePos
    ((TauCeti.OneTruss.isOpen_iff.1 (isOpen_truss X)).1)).1 a.property

/-- Regular elements of an open object of `TBord` have even frame positions. -/
lemma framePos_mod_two_eq_zero_of_mem_reg (X : Open) (a : X.obj.truss.reg) :
    (X.obj.truss.framePos (X.obj.truss.toFrame a) : ℕ) % 2 = 0 :=
  Nat.even_iff.1 <| (X.obj.truss.mem_reg_iff_even_framePos
    ((TauCeti.OneTruss.isOpen_iff.1 (isOpen_truss X)).1)).1 a.property

/-- For a bordism between open 1-trusses, the regular function is the regular dual of the singular
function, given by the cut map. Regular elements are numbered by half their frame position: if
`b` is the `m`-th regular element of the target, the index of the regular element related to `b`
is the number of singular elements of the source whose image under the singular function has
index less than `m` (`TauCeti.SimplexCategory.val_cutOrderHom`). This is Wraith's duality; see
Heidemann–Reutter–Vicary, arXiv:2205.08952, §2. -/
theorem framePos_regFun_div_two {X Y : Open} (f : X ⟶ Y) (b : Y.obj.truss.reg) :
    (X.obj.truss.framePos
        (X.obj.truss.toFrame (f.hom.isBordism.regFun b : X.obj.Carrier)) : ℕ) / 2 =
      (TauCeti.SimplexCategory.cutOrderHom (singOrderHom f)
        ⟨(Y.obj.truss.framePos (Y.obj.truss.toFrame (b : Y.obj.Carrier)) : ℕ) / 2,
          Nat.lt_succ_of_le (framePos_div_two_le_length Y b)⟩ : ℕ) := by
  have hrel : X.obj.truss.singRel Y.obj.truss f.hom.isBordism.singFun
      (f.hom.isBordism.regFun b) b :=
    f.hom.isBordism.rel_iff_singRel.1 (f.hom.isBordism.rel_regFun b)
  have ha := framePos_mod_two_eq_zero_of_mem_reg X (f.hom.isBordism.regFun b)
  have hb := framePos_mod_two_eq_zero_of_mem_reg Y b
  refine congrArg Fin.val
    ((TauCeti.SimplexCategory.eq_cutOrderHom_apply_iff (singOrderHom f) _
      ⟨_, Nat.lt_succ_of_le
        (framePos_div_two_le_length X (f.hom.isBordism.regFun b : X.obj.Carrier))⟩).2 ?_)
  intro i
  obtain ⟨c, rfl⟩ := (singEquivFin X).surjective i
  rw [singOrderHom_singEquivFin]
  simp only [Fin.lt_def, Fin.val_castSucc, singEquivFin_val]
  have hco := framePos_mod_two_eq_one_of_mem_sing X c
  have hfco := framePos_mod_two_eq_one_of_mem_sing Y (f.hom.isBordism.singFun c)
  have h := singRel_iff.1 hrel c
  simp only [← X.obj.truss.framePos.le_iff_le, ← Y.obj.truss.framePos.le_iff_le,
    Fin.le_iff_val_le_val] at h
  constructor <;> intro hi <;> omega

/-- There is no bordism from the open 1-truss of length `1` to the open 1-truss of length
`0`: its singular function would be a map from a nonempty set to the empty set. -/
lemma isEmpty_hom_ofLength_one_zero : IsEmpty (ofLength 1 ⟶ ofLength 0) :=
  ⟨fun f =>
    (Fin.cast (length_ofLength 0) (singOrderHom f (Fin.cast (length_ofLength 1).symm 0))).elim0⟩

/-- There is a unique bordism from the open 1-truss of length `0` to every open 1-truss. -/
noncomputable instance uniqueHomOfLengthZero (Y : Open) : Unique (ofLength 0 ⟶ Y) :=
  let h : Limits.IsInitial (ofLength 0).obj :=
    isInitialTrivialOpen.ofIso (eqToIso ((ofLength_obj 0).trans openOfLength_zero).symm)
  { default := ObjectProperty.homMk (h.to Y.obj)
    uniq := fun f => ObjectProperty.hom_ext _ (h.hom_ext f.hom (h.to Y.obj)) }

end Open

end TBord

end TauCeti
