/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.OfBiproducts
public import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Preadditive structures from additions on objects and their opposites

Let `C` be a category with zero morphisms. An *addition* on an object `Y`
(`CategoryTheory.NaturalAddition Y`) is a binary operation on the morphisms `W ⟶ Y`, natural in
`W`, for which the zero morphisms are neutral and every morphism has a right inverse. The
morphisms into a group object carry such an operation, but neither associativity nor
commutativity is required. The typical example is a loop object, with the concatenation of loops.

If `C` has binary products and every object has an addition both in `C` and in `Cᵒᵖ`, then
products are coproducts: the addition on `W` extends two morphisms `X ⟶ W` and `Y ⟶ W` to `X ⨯ Y`,
and the addition on `X ⨯ Y` in `Cᵒᵖ` writes the identity of `X ⨯ Y` as a sum of two morphisms which
factor through `X` and `Y`, so the extension is unique. A category with binary biproducts is
enriched in commutative monoids (`CategoryTheory.SemiadditiveOfBinaryBiproducts`), and the inverses
of the given additions make `C` preadditive (`CategoryTheory.NaturalAddition.preadditive`). If `C`
is known to have binary biproducts, then additions in `C` suffice
(`CategoryTheory.NaturalAddition.preadditiveOfHasBinaryBiproducts`). In a preadditive category with
binary products, any addition on an object is the addition of the preadditive structure
(`CategoryTheory.NaturalAddition.add_eq_add`), so the additions on objects are commutative and
associative, and every morphism respects them.

Additions on objects arise from functors `F : E ⥤ H` and objects `e : E`, where `E` has the products
`e ⨯ e` and `(e ⨯ e) ⨯ e` and `H` has zero morphisms, if `F` lifts morphisms into `F.obj e` and is
fully faithful on the objects over `e`. Then `F.obj e` is zero, the morphisms into the image of
`(e ⨯ e) ⨯ e` are the pairs of morphisms into the image of `e ⨯ e`, by the first two and the last
two factors (`CategoryTheory.IsPullback.isLimitBinaryFanMap`), and the projection to the outer
factors is an addition on `F.obj (e ⨯ e)`
(`CategoryTheory.Functor.nonempty_naturalAddition_obj_prod_self`). Dually, if `E` has the coproducts
`e ⨿ e` and `(e ⨿ e) ⨿ e` and `H` has zero morphisms, then `F.obj (e ⨿ e)` has an addition in the
opposite category if `F` lifts morphisms out of `F.obj e` and is fully faithful on the objects under
`e` (`CategoryTheory.Functor.nonempty_naturalAddition_op_obj_coprod_self`).

## References

* J. Lurie, *Higher Algebra*, Lemma 1.1.2.9.
* B. Eckmann, P. J. Hilton, *Group-like structures in general categories I*, Math. Ann. 145 (1962).
-/

public section

universe v v' u u'

namespace CategoryTheory

open Limits Opposite

/-- An addition on an object `Y` of a category with zero morphisms: a binary operation on the
morphisms into `Y`, natural in their source, for which zero is neutral and every morphism has a
right inverse. -/
@[ext]
structure NaturalAddition {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (Y : C) where
  /-- The sum of two morphisms into `Y`. -/
  add {W : C} (f g : W ⟶ Y) : W ⟶ Y
  /-- The addition is natural in the source. -/
  comp_add {V W : C} (h : V ⟶ W) (f g : W ⟶ Y) : h ≫ add f g = add (h ≫ f) (h ≫ g)
  /-- Zero is neutral on the right. -/
  add_zero {W : C} (f : W ⟶ Y) : add f 0 = f
  /-- Zero is neutral on the left. -/
  zero_add {W : C} (f : W ⟶ Y) : add 0 f = f
  /-- Every morphism has a right inverse. -/
  exists_add_eq_zero {W : C} (f : W ⟶ Y) : ∃ g : W ⟶ Y, add f g = 0

namespace NaturalAddition

attribute [simp] add_zero zero_add

variable {C : Type u} [Category.{v} C]

/-- An addition on `Y` gives an addition on any object isomorphic to `Y`. -/
def ofIso [HasZeroMorphisms C] {Y Y' : C} (A : NaturalAddition Y) (e : Y ≅ Y') :
    NaturalAddition Y' where
  add f g := A.add (f ≫ e.inv) (g ≫ e.inv) ≫ e.hom
  comp_add h f g := by rw [← Category.assoc, A.comp_add, Category.assoc, Category.assoc]
  add_zero f := by simp
  zero_add f := by simp
  exists_add_eq_zero f := by
    obtain ⟨g, hg⟩ := A.exists_add_eq_zero (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by simp [hg]⟩

/-- The addition on `Y'` obtained from an addition on `Y` and an isomorphism `e : Y ≅ Y'`. -/
@[simp]
lemma ofIso_add [HasZeroMorphisms C] {Y Y' : C} (A : NaturalAddition Y) (e : Y ≅ Y') {W : C}
    (f g : W ⟶ Y') : (A.ofIso e).add f g = A.add (f ≫ e.inv) (g ≫ e.inv) ≫ e.hom :=
  (rfl)

/-- Two morphisms out of a product which agree on both factors are equal, if the product has an
addition in the opposite category. -/
private lemma prod_hom_ext [HasZeroMorphisms C] {X Y W : C} [HasBinaryProduct X Y]
    (B : NaturalAddition (op (X ⨯ Y))) {m m' : X ⨯ Y ⟶ W}
    (h₁ : prod.lift (𝟙 X) 0 ≫ m = prod.lift (𝟙 X) 0 ≫ m')
    (h₂ : prod.lift 0 (𝟙 Y) ≫ m = prod.lift 0 (𝟙 Y) ≫ m') : m = m' := by
  -- The addition of the opposite category, on morphisms out of the product.
  let a {V : C} (f g : X ⨯ Y ⟶ V) : X ⨯ Y ⟶ V := (B.add f.op g.op).unop
  have ha {V V' : C} (f g : X ⨯ Y ⟶ V) (h : V ⟶ V') : a f g ≫ h = a (f ≫ h) (g ≫ h) :=
    Quiver.Hom.op_inj (B.comp_add h.op f.op g.op)
  -- The identity is the sum of the two idempotents given by the factors.
  have hid : a (prod.fst ≫ prod.lift (𝟙 X) 0) (prod.snd ≫ prod.lift 0 (𝟙 Y)) = 𝟙 (X ⨯ Y) := by
    ext
    · simp only [ha, Category.assoc, prod.lift_fst, Category.comp_id, comp_zero, Category.id_comp]
      exact Quiver.Hom.op_inj (B.add_zero (prod.fst : X ⨯ Y ⟶ X).op)
    · simp only [ha, Category.assoc, prod.lift_snd, Category.comp_id, comp_zero, Category.id_comp]
      exact Quiver.Hom.op_inj (B.zero_add (prod.snd : X ⨯ Y ⟶ Y).op)
  rw [← Category.id_comp m, ← Category.id_comp m', ← hid, ha, ha]
  simp only [Category.assoc, h₁, h₂]

/-- Products are coproducts in a category with binary products in which every object has an
addition and an addition in the opposite category. -/
private theorem hasBinaryBiproducts [HasZeroMorphisms C] [HasBinaryProducts C]
    (A : ∀ Y : C, Nonempty (NaturalAddition Y))
    (B : ∀ Y : C, Nonempty (NaturalAddition (op Y))) : HasBinaryBiproducts C where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    { bicone :=
        { pt := X ⨯ Y
          fst := prod.fst
          snd := prod.snd
          inl := prod.lift (𝟙 X) 0
          inr := prod.lift 0 (𝟙 Y) }
      isBilimit :=
        { isLimit := prodIsProd X Y
          isColimit := BinaryCofan.IsColimit.mk _
            (fun {W} f g ↦ (A W).some.add (prod.fst ≫ f) (prod.snd ≫ g))
            (fun f g ↦ by simp [(A _).some.comp_add])
            (fun f g ↦ by simp [(A _).some.comp_add])
            (fun f g m hf hg ↦ prod_hom_ext (B _).some
              (hf.trans (by simp [(A _).some.comp_add]))
              (hg.trans (by simp [(A _).some.comp_add]))) } }

/-- If the biproduct of `Y` with itself exists, then an addition on `Y` is given by the
codiagonal. -/
lemma add_eq_lift_comp_desc [HasZeroMorphisms C] {W Y : C} [HasBinaryBiproduct Y Y]
    (A : NaturalAddition Y) (f g : W ⟶ Y) :
    A.add f g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  have h : A.add biprod.fst biprod.snd = biprod.desc (𝟙 Y) (𝟙 Y) := by
    ext <;> simp [A.comp_add]
  rw [← h, A.comp_add, biprod.lift_fst, biprod.lift_snd]

section

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

/-- A category with zero morphisms and binary biproducts in which every object has an addition is
preadditive: the sum of two morphisms is the one defined by the biproducts. -/
@[instance_reducible]
noncomputable def preadditiveOfHasBinaryBiproducts
    (A : ∀ Y : C, Nonempty (NaturalAddition Y)) : Preadditive C :=
  have h {W Y : C} (f : W ⟶ Y) : ∃ g : W ⟶ Y, g + f = 0 := by
    obtain ⟨g, hg⟩ := (A Y).some.exists_add_eq_zero f
    refine ⟨g, ?_⟩
    rw [add_comm, SemiadditiveOfBinaryBiproducts.add_eq_left_addition, ← add_eq_lift_comp_desc, hg]
  { homGroup W Y :=
      letI : Neg (W ⟶ Y) := ⟨fun f ↦ (h f).choose⟩
      { SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts W Y with
        zsmul := zsmulRec
        neg_add_cancel f := (h f).choose_spec }
    add_comp _ _ _ := SemiadditiveOfBinaryBiproducts.add_comp
    comp_add _ _ _ := SemiadditiveOfBinaryBiproducts.comp_add }

end

/-- A category with zero morphisms and binary products in which every object has an addition and an
addition in the opposite category is preadditive. The sum of two morphisms is given by any addition
on their target, see `CategoryTheory.NaturalAddition.add_eq_add`. -/
@[instance_reducible]
noncomputable def preadditive [HasZeroMorphisms C] [HasBinaryProducts C]
    (A : ∀ Y : C, Nonempty (NaturalAddition Y))
    (B : ∀ Y : C, Nonempty (NaturalAddition (op Y))) : Preadditive C :=
  have := hasBinaryBiproducts A B
  preadditiveOfHasBinaryBiproducts A

/-- In a preadditive category, every addition on an object `Y` whose product with itself exists is
the addition of the preadditive structure. -/
theorem add_eq_add [Preadditive C] {W Y : C} [HasBinaryProduct Y Y] (A : NaturalAddition Y)
    (f g : W ⟶ Y) : A.add f g = f + g :=
  have := HasBinaryBiproduct.of_hasBinaryProduct Y Y
  (add_eq_lift_comp_desc A f g).trans (biprod.add_eq_lift_desc_id f g).symm

/-! ### Additions on the images of squares -/

section Square

variable {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H] [HasZeroMorphisms H]

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms into `F.obj e` lift
to `E`, up to an isomorphism of the source, and that `F` is fully faithful on the objects over `e`.
Then the image of `e ⨯ e` has an addition. It is the composition in the groupoid
with object of objects `e` and object of morphisms `e ⨯ e`. -/
theorem _root_.CategoryTheory.Functor.nonempty_naturalAddition_obj_prod_self
    (F : E ⥤ H) (e : E) [HasBinaryProduct e e] [HasBinaryProduct (e ⨯ e) e]
    [(Over.post (X := e) F).EssSurj] [(Over.forget e ⋙ F).Full]
    [(Over.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (F.obj (e ⨯ e))) := by
  -- Lift the zero morphism of `F.obj e` to `X.hom`, and the isomorphism on its source to a morphism
  -- over `e` from `X` to the identity. This morphism is `X.hom`, so the isomorphism is zero.
  have he : IsZero (F.obj e) := by
    let X := (Over.post F).objPreimage (Over.mk (0 : F.obj e ⟶ F.obj e))
    let i := (Over.post F).objObjPreimageIso (Over.mk (0 : F.obj e ⟶ F.obj e))
    obtain ⟨g, hg⟩ := (Over.forget e ⋙ F).map_surjective (X := X) (Y := Over.mk (𝟙 e)) i.hom.left
    have hi : i.hom.left = 0 := by
      have hgX : g.left = X.hom := by simpa using Over.w g
      have hX : F.map X.hom = i.hom.left ≫ (0 : F.obj e ⟶ F.obj e) := (Over.w i.hom).symm
      rw [← hg, Functor.comp_map, Over.forget_map, hgX, hX, comp_zero]
    have hid : i.inv.left ≫ i.hom.left = 𝟙 (F.obj e) := Over.inv_left_hom_left i
    rw [IsZero.iff_id_eq_zero, ← hid, hi, comp_zero]
  -- Morphisms into the image of the triple product are the pairs given by its two outer faces.
  have hP := (IsPullback.prod_fst_prod_lift e e e).isLimitBinaryFanMap F
  -- The sum is the middle face of the unique filler of the two outer faces.
  let add {W : H} (f g : W ⟶ F.obj (e ⨯ e)) : W ⟶ F.obj (e ⨯ e) :=
    hP.lift (BinaryFan.mk f g) ≫ F.map (prod.lift (prod.fst ≫ prod.fst) prod.snd)
  have hadd {W : H} {f g : W ⟶ F.obj (e ⨯ e)} (w : W ⟶ F.obj ((e ⨯ e) ⨯ e))
      (hf : w ≫ F.map prod.fst = f)
      (hg : w ≫ F.map (prod.lift (prod.fst ≫ prod.snd) prod.snd) = g) :
      add f g = w ≫ F.map (prod.lift (prod.fst ≫ prod.fst) prod.snd) :=
    congrArg (· ≫ _) (BinaryFan.IsLimit.hom_ext hP ((hP.fac _ ⟨.left⟩).trans hf.symm)
      ((hP.fac _ ⟨.right⟩).trans hg.symm))
  have hdiag {T : E} (x : T ⟶ e) : F.map (prod.lift x x) = 0 := by
    rw [show prod.lift x x = x ≫ prod.lift (𝟙 e) (𝟙 e) by ext <;> simp, F.map_comp,
      he.eq_of_tgt (F.map x) 0, zero_comp]
  exact ⟨{
    add := add
    comp_add h f g := by
      rw [hadd (f := h ≫ f) (g := h ≫ g) (h ≫ hP.lift (BinaryFan.mk f g))
        ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (hP.fac _ ⟨.left⟩)))
        ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (hP.fac _ ⟨.right⟩))), Category.assoc]
    add_zero f := by
      rw [hadd (f ≫ F.map (prod.lift (𝟙 _) prod.snd)) ?_ ?_] <;>
        simp [← F.map_comp, hdiag, prod.lift_fst_snd]
    zero_add f := by
      rw [hadd (f ≫ F.map (prod.lift (prod.lift prod.fst prod.fst) prod.snd)) ?_ ?_] <;>
        simp [← F.map_comp, hdiag, prod.lift_fst_snd]
    exists_add_eq_zero f := by
      refine ⟨f ≫ F.map (prod.lift prod.snd prod.fst), ?_⟩
      rw [hadd (f ≫ F.map (prod.lift (𝟙 _) prod.fst)) ?_ ?_] <;>
        simp [← F.map_comp, hdiag] }⟩

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms out of
`F.obj e` lift to `E`, up to an isomorphism of the target, and that `F` is fully faithful on the
objects under `e`. Then the image of `e ⨿ e` has an addition in the opposite category. -/
theorem _root_.CategoryTheory.Functor.nonempty_naturalAddition_op_obj_coprod_self
    (F : E ⥤ H) (e : E) [HasBinaryCoproduct e e] [HasBinaryCoproduct (e ⨿ e) e]
    [(Under.post (X := e) F).EssSurj] [(Under.forget e ⋙ F).Full]
    [(Under.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (op (F.obj (e ⨿ e)))) := by
  -- The opposite of the square of `e` is the square of `op e`, and similarly for the cube.
  have : HasBinaryProduct (op e) (op e) :=
    ⟨⟨⟨_, BinaryCofan.IsColimit.op (coprodIsCoprod e e)⟩⟩⟩
  let i : op (e ⨿ e) ≅ op e ⨯ op e :=
    (BinaryCofan.IsColimit.op (coprodIsCoprod e e)).conePointUniqueUpToIso (limit.isLimit _)
  have : HasBinaryProduct (op (e ⨿ e)) (op e) :=
    ⟨⟨⟨_, BinaryCofan.IsColimit.op (coprodIsCoprod (e ⨿ e) e)⟩⟩⟩
  have : HasBinaryProduct (op e ⨯ op e) (op e) :=
    hasLimit_of_iso (F := pair (op (e ⨿ e)) (op e)) (mapPairIso i (Iso.refl _))
  -- The hypotheses on objects over `op e` are those on objects under `e`.
  let α : Over.forget (op e) ⋙ F.op ≅
      (Over.opEquivOpUnder e).functor ⋙ (Under.forget e ⋙ F).op := Iso.refl _
  have : (Over.forget (op e) ⋙ F.op).Full := .of_iso α.symm
  have : (Over.forget (op e) ⋙ F.op).Faithful := .of_iso α.symm
  let β : Over.post (X := op e) F.op ≅ (Over.opEquivOpUnder e).functor ⋙
      (Under.post (X := e) F).op ⋙ (Over.opEquivOpUnder (F.obj e)).inverse := Iso.refl _
  have : (Over.post (X := op e) F.op).EssSurj := Functor.essSurj_of_iso β.symm
  exact (F.op.nonempty_naturalAddition_obj_prod_self (op e)).map
    fun A ↦ A.ofIso (F.op.mapIso i.symm)

end Square

end NaturalAddition

end CategoryTheory
