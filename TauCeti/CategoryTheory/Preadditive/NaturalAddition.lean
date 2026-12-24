/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.OfBiproducts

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

Additions on objects arise from functors `F : E ⥤ H` and objects `e : E`, where `E` has the product
`e ⨯ e` and `H` has zero morphisms, if `F` lifts morphisms into `F.obj e` and is fully faithful on
the objects over `e`. Then `F.obj e` is zero, and for every morphism `x : X ⟶ e` the morphisms
`F.obj X ⟶ F.obj (e ⨯ e)` are the images of the pairs `(x, y)`, for unique `y : X ⟶ e`. The sum of
the images of `(x, y)` and `(y, z)` is the image of `(x, z)`
(`CategoryTheory.Functor.nonempty_naturalAddition_obj_prod_self`). Dually, if `E` has the coproduct
`e ⨿ e` and `H` has zero morphisms, then `F.obj (e ⨿ e)` has an addition in the opposite category if
`F` lifts morphisms out of `F.obj e` and is fully faithful on the objects under `e`
(`CategoryTheory.Functor.nonempty_naturalAddition_op_obj_coprod_self`).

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

attribute [simp] comp_add add_zero zero_add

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
            (fun f g ↦ by simp)
            (fun f g ↦ by simp)
            (fun f g m hf hg ↦ prod_hom_ext (B _).some
              (hf.trans (by simp))
              (hg.trans (by simp))) } }

/-- If the biproduct of `Y` with itself exists, then an addition on `Y` is given by the
codiagonal. -/
lemma add_eq_lift_comp_desc [HasZeroMorphisms C] {W Y : C} [HasBinaryBiproduct Y Y]
    (A : NaturalAddition Y) (f g : W ⟶ Y) :
    A.add f g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  have h : A.add biprod.fst biprod.snd = biprod.desc (𝟙 Y) (𝟙 Y) := by
    ext <;> simp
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

variable {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H]

/-- If morphisms into `F.obj e` lift to `E`, up to an isomorphism of the source, and `F` is full on
the objects over `e`, then `F.obj e` is zero. -/
private lemma isZero_obj [HasZeroMorphisms H] (F : E ⥤ H) (e : E)
    [(Over.post (X := e) F).EssSurj] [(Over.forget e ⋙ F).Full] : IsZero (F.obj e) := by
  -- Lift the zero morphism of `F.obj e` to `X.hom`, and the isomorphism on its source to a morphism
  -- over `e` from `X` to the identity. This morphism is `X.hom`, so the isomorphism is zero.
  let X := (Over.post F).objPreimage (Over.mk (0 : F.obj e ⟶ F.obj e))
  let i := (Over.post F).objObjPreimageIso (Over.mk (0 : F.obj e ⟶ F.obj e))
  obtain ⟨g, hg⟩ := (Over.forget e ⋙ F).map_surjective (X := X) (Y := Over.mk (𝟙 e)) i.hom.left
  have hi : i.hom.left = 0 := by
    have hgX : g.left = X.hom := by simpa using Over.w g
    have hX : F.map X.hom = i.hom.left ≫ (0 : F.obj e ⟶ F.obj e) := (Over.w i.hom).symm
    rw [← hg, Functor.comp_map, Over.forget_map, hgX, hX, comp_zero]
  have hid : i.inv.left ≫ i.hom.left = 𝟙 (F.obj e) := Over.inv_left_hom_left i
  rw [IsZero.iff_id_eq_zero, ← hid, hi, comp_zero]

/-- If `F` is full on the objects over `e`, then for a fixed `x : T ⟶ e` every morphism into the
image of `e ⨯ e` is the image of a pair `(x, y)`. -/
private lemma exists_map_prod_lift_eq (F : E ⥤ H) {e T : E} [HasBinaryProduct e e]
    [(Over.forget e ⋙ F).Full] (x : T ⟶ e) (f : F.obj T ⟶ F.obj (e ⨯ e)) :
    ∃ y : T ⟶ e, F.map (prod.lift x y) = f := by
  obtain ⟨g, rfl⟩ := (Over.forget e ⋙ F).map_surjective (X := Over.mk x)
    (Y := Over.mk (prod.fst : e ⨯ e ⟶ e)) f
  refine ⟨g.left ≫ prod.snd, congrArg F.map ?_⟩
  ext
  · simpa using (Over.w g).symm
  · simp

/-- If `F` is faithful on the objects over `e`, then a pair `(x, y)` of morphisms into `e` is
determined by `x` and its image. -/
private lemma eq_of_map_prod_lift_eq (F : E ⥤ H) {e T : E} [HasBinaryProduct e e]
    [(Over.forget e ⋙ F).Faithful] {x y y' : T ⟶ e}
    (h : F.map (prod.lift x y) = F.map (prod.lift x y')) : y = y' := by
  have := congrArg Over.Hom.left ((Over.forget e ⋙ F).map_injective
    (a₁ := (Over.homMk (prod.lift x y) : Over.mk x ⟶ Over.mk (prod.fst : e ⨯ e ⟶ e)))
    (a₂ := Over.homMk (prod.lift x y')) h)
  simpa using this =≫ prod.snd

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms into `F.obj e` lift
to `E`, up to an isomorphism of the source, and that `F` is fully faithful on the objects over `e`.
Then the image of `e ⨯ e` has an addition. It is the composition in the groupoid
with object of objects `e` and object of morphisms `e ⨯ e`. -/
theorem _root_.CategoryTheory.Functor.nonempty_naturalAddition_obj_prod_self
    [HasZeroMorphisms H] (F : E ⥤ H) (e : E) [HasBinaryProduct e e]
    [(Over.post (X := e) F).EssSurj] [(Over.forget e ⋙ F).Full]
    [(Over.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (F.obj (e ⨯ e))) := by
  have he := isZero_obj F e
  have hdiag {T : E} (x : T ⟶ e) : F.map (prod.lift x x) = 0 := by
    rw [← prod.comp_diag x, F.map_comp, he.eq_of_tgt (F.map x) 0, zero_comp]
  -- Every object `W` of `H` is the image of the source of an object `X W` over `e`.
  let X (W : H) : Over e := (Over.post F).objPreimage (Over.mk (0 : W ⟶ F.obj e))
  let i (W : H) : F.obj (X W).left ≅ W :=
    (Over.forget _).mapIso ((Over.post F).objObjPreimageIso (Over.mk (0 : W ⟶ F.obj e)))
  choose y hy using fun {W : H} (f : W ⟶ F.obj (e ⨯ e)) ↦
    exists_map_prod_lift_eq F (X W).hom ((i W).hom ≫ f)
  choose z hz using fun {W : H} (f g : W ⟶ F.obj (e ⨯ e)) ↦
    exists_map_prod_lift_eq F (y f) ((i W).hom ≫ g)
  let add {W : H} (f g : W ⟶ F.obj (e ⨯ e)) : W ⟶ F.obj (e ⨯ e) :=
    (i W).inv ≫ F.map (prod.lift (X W).hom (z f g))
  -- The sum of the images of `(a, b)` and `(b, c)` is the image of `(a, c)`.
  have hadd {W : H} {f g : W ⟶ F.obj (e ⨯ e)} {T : E} (h : F.obj T ⟶ W) {a b c : T ⟶ e}
      (hf : h ≫ f = F.map (prod.lift a b)) (hg : h ≫ g = F.map (prod.lift b c)) :
      h ≫ add f g = F.map (prod.lift a c) := by
    obtain ⟨t, rfl, ht⟩ : ∃ t : T ⟶ (X W).left, t ≫ (X W).hom = a ∧ F.map t = h ≫ (i W).inv := by
      obtain ⟨t, ht⟩ := (Over.forget e ⋙ F).map_surjective (X := Over.mk a) (Y := X W)
        (h ≫ (i W).inv)
      exact ⟨t.left, Over.w t, ht⟩
    obtain rfl : t ≫ y f = b := eq_of_map_prod_lift_eq F <| by
      rw [← hf, ← prod.comp_lift, F.map_comp, hy, ht, Category.assoc, Iso.inv_hom_id_assoc]
    obtain rfl : t ≫ z f g = c := eq_of_map_prod_lift_eq F <| by
      rw [← hg, ← prod.comp_lift, F.map_comp, hz, ht, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← prod.comp_lift, F.map_comp, ht, Category.assoc]
  exact ⟨{
    add := add
    comp_add {V W} h f g := by
      obtain ⟨b, hb⟩ := exists_map_prod_lift_eq F (X V).hom ((i V).hom ≫ h ≫ f)
      obtain ⟨c, hc⟩ := exists_map_prod_lift_eq F b ((i V).hom ≫ h ≫ g)
      rw [← cancel_epi (i V).hom, hadd _ hb.symm hc.symm, ← Category.assoc]
      exact hadd _ ((Category.assoc _ _ _).trans hb.symm) ((Category.assoc _ _ _).trans hc.symm)
    add_zero {W} f := by
      rw [← cancel_epi (i W).hom, hadd _ (hy f).symm (comp_zero.trans (hdiag _).symm), hy]
    zero_add {W} f := by
      rw [← cancel_epi (i W).hom, hadd _ (comp_zero.trans (hdiag _).symm) (hy f).symm, hy]
    exists_add_eq_zero {W} f := by
      refine ⟨(i W).inv ≫ F.map (prod.lift (y f) (X W).hom), ?_⟩
      rw [← cancel_epi (i W).hom, hadd _ (hy f).symm (Iso.hom_inv_id_assoc _ _), hdiag,
        comp_zero] }⟩

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms out of
`F.obj e` lift to `E`, up to an isomorphism of the target, and that `F` is fully faithful on the
objects under `e`. Then the image of `e ⨿ e` has an addition in the opposite category. -/
theorem _root_.CategoryTheory.Functor.nonempty_naturalAddition_op_obj_coprod_self
    [HasZeroMorphisms H] (F : E ⥤ H) (e : E) [HasBinaryCoproduct e e]
    [(Under.post (X := e) F).EssSurj] [(Under.forget e ⋙ F).Full]
    [(Under.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (op (F.obj (e ⨿ e)))) := by
  -- The opposite of the square of `e` is the square of `op e`.
  have : HasBinaryProduct (op e) (op e) :=
    ⟨⟨⟨_, BinaryCofan.IsColimit.op (coprodIsCoprod e e)⟩⟩⟩
  let i : op (e ⨿ e) ≅ op e ⨯ op e :=
    (BinaryCofan.IsColimit.op (coprodIsCoprod e e)).conePointUniqueUpToIso (limit.isLimit _)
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
