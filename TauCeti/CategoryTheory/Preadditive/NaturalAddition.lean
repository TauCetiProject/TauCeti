/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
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
of the given additions make `C` preadditive (`CategoryTheory.NaturalAddition.preadditive`). Any
addition on an object of a preadditive category is the addition of the preadditive structure
(`CategoryTheory.NaturalAddition.add_eq_add`), so the additions on objects are commutative and
associative, and every morphism respects them.

Additions on objects arise from functors `F : E ⥤ H` and objects `e : E`, if `F` lifts morphisms
into its image and is fully faithful on the objects over `e`. Then `F.obj e` is zero, the morphisms
into the image of `(e ⨯ e) ⨯ e` are the pairs of morphisms into the image of `e ⨯ e`, by the first
two and the last two factors, and the projection to the outer factors is an addition on
`F.obj (e ⨯ e)` (`CategoryTheory.NaturalAddition.nonempty_obj_prod_self`). Dually, `F.obj (e ⨿ e)`
has an addition in the opposite category if `F` lifts morphisms out of its image and is fully
faithful on the objects under `e` (`CategoryTheory.NaturalAddition.nonempty_op_obj_coprod_self`).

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
@[expose, simps]
def ofIso [HasZeroMorphisms C] {Y Y' : C} (A : NaturalAddition Y) (e : Y ≅ Y') :
    NaturalAddition Y' where
  add f g := A.add (f ≫ e.inv) (g ≫ e.inv) ≫ e.hom
  comp_add h f g := by rw [← Category.assoc, A.comp_add, Category.assoc, Category.assoc]
  add_zero f := by simp
  zero_add f := by simp
  exists_add_eq_zero f := by
    obtain ⟨g, hg⟩ := A.exists_add_eq_zero (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by simp [hg]⟩

section

variable [HasZeroMorphisms C] [HasBinaryProducts C]

/-- Two morphisms out of a product which agree on both factors are equal, if the product has an
addition in the opposite category. -/
private lemma prod_hom_ext {X Y W : C} (B : NaturalAddition (op (X ⨯ Y))) {m m' : X ⨯ Y ⟶ W}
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
private theorem hasBinaryBiproducts (A : ∀ Y : C, Nonempty (NaturalAddition Y))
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

end

section

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

/-- In a category with binary biproducts, an addition on `Y` is given by the codiagonal. -/
private lemma add_eq_lift_comp_desc {W Y : C} (A : NaturalAddition Y) (f g : W ⟶ Y) :
    A.add f g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  have h : A.add biprod.fst biprod.snd = biprod.desc (𝟙 Y) (𝟙 Y) := by
    ext <;> simp [A.comp_add]
  rw [← h, A.comp_add, biprod.lift_fst, biprod.lift_snd]

/-- A category with zero morphisms and binary biproducts in which every object has an addition is
preadditive: the sum of two morphisms is the one defined by the biproducts. -/
@[instance_reducible]
private noncomputable def preadditiveOfHasBinaryBiproducts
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

/-- In a preadditive category with binary products, every addition on an object is the addition of
the preadditive structure. -/
theorem add_eq_add [Preadditive C] [HasBinaryProducts C] {W Y : C} (A : NaturalAddition Y)
    (f g : W ⟶ Y) : A.add f g = f + g := by
  have := HasBinaryBiproducts.of_hasBinaryProducts (C := C)
  have h : A.add (biprod.fst : Y ⊞ Y ⟶ Y) biprod.snd = biprod.fst + biprod.snd := by
    ext <;> simp [A.comp_add]
  simpa [A.comp_add] using congrArg (biprod.lift f g ≫ ·) h

/-! ### Additions on the images of squares -/

section Square

variable {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H] [HasBinaryProducts E]

section

variable {F : E ⥤ H} {e : E}

/-- If morphisms lift along `F`, uniquely over `e`, then the two outer faces of the triple product
of `e` give a bijection from morphisms into its image to pairs of morphisms into the image of the
double product. -/
private lemma existsUnique_comp_faces
    (h₁ : ∀ {W : H} {T : E} (f : W ⟶ F.obj T), ∃ (W' : E) (i : F.obj W' ≅ W) (f' : W' ⟶ T),
      F.map f' = i.hom ≫ f)
    (h₂ : ∀ {W₁ W₂ : E} (b₁ : W₁ ⟶ e) (b₂ : W₂ ⟶ e) (g : F.obj W₁ ⟶ F.obj W₂),
      ∃ g' : W₁ ⟶ W₂, g' ≫ b₂ = b₁ ∧ F.map g' = g)
    (h₃ : ∀ {W₁ W₂ : E} (b : W₂ ⟶ e) (g g' : W₁ ⟶ W₂), g ≫ b = g' ≫ b → F.map g = F.map g' →
      g = g') {W : H} (f g : W ⟶ F.obj (e ⨯ e)) :
    ∃! w : W ⟶ F.obj ((e ⨯ e) ⨯ e), w ≫ F.map prod.fst = f ∧
      w ≫ F.map (prod.lift (prod.fst ≫ prod.snd) prod.snd) = g := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨W', i, f', hf'⟩ := h₁ f
    obtain ⟨g', hg', hg⟩ := h₂ (f' ≫ prod.snd) prod.fst (i.hom ≫ g)
    have hd : prod.lift f' (g' ≫ prod.snd) ≫ prod.lift (prod.fst ≫ prod.snd) prod.snd = g' := by
      ext <;> simp [hg']
    refine ⟨i.inv ≫ F.map (prod.lift f' (g' ≫ prod.snd)), ?_, ?_⟩
    · rw [Category.assoc, ← F.map_comp, prod.lift_fst, hf', i.inv_hom_id_assoc]
    · rw [Category.assoc, ← F.map_comp, hd, hg, i.inv_hom_id_assoc]
  · rintro w w' ⟨hw₁, hw₂⟩ ⟨hw₁', hw₂'⟩
    obtain ⟨W', i, a, ha⟩ := h₁ w
    -- Lift the second morphism so that both lifts have the same middle component.
    obtain ⟨a', hm, ha'⟩ := h₂ (a ≫ prod.fst ≫ prod.snd) (prod.fst ≫ prod.snd) (i.hom ≫ w')
    have hfst : a ≫ prod.fst = a' ≫ prod.fst := by
      refine h₃ prod.snd _ _ (by simp [hm]) ?_
      rw [F.map_comp, F.map_comp, ha, ha', Category.assoc, Category.assoc, hw₁, hw₁']
    have hsnd : a ≫ prod.lift (prod.fst ≫ prod.snd) prod.snd =
        a' ≫ prod.lift (prod.fst ≫ prod.snd) prod.snd := by
      refine h₃ prod.fst _ _ (by simp [hm]) ?_
      rw [F.map_comp, F.map_comp, ha, ha', Category.assoc, Category.assoc, hw₂, hw₂']
    have haa' : a = a' := by
      ext1
      · exact hfst
      · simpa using congrArg (· ≫ prod.snd) hsnd
    rw [← cancel_epi i.hom, ← ha, ← ha', haa']

/-- The elementwise form of `nonempty_obj_prod_self` and `nonempty_op_obj_coprod_self`. -/
private lemma nonempty_obj_prod_self_aux [HasZeroMorphisms H]
    (h₁ : ∀ {W : H} {T : E} (f : W ⟶ F.obj T), ∃ (W' : E) (i : F.obj W' ≅ W) (f' : W' ⟶ T),
      F.map f' = i.hom ≫ f)
    (h₂ : ∀ {W₁ W₂ : E} (b₁ : W₁ ⟶ e) (b₂ : W₂ ⟶ e) (g : F.obj W₁ ⟶ F.obj W₂),
      ∃ g' : W₁ ⟶ W₂, g' ≫ b₂ = b₁ ∧ F.map g' = g)
    (h₃ : ∀ {W₁ W₂ : E} (b : W₂ ⟶ e) (g g' : W₁ ⟶ W₂), g ≫ b = g' ≫ b → F.map g = F.map g' →
      g = g') : Nonempty (NaturalAddition (F.obj (e ⨯ e))) := by
  -- Lift the zero morphism of `F.obj e` to `f'`, and the isomorphism on its source to a morphism
  -- over `e` from `f'` to the identity. This morphism is `f'`, so the isomorphism is zero.
  have he : IsZero (F.obj e) := by
    obtain ⟨W', i, f', hf'⟩ := h₁ (0 : F.obj e ⟶ F.obj e)
    obtain ⟨g', hg', hg⟩ := h₂ f' (𝟙 e) i.hom
    have hi : i.hom = 0 := by rw [← hg, ← Category.comp_id g', hg', hf', comp_zero]
    rw [IsZero.iff_id_eq_zero, ← i.inv_hom_id, hi, comp_zero]
  have key {W : H} (f g : W ⟶ F.obj (e ⨯ e)) := existsUnique_comp_faces h₁ h₂ h₃ f g
  -- The sum is the middle face of the unique filler of the two outer faces.
  let add {W : H} (f g : W ⟶ F.obj (e ⨯ e)) : W ⟶ F.obj (e ⨯ e) :=
    (key f g).choose ≫ F.map (prod.lift (prod.fst ≫ prod.fst) prod.snd)
  have hadd {W : H} {f g : W ⟶ F.obj (e ⨯ e)} (w : W ⟶ F.obj ((e ⨯ e) ⨯ e))
      (hf : w ≫ F.map prod.fst = f)
      (hg : w ≫ F.map (prod.lift (prod.fst ≫ prod.snd) prod.snd) = g) :
      add f g = w ≫ F.map (prod.lift (prod.fst ≫ prod.fst) prod.snd) := by
    rw [(key f g).choose_spec.2 w ⟨hf, hg⟩]
  have hdiag {T : E} (x : T ⟶ e) : F.map (prod.lift x x) = 0 := by
    rw [show prod.lift x x = x ≫ prod.lift (𝟙 e) (𝟙 e) by ext <;> simp, F.map_comp,
      he.eq_of_tgt (F.map x) 0, zero_comp]
  exact ⟨{
    add := add
    comp_add h f g := by
      rw [hadd (h ≫ (key f g).choose) (by rw [Category.assoc, (key f g).choose_spec.1.1])
        (by rw [Category.assoc, (key f g).choose_spec.1.2]), Category.assoc]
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

end

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms into the
image of `F` lift to `E`, up to an isomorphism of the source, and that `F` is fully faithful on the
objects over `e`. Then the image of `e ⨯ e` has an addition. It is the composition in the groupoid
with object of objects `e` and object of morphisms `e ⨯ e`. -/
theorem nonempty_obj_prod_self [HasZeroMorphisms H] (F : E ⥤ H) (e : E)
    [∀ T : E, (Over.post (X := T) F).EssSurj] [(Over.forget e ⋙ F).Full]
    [(Over.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (F.obj (e ⨯ e))) := by
  refine nonempty_obj_prod_self_aux (fun {W T} f ↦ ?_) (fun b₁ b₂ g ↦ ?_)
    (fun b g g' h h' ↦ ?_)
  · let i := (Over.post (X := T) F).objObjPreimageIso (Over.mk f)
    exact ⟨_, (Over.forget _).mapIso i, _, (Over.w i.hom).symm⟩
  · let a := (Over.forget e ⋙ F).preimage (X := Over.mk b₁) (Y := Over.mk b₂) g
    exact ⟨a.left, Over.w a, (Over.forget e ⋙ F).map_preimage (X := Over.mk b₁) (Y := Over.mk b₂) g⟩
  · exact congrArg CommaMorphism.left ((Over.forget e ⋙ F).map_injective
      (a₁ := Over.homMk (U := Over.mk (g ≫ b)) (V := Over.mk b) g rfl)
      (a₂ := Over.homMk (U := Over.mk (g ≫ b)) (V := Over.mk b) g' h.symm) h')

end Square

section Cosquare

variable {E : Type u} [Category.{v} E] {H : Type u'} [Category.{v'} H] [HasZeroMorphisms H]
  [HasBinaryCoproducts E]

/-- Let `F : E ⥤ H` be a functor and `e : E` an object. Suppose that morphisms out of the
image of `F` lift to `E`, up to an isomorphism of the target, and that `F` is fully faithful on the
objects under `e`. Then the image of `e ⨿ e` has an addition in the opposite category. -/
theorem nonempty_op_obj_coprod_self (F : E ⥤ H) (e : E)
    [∀ T : E, (Under.post (X := T) F).EssSurj] [(Under.forget e ⋙ F).Full]
    [(Under.forget e ⋙ F).Faithful] : Nonempty (NaturalAddition (op (F.obj (e ⨿ e)))) := by
  have hc := BinaryCofan.IsColimit.op (coprodIsCoprod e e)
  have (X Y : Eᵒᵖ) : HasBinaryProduct X Y :=
    HasLimit.mk ⟨_, BinaryCofan.IsColimit.op (coprodIsCoprod X.unop Y.unop)⟩
  have := hasBinaryProducts_of_hasLimit_pair Eᵒᵖ
  have A : Nonempty (NaturalAddition (F.op.obj (op e ⨯ op e))) := by
    refine nonempty_obj_prod_self_aux (F := F.op) (e := op e) (fun {W T} f ↦ ?_)
      (fun {W₁ W₂} b₁ b₂ g ↦ ?_) (fun {W₁ W₂} b g g' h h' ↦ ?_)
    · let i := (Under.post (X := T.unop) F).objObjPreimageIso (Under.mk f.unop)
      exact ⟨op _, ((Under.forget _).mapIso i).symm.op, Quiver.Hom.op _,
        congrArg Quiver.Hom.op (Under.w i.inv).symm⟩
    · let a := (Under.forget e ⋙ F).preimage (X := Under.mk b₂.unop) (Y := Under.mk b₁.unop) g.unop
      exact ⟨a.right.op, congrArg Quiver.Hom.op (Under.w a), congrArg Quiver.Hom.op
        ((Under.forget e ⋙ F).map_preimage (X := Under.mk b₂.unop) (Y := Under.mk b₁.unop) g.unop)⟩
    · exact Quiver.Hom.unop_inj (congrArg CommaMorphism.right ((Under.forget e ⋙ F).map_injective
        (a₁ := Under.homMk (U := Under.mk b.unop) (V := Under.mk (b.unop ≫ g.unop)) g.unop rfl)
        (a₂ := Under.homMk (U := Under.mk b.unop) (V := Under.mk (b.unop ≫ g.unop)) g'.unop
          (congrArg Quiver.Hom.unop h.symm))
        (congrArg Quiver.Hom.unop h')))
  exact A.map fun A ↦ A.ofIso (F.op.mapIso ((prodIsProd _ _).conePointUniqueUpToIso hc))

end Cosquare

end NaturalAddition

end CategoryTheory
