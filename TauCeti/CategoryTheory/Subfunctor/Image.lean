/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Ranges and preimages of subfunctors

A subfunctor equal to the range of a monomorphism is isomorphic to its source
(`CategoryTheory.Subfunctor.isoOfRangeEq`); in particular pulling a subfunctor `U` back to a
subfunctor `G` gives `G ⊓ U` (`CategoryTheory.Subfunctor.preimageιIso`), and the preimage of a
subfunctor along an isomorphism is isomorphic to it. The range of the inclusion of two subfunctors
is a preimage (`CategoryTheory.Subfunctor.range_homOfLe`), and so is the range of a map corestricted
to a subfunctor (`CategoryTheory.Subfunctor.range_lift`). Along a monomorphism the preimage of an
image is the subfunctor itself (`CategoryTheory.Subfunctor.preimage_image_eq`). Image and preimage
form a Galois connection (`CategoryTheory.Subfunctor.gc_image_preimage`), so preimages are monotone
(`CategoryTheory.Subfunctor.preimage_mono`). Preimages commute with intersections and unions
(`CategoryTheory.Subfunctor.preimage_inf`, `CategoryTheory.Subfunctor.preimage_sup`), the
preimage of a subfunctor under its own inclusion is everything
(`CategoryTheory.Subfunctor.preimage_ι_self`), and inside `A` the intersection `A ⊓ B`
is the preimage of `B` (`CategoryTheory.Subfunctor.preimage_ι_inf`), so the preimage of `U` in `A`
depends only on `U ⊓ A` (`CategoryTheory.Subfunctor.preimage_ι_eq_of_inf_eq`); inclusions
`A ⟶ B` respect these preimages (`CategoryTheory.Subfunctor.preimage_ι_le_preimage_homOfLe`).
Restriction along a functor `G` preserves inclusions into a preimage and into a union of two
preimages (`CategoryTheory.Subfunctor.whiskerLeft_le_preimage_whiskerLeft`,
`CategoryTheory.Subfunctor.whiskerLeft_le_preimage_sup_preimage`). A subfunctor inside the union
of the preimages of `U` along `a` and of `W` along `b` lies in the preimage of `U × X ∪ V × W`
along `(a, b)` (`CategoryTheory.Subfunctor.le_preimage_prodLift_of_le_sup`). The range of a product
`p × q` of two maps consists of the pairs with components in the ranges of `p` and `q`
(`CategoryTheory.Subfunctor.range_prodMap`).

Maps into a subfunctor `B` of `Y` are the maps into `Y` whose range is contained in `B`
(`CategoryTheory.Subfunctor.homEquiv`).

Maps out of a union of ranges `⨆ i, range (f i)` are glued from maps on the sources of the `f i`
which agree on elements with the same image (`CategoryTheory.Subfunctor.exists_desc_iSup_range`),
and are determined by these restrictions (`CategoryTheory.Subfunctor.hom_ext_iSup_range`). A map
lands in the range of an idempotent iff the idempotent fixes it
(`CategoryTheory.Subfunctor.range_le_range_iff_of_idempotent`).
-/

public section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Subfunctor

section Range

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor :=
  asIso (toRange p) ≪≫
    { hom := homOfLe h.le
      inv := homOfLe h.ge
      hom_inv_id := by rw [← cancel_mono (range p).ι]; simp [homOfLe_ι]
      inv_hom_id := by rw [← cancel_mono G.ι]; simp [homOfLe_ι] }

/-- The isomorphism `isoOfRangeEq` is compatible with the inclusion of the subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  simp [isoOfRangeEq, homOfLe_ι, toRange_ι]

/-- The inverse of `isoOfRangeEq` followed by the monomorphism is the inclusion of the
subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_inv_comp (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).inv ≫ p = G.ι := by
  rw [Iso.inv_comp_eq, isoOfRangeEq_hom_ι]

/-- The image of the preimage of `G` along `p` is the part of `G` inside the range of `p`. -/
theorem image_preimage_eq_range_inf (G : Subfunctor F) (p : F' ⟶ F) :
    (G.preimage p).image p = range p ⊓ G := by
  ext X x
  simp only [image_obj, preimage_obj, min_obj, range_obj, Set.mem_image, Set.mem_preimage,
    Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hyx⟩, hyx ▸ hy⟩, fun ⟨⟨y, hyx⟩, hx⟩ ↦ ⟨y, hyx ▸ hx, hyx⟩⟩

/-- Along a monomorphism `p`, the preimage of the image of `G` is `G`. -/
@[simp]
theorem preimage_image_eq (G : Subfunctor F') (p : F' ⟶ F) [Mono p] :
    (G.image p).preimage p = G :=
  Subfunctor.ext (funext fun X ↦ Set.preimage_image_eq _
    ((mono_iff_injective (p.app X)).1 inferInstance))

/-- A monomorphism `p : F' ⟶ F` identifies `F'` with the subfunctor `range p` of `F`. If a
subfunctor `G` of `F'` is regarded in this way as a subfunctor of `range p`, its image in `F` is the
image of `G` along `p`. -/
theorem image_ι_preimage_inv_toRange (G : Subfunctor F') (p : F' ⟶ F) [Mono p] :
    (G.preimage (inv (toRange p))).image (range p).ι = G.image p := by
  have h : G.preimage (inv (toRange p)) = G.image (toRange p) := by
    conv_lhs => rw [← preimage_image_eq G (toRange p), ← preimage_comp, IsIso.inv_hom_id,
      preimage_id]
  rw [h, ← image_comp, toRange_ι]

/-- Pulling a subfunctor `U` back to a subfunctor `G` gives the subfunctor `G ⊓ U`, up to
isomorphism. -/
noncomputable def preimageιIso {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (U.preimage G.ι).toFunctor ≅ V.toFunctor :=
  isoOfRangeEq ((U.preimage G.ι).ι ≫ G.ι) (by
    rw [range_comp, range_ι, image_preimage_eq_range_inf, range_ι, h])

/-- The isomorphism `preimageιIso` is compatible with the inclusions into `F`. -/
@[reassoc (attr := simp)]
theorem preimageιIso_hom_ι {G U V : Subfunctor F} (h : G ⊓ U = V) :
    (preimageιIso h).hom ≫ V.ι = (U.preimage G.ι).ι ≫ G.ι :=
  isoOfRangeEq_hom_ι _ _

/-- The canonical map from the preimage of `G` along `p` to `G` acts on elements as `p`. -/
@[simp]
theorem coe_fromPreimage_app_apply (G : Subfunctor F) (p : F' ⟶ F) {X : C}
    (x : (G.preimage p).toFunctor.obj X) :
    dsimp% ((G.fromPreimage p).app X x).val = p.app X x.val := by
  simp [fromPreimage]

/-- Along an isomorphism `p`, the canonical map from the preimage of `G` to `G` is an
isomorphism. -/
instance isIso_fromPreimage (G : Subfunctor F) (p : F' ⟶ F) [IsIso p] :
    IsIso (G.fromPreimage p) := by
  have (X : C) : IsIso ((G.fromPreimage p).app X) := by
    rw [isIso_iff_bijective]
    exact Set.restrictPreimage_bijective (G.obj X) (asIso (p.app X)).toEquiv.bijective
  exact NatIso.isIso_of_isIso_app _

/-- A point of `B` lies in the preimage of `A` in `B` if and only if its underlying point of `F`
lies in `A`. -/
theorem mem_preimage_ι_obj_iff {A B : Subfunctor F} {X : C} (x : B.toFunctor.obj X) :
    x ∈ (A.preimage B.ι).obj X ↔ x.val ∈ A.obj X := by
  rw [preimage_obj, Set.mem_preimage, ι_app, TypeCat.ofHom_apply]

/-- The range of the inclusion `A ⟶ B` of two subfunctors of `F` is the preimage of `A` in `B`. -/
@[simp]
theorem range_homOfLe {A B : Subfunctor F} (h : A ≤ B) : range (homOfLe h) = A.preimage B.ι := by
  ext d x
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  subst ha
  exact a.prop

/-- The range of the map `F' ⟶ B` corresponding to a map `p : F' ⟶ F` with range in `B` is the
preimage in `B` of the range of `p`. -/
@[simp]
theorem range_lift {B : Subfunctor F} (p : F' ⟶ F) (h : range p ≤ B) :
    range (lift p h) = (range p).preimage B.ι := by
  ext d x
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

/-- The preimage of an intersection is the intersection of the preimages. -/
@[simp]
theorem preimage_inf (A B : Subfunctor F) (p : F' ⟶ F) :
    (A ⊓ B).preimage p = A.preimage p ⊓ B.preimage p :=
  rfl

/-- The preimage of a union is the union of the preimages. -/
@[simp]
theorem preimage_sup (A B : Subfunctor F) (p : F' ⟶ F) :
    (A ⊔ B).preimage p = A.preimage p ⊔ B.preimage p :=
  rfl

/-- If `p` lies in `U` along `a` or in `W` along `b`, then `(a p, b p)` lies in `U × X ∪ V × W`. -/
lemma le_preimage_prodLift_of_le_sup {V' V X : C ⥤ Type w} {U' : Subfunctor V'}
    {U : Subfunctor V} {W : Subfunctor X} {a : V' ⟶ V} {b : V' ⟶ X}
    (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    U' ≤ (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).preimage
      (prod.lift a b) := by
  simpa only [preimage_sup, ← preimage_comp, prod.lift_fst, prod.lift_snd] using h

/-- The range of `p × q` consists of the pairs whose components lie in the ranges of `p` and of
`q`. -/
@[simp]
theorem range_prodMap {G G' : C ⥤ Type w} (p : F' ⟶ F) (q : G' ⟶ G) :
    range (prod.map p q) = (range p).preimage (prod.fst : F ⨯ G ⟶ F) ⊓
      (range q).preimage (prod.snd : F ⨯ G ⟶ G) := by
  have h₁ {c : C} (y) : (prod.fst : F ⨯ G ⟶ F).app c ((prod.map p q).app c y) =
      p.app c ((prod.fst : F' ⨯ G' ⟶ F').app c y) :=
    ConcreteCategory.congr_hom (congr_app (prod.map_fst p q) c) y
  have h₂ {c : C} (y) : (prod.snd : F ⨯ G ⟶ G).app c ((prod.map p q).app c y) =
      q.app c ((prod.snd : F' ⨯ G' ⟶ G').app c y) :=
    ConcreteCategory.congr_hom (congr_app (prod.map_snd p q) c) y
  ext c x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, (h₁ y).symm⟩, ⟨_, (h₂ y).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨FunctorToTypes.prodMk a b, FunctorToTypes.prod_ext' _ _ _ _ _ ?_ ?_⟩
    · rw [h₁, FunctorToTypes.prodMk_fst, ha]
    · rw [h₂, FunctorToTypes.prodMk_snd, hb]

/-- Image and preimage of subfunctors along `p : F' ⟶ F` form a Galois connection. -/
theorem gc_image_preimage (p : F' ⟶ F) :
    GaloisConnection (fun A : Subfunctor F' ↦ A.image p) (fun B : Subfunctor F ↦ B.preimage p) :=
  fun A B ↦ image_le_iff A p B

/-- Preimage of subfunctors along `p : F' ⟶ F` is monotone. -/
theorem preimage_mono (A : Subfunctor F) {B : Subfunctor F} (h : A ≤ B) (p : F' ⟶ F) :
    A.preimage p ≤ B.preimage p :=
  (gc_image_preimage p).monotone_u h

/-- The preimage of a subfunctor under its own inclusion is everything. -/
@[simp]
theorem preimage_ι_self (A : Subfunctor F) : A.preimage A.ι = ⊤ :=
  (preimage_eq_top_iff A A.ι).2 (range_ι A).le

/-- Inside `A`, the intersection `A ⊓ B` is the preimage of `B`. -/
theorem preimage_ι_inf (A B : Subfunctor F) : (A ⊓ B).preimage A.ι = B.preimage A.ι := by
  rw [preimage_inf, preimage_ι_self, top_inf_eq]

/-- The preimage of `U` in `A` depends only on `U ⊓ A`. -/
theorem preimage_ι_eq_of_inf_eq (U U' A : Subfunctor F) (h : U' ⊓ A = U ⊓ A) :
    U'.preimage A.ι = U.preimage A.ι := by
  rw [← preimage_ι_inf A U', ← preimage_ι_inf A U, inf_comm A, inf_comm A, h]

/-- For `A ≤ B`, the inclusion `A ⟶ B` carries the preimage of `U` in `A` into that in `B`. -/
theorem preimage_ι_le_preimage_homOfLe (U : Subfunctor F) {A B : Subfunctor F} (h : A ≤ B) :
    U.preimage A.ι ≤ (U.preimage B.ι).preimage (homOfLe h) :=
  fun _ _ hx ↦ hx

/-- Restriction along `G` preserves an inclusion `U' ≤ U.preimage u` into a preimage. -/
lemma whiskerLeft_le_preimage_whiskerLeft {D : Type*} [Category* D] (G : D ⥤ C)
    {V' V : C ⥤ Type w} {U' : Subfunctor V'} {U : Subfunctor V} {u : V' ⟶ V}
    (h : U' ≤ U.preimage u) :
    U'.whiskerLeft G ≤ (U.whiskerLeft G).preimage (Functor.whiskerLeft G u) :=
  fun X _ hx ↦ (mem_whiskerLeft_obj_iff _ _ _).2
    (h (G.obj X) ((mem_whiskerLeft_obj_iff _ _ _).1 hx))

/-- Restriction along `G` preserves an inclusion `U' ≤ U.preimage a ⊔ W.preimage b`. -/
lemma whiskerLeft_le_preimage_sup_preimage {D : Type*} [Category* D] (G : D ⥤ C)
    {V' V X : C ⥤ Type w} {U' : Subfunctor V'} {U : Subfunctor V} {W : Subfunctor X}
    {a : V' ⟶ V} {b : V' ⟶ X} (h : U' ≤ U.preimage a ⊔ W.preimage b) :
    U'.whiskerLeft G ≤ (U.whiskerLeft G).preimage (Functor.whiskerLeft G a) ⊔
      (W.whiskerLeft G).preimage (Functor.whiskerLeft G b) :=
  fun Z _ hp ↦ Or.imp (mem_whiskerLeft_obj_iff _ _ _).2 (mem_whiskerLeft_obj_iff _ _ _).2
    (h (G.obj Z) ((mem_whiskerLeft_obj_iff _ _ _).1 hp))

end Range

section Gluing

variable {C : Type u} [Category.{v} C] {X Y : C ⥤ Type w}

/-- Factoring a map through a subfunctor and then a larger subfunctor agrees with the direct
factorization. -/
@[reassoc (attr := simp)]
lemma lift_homOfLe (f : Y ⟶ X) {U V : Subfunctor X} (hf : range f ≤ U) (hUV : U ≤ V) :
    lift f hf ≫ homOfLe hUV = lift f (hf.trans hUV) := by
  rw [← cancel_mono V.ι]
  simp

/-- Maps into a subfunctor `B` of `Y` are the maps into `Y` whose range is contained in `B`. -/
def homEquiv (X : C ⥤ Type w) (B : Subfunctor Y) :
    (X ⟶ B.toFunctor) ≃ {f : X ⟶ Y // range f ≤ B} where
  toFun φ := ⟨φ ≫ B.ι, (range_comp_le φ B.ι).trans_eq (range_ι B)⟩
  invFun f := lift f.val f.property
  left_inv φ := by rw [← cancel_mono B.ι, lift_ι]
  right_inv f := Subtype.ext (lift_ι _ _)

/-- The map into `Y` corresponding to a map into `B` is its composite with the inclusion. -/
@[simp]
lemma homEquiv_apply_coe {B : Subfunctor Y} (φ : X ⟶ B.toFunctor) :
    (homEquiv X B φ).val = φ ≫ B.ι :=
  (rfl)

/-- The map into `B` corresponding to a map into `Y` with range in `B` is its lift. -/
@[simp]
lemma homEquiv_symm_apply {B : Subfunctor Y} (f : {f : X ⟶ Y // range f ≤ B}) :
    (homEquiv X B).symm f = lift f.val f.property :=
  (rfl)

/-- **Gluing maps along a jointly surjective family.** Maps `g i : Z i ⟶ Y` glue to the union of
the ranges of maps `f i : Z i ⟶ X` as soon as `g i` and `g j` agree on all elements of `Z i` and
`Z j` with the same image in `X`. The maps `f i` need not be monomorphisms. -/
lemma exists_desc_iSup_range {ι : Type*} {Z : ι → C ⥤ Type w} (f : ∀ i, Z i ⟶ X) (g : ∀ i, Z i ⟶ Y)
    (h : ∀ i j n (z : (Z i).obj n) (w : (Z j).obj n), (f i).app n z = (f j).app n w →
      (g i).app n z = (g j).app n w) :
    ∃ φ : (⨆ i, range (f i) : Subfunctor X).toFunctor ⟶ Y,
      ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ = g i := by
  have hx {n : C} (x : (⨆ i, range (f i) : Subfunctor X).toFunctor.obj n) :
      ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x.val := by
    simpa using x.property
  choose i z hz using @hx
  refine ⟨{ app n := ↾fun x ↦ (g (i x)).app n (z x), naturality n m a := ?_ }, fun j ↦ ?_⟩
  · ext x
    simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, TypeCat.Fun.toFun_apply,
      ← NatTrans.naturality_apply]
    exact h _ _ _ _ _ (by
      rw [hz, NatTrans.naturality_apply, hz, toFunctor_map, TypeCat.ofHom_apply])
  · ext n x
    exact h _ _ _ _ _ (hz _)

/-- Maps out of the union of the ranges of maps `f i : Z i ⟶ X` are equal when their restrictions
to every `Z i` are. -/
lemma hom_ext_iSup_range {ι : Type*} {Z : ι → C ⥤ Type w} {f : ∀ i, Z i ⟶ X}
    {φ ψ : (⨆ i, range (f i) : Subfunctor X).toFunctor ⟶ Y}
    (h : ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ =
      lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ ψ) : φ = ψ := by
  ext n ⟨x, hx⟩
  obtain ⟨i, z, rfl⟩ : ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x := by simpa using hx
  exact congr($(h i).app n z)

/-- A map lands in the image of an idempotent iff it is fixed by it. -/
lemma range_le_range_iff_of_idempotent {Z : C ⥤ Type w} {s : X ⟶ X} (hs : s ≫ s = s) (z : Z ⟶ X) :
    range z ≤ range s ↔ z ≫ s = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hι : (range s).ι ≫ s = (range s).ι := by
      rw [← cancel_epi (toRange s), toRange_ι_assoc, hs,
        toRange_ι]
    rw [← lift_ι z h, Category.assoc, hι]
  · rw [← h]
    exact Subfunctor.range_comp_le _ _

end Gluing

end CategoryTheory.Subfunctor
