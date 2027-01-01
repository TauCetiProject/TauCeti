/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.CommAlgCat.Perfect

/-!
# The points of a functor on perfect algebras

Let `p` be a prime, `R` a commutative ring and `F` a functor on perfect `R`-algebras of
characteristic `p`, such as a perfect scheme, or an affine Grassmannian of Witt vector lattices, in
terms of its functor of points. This file defines the set of points of `F`: the elements of `F(K)`
for the perfect fields `K` over `R`, where `x ∈ F(K)` and `y ∈ F(L)` are the same point if they
agree over a common perfect extension field of `K` and `L`. If `F` is a perfect scheme, these are
the points of its underlying topological space. The definition is the one of
`TauCeti.AlgebraicGeometry.Spaces.pointSet` for presheaves on schemes, with perfect algebras as test
objects.

A natural map `f : G ⟶ F` is a *fieldwise embedding* if it is injective on points over perfect
fields and if one can test after an extension `K → L` of perfect fields whether a point of `F(K)`
comes from `G(K)`. Locally closed immersions have this property. The points of `G` over any perfect
field are then determined by the points of `F` over this field and the image of the point set of `G`
in that of `F`. No representability is needed, so the notion applies to loci in a functor which are
given by conditions on points.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.pointSet F`: the set of points of `F`, functorial in `F` by
  `TauCeti.FunctorOfPoints.Perfect.pointSet.map`.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding f`: the map `f` is a fieldwise embedding.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.pointSet.mk_eq_mk_iff`: when two points over perfect fields are
  the same point.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.map_injective`: fieldwise embeddings are
  injective on points.
* `TauCeti.FunctorOfPoints.Perfect.isFieldwiseEmbedding_ι_iff`: when the inclusion of a subfunctor
  is a fieldwise embedding.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.of_exists_ideal` and
  `TauCeti.FunctorOfPoints.Perfect.isFieldwiseEmbedding_ι_of_exists_ideal`: injective maps whose
  image is given by a locally closed condition are fieldwise embeddings.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.inf` and
  `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.preimage`: the condition passes to
  intersections and preimages of subfunctors.
* `TauCeti.FunctorOfPoints.Perfect.exists_ideal_map_mem_inf_iff`: intersections of subfunctors given
  by closed conditions are given by closed conditions.

## References

* [Stacks Project, Definition 66.4.1](https://stacks.math.columbia.edu/tag/03BU), for the points of
  an algebraic space.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat

universe v w u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

namespace FunctorOfPoints.Perfect

variable {F : PerfectFpAlgCat.{w} p R ⥤ Type v}

/-! ### The point set -/

/-- A point of `F` with values in a perfect field. -/
private structure FieldValuedPoint (F : PerfectFpAlgCat.{w} p R ⥤ Type v) where
  field : PerfectFpAlgCat.{w} p R
  isField : IsField field.obj
  point : F.obj field

/-- Two points with values in perfect fields are related if they agree over a common perfect
extension field. -/
private def fieldValuedPointSetoid (F : PerfectFpAlgCat.{w} p R ⥤ Type v) :
    Setoid (FieldValuedPoint F) where
  r x y := ∃ (E : PerfectFpAlgCat.{w} p R) (_ : IsField E.obj) (φ : x.field ⟶ E) (ψ : y.field ⟶ E),
    F.map φ x.point = F.map ψ y.point
  iseqv :=
    { refl x := ⟨x.field, x.isField, 𝟙 _, 𝟙 _, rfl⟩
      symm := fun ⟨E, hE, φ, ψ, h⟩ ↦ ⟨E, hE, ψ, φ, h.symm⟩
      trans := by
        rintro x y z ⟨E, hE, φ, ψ, h⟩ ⟨E', hE', φ', ψ', h'⟩
        obtain ⟨Ω, hΩ, i, j, hij⟩ :=
          PerfectFpAlgCat.exists_isField_comp_eq_comp y.isField hE hE' ψ φ'
        refine ⟨Ω, hΩ, φ ≫ i, ψ' ≫ j, ?_⟩
        rw [Functor.map_comp_apply, h, ← Functor.map_comp_apply, hij, Functor.map_comp_apply, h',
          ← Functor.map_comp_apply] }

/-- **The points of a functor on perfect algebras.** The points of `F` are the elements of `F(K)`
for perfect fields `K` over `R`, two of them being identified when they agree over a common perfect
extension field. -/
def pointSet (F : PerfectFpAlgCat.{w} p R ⥤ Type v) : Type (max u v (w + 1)) :=
  Quotient (fieldValuedPointSetoid F)

namespace pointSet

variable {K L : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) (hL : IsField L.obj)

/-- The point of `F` represented by an element of `F(K)`, for a perfect field `K`. -/
def mk (x : F.obj K) : pointSet F :=
  Quotient.mk (fieldValuedPointSetoid F) ⟨K, hK, x⟩

variable {hK hL} in
/-- Two elements over perfect fields represent the same point exactly when they agree over a common
perfect extension field. -/
theorem mk_eq_mk_iff {x : F.obj K} {y : F.obj L} :
    mk hK x = mk hL y ↔ ∃ (E : PerfectFpAlgCat.{w} p R) (_ : IsField E.obj) (φ : K ⟶ E)
      (ψ : L ⟶ E), F.map φ x = F.map ψ y :=
  Quotient.eq (r := fieldValuedPointSetoid F)

/-- Every point is represented by an element over a perfect field. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : pointSet F → Prop}
    (mk : ∀ (K : PerfectFpAlgCat.{w} p R) (hK : IsField K.obj) (x : F.obj K), P (mk hK x))
    (q : pointSet F) : P q :=
  Quotient.ind (fun x ↦ mk x.field x.isField x.point) q

/-- Every point is of the form `mk hK x`, for an element `x` of `F(K)` over a perfect field `K`. -/
theorem exists_mk_eq (q : pointSet F) :
    ∃ (K : PerfectFpAlgCat.{w} p R) (hK : IsField K.obj) (x : F.obj K), mk hK x = q := by
  induction q with | mk K hK x => exact ⟨K, hK, x, rfl⟩

/-- Extending the field does not change the point. -/
@[simp]
theorem mk_map (φ : K ⟶ L) (x : F.obj K) : mk hL (F.map φ x) = mk hK x :=
  mk_eq_mk_iff.2 ⟨L, hL, 𝟙 L, φ, by rw [Functor.map_id_apply]⟩

/-- A function of the elements of `F` over perfect fields which does not change under field
extensions defines a function of the points of `F`. -/
def lift {X : Sort*} (f : ∀ (K : PerfectFpAlgCat.{w} p R), IsField K.obj → F.obj K → X)
    (hf : ∀ ⦃K L : PerfectFpAlgCat.{w} p R⦄ (hK : IsField K.obj) (hL : IsField L.obj) (φ : K ⟶ L)
      (x : F.obj K), f L hL (F.map φ x) = f K hK x) : pointSet F → X :=
  Quotient.lift (fun x ↦ f x.field x.isField x.point) fun x y ⟨E, hE, φ, ψ, h⟩ ↦ by
    rw [← hf x.isField hE φ, h, hf y.isField hE ψ]

/-- The function defined by `f` on points has the values of `f`. -/
@[simp]
theorem lift_mk {X : Sort*} (f : ∀ (K : PerfectFpAlgCat.{w} p R), IsField K.obj → F.obj K → X)
    (hf : ∀ ⦃K L : PerfectFpAlgCat.{w} p R⦄ (hK : IsField K.obj) (hL : IsField L.obj) (φ : K ⟶ L)
      (x : F.obj K), f L hL (F.map φ x) = f K hK x) (x : F.obj K) :
    lift f hf (mk hK x) = f K hK x :=
  (rfl)

/-- The set of points is empty exactly when `F` has no points over perfect fields. -/
theorem isEmpty_iff : IsEmpty (pointSet F) ↔
    ∀ K : PerfectFpAlgCat.{w} p R, IsField K.obj → IsEmpty (F.obj K) :=
  ⟨fun _ _ hK ↦ ⟨fun x ↦ isEmptyElim (mk hK x)⟩,
    fun h ↦ ⟨fun x ↦ by induction x with | mk K hK x => exact (h K hK).false x⟩⟩

/-! ### Functoriality -/

variable {F G H : PerfectFpAlgCat.{w} p R ⥤ Type v}

/-- The map on points induced by a natural map. -/
def map (f : F ⟶ G) : pointSet F → pointSet G :=
  lift (fun _ hK x ↦ mk hK (f.app _ x)) fun _ _ hK hL φ x ↦ by
    rw [NatTrans.naturality_apply, mk_map hK hL]

@[simp]
theorem map_mk (f : F ⟶ G) (x : F.obj K) : map f (mk hK x) = mk hK (f.app K x) :=
  lift_mk _ _ _ _

@[simp]
theorem map_id : map (𝟙 F) = id := by
  ext x
  induction x with | mk K hK x => simp

theorem map_comp (f : F ⟶ G) (g : G ⟶ H) : map (f ≫ g) = map g ∘ map f := by
  ext x
  induction x with | mk K hK x => simp

@[simp]
theorem map_map (f : F ⟶ G) (g : G ⟶ H) (x : pointSet F) : map g (map f x) = map (f ≫ g) x :=
  congrFun (map_comp f g).symm x

end pointSet

/-! ### Fieldwise embeddings -/

variable {F G : PerfectFpAlgCat.{w} p R ⥤ Type v}

omit [Fact p.Prime] in
/-- A natural map `f : G ⟶ F` of functors on perfect algebras is a *fieldwise embedding* if it is
injective on points over perfect fields, and if a point of `F` over a perfect field `K` is in the
image of `f` as soon as this holds over some perfect extension field of `K`. -/
structure IsFieldwiseEmbedding (f : G ⟶ F) : Prop where
  injective {K : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) : Function.Injective (f.app K)
  mem_range_of_map_mem_range {K L : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj)
    (hL : IsField L.obj) (φ : K ⟶ L) {x : F.obj K} (hx : F.map φ x ∈ Set.range (f.app L)) :
    x ∈ Set.range (f.app K)

/-- A fieldwise embedding is injective on points. -/
theorem IsFieldwiseEmbedding.map_injective {f : G ⟶ F} (hf : IsFieldwiseEmbedding f) :
    Function.Injective (pointSet.map f) := by
  intro x y h
  induction x with | mk K hK x =>
  induction y with | mk L hL y =>
  rw [pointSet.map_mk, pointSet.map_mk, pointSet.mk_eq_mk_iff] at h
  obtain ⟨E, hE, φ, ψ, h⟩ := h
  exact pointSet.mk_eq_mk_iff.2 ⟨E, hE, φ, ψ, hf.injective hE (by
    rw [NatTrans.naturality_apply, h, NatTrans.naturality_apply])⟩

/-- If `f` is a fieldwise embedding, every element over a perfect field which represents a point in
the image of `f` is in the image of `f`. -/
theorem IsFieldwiseEmbedding.exists_app_eq {f : G ⟶ F} (hf : IsFieldwiseEmbedding f)
    {K : PerfectFpAlgCat.{w} p R} (hK : IsField K.obj) {x : F.obj K} {y : pointSet G}
    (h : pointSet.mk hK x = pointSet.map f y) :
    ∃ z : G.obj K, f.app K z = x ∧ pointSet.mk hK z = y := by
  have hx : x ∈ Set.range (f.app K) := by
    induction y with | mk L hL y =>
    rw [pointSet.map_mk, pointSet.mk_eq_mk_iff] at h
    obtain ⟨E, hE, φ, ψ, h⟩ := h
    exact hf.mem_range_of_map_mem_range hK hE φ
      ⟨G.map ψ y, by rw [h, NatTrans.naturality_apply]⟩
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z, rfl, hf.map_injective (by rw [pointSet.map_mk, h])⟩

omit [Fact p.Prime] in
/-- A map which is bijective on points over perfect fields is a fieldwise embedding. -/
theorem IsFieldwiseEmbedding.of_bijective {f : G ⟶ F}
    (hf : ∀ K : PerfectFpAlgCat.{w} p R, IsField K.obj → Function.Bijective (f.app K)) :
    IsFieldwiseEmbedding f where
  injective hK := (hf _ hK).injective
  mem_range_of_map_mem_range hK _ _ _ _ := (hf _ hK).surjective _

omit [Fact p.Prime] in
/-- **Locally closed conditions give fieldwise embeddings.** Let `f : G ⟶ F` be injective on points
over perfect fields. Suppose that for every `x ∈ F(A)` there are ideals `I` and `J` of `A` such that
a map `φ : A ⟶ B` carries `x` into the image of `f` exactly when `φ` sends `I` to zero and `J` to
the unit ideal. Then `f` is a fieldwise embedding. For a closed condition take `J = ⊤`, and for an
open condition `I = ⊥`. -/
theorem IsFieldwiseEmbedding.of_exists_ideal {f : G ⟶ F}
    (hf : ∀ K : PerfectFpAlgCat.{w} p R, IsField K.obj → Function.Injective (f.app K))
    (h : ∀ {A : PerfectFpAlgCat.{w} p R} (x : F.obj A), ∃ I J : Ideal A.obj,
      ∀ {B : PerfectFpAlgCat.{w} p R} (φ : A ⟶ B), F.map φ x ∈ Set.range (f.app B) ↔
        I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj) ∧
          J.map (φ.hom.hom : A.obj →+* B.obj) = ⊤) :
    IsFieldwiseEmbedding f where
  injective hK := hf _ hK
  mem_range_of_map_mem_range {K L} hK hL φ x hx := by
    let := hK.toField
    let := hL.toField
    obtain ⟨I, J, h⟩ := h x
    obtain ⟨hI, hJ⟩ := (h φ).1 hx
    -- The ideals of the field `K` are `⊥` and `⊤`, and `φ` is injective.
    have hI' : I = ⊥ := le_bot_iff.1 <|
      hI.trans_eq ((RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective _))
    have hJ' : J = ⊤ := J.eq_bot_or_top.resolve_left fun h' ↦ by simp [h'] at hJ
    simpa using (h (𝟙 K)).2 ⟨hI'.trans_le bot_le, by rw [hJ', Ideal.map_top]⟩

omit [Fact p.Prime] in
/-- The inclusion of a subfunctor `G` of `F` is a fieldwise embedding exactly when a point of `F`
over a perfect field lies in `G` as soon as it does so over some perfect extension field. -/
theorem isFieldwiseEmbedding_ι_iff {G : Subfunctor F} : IsFieldwiseEmbedding G.ι ↔
    ∀ {K L : PerfectFpAlgCat.{w} p R}, IsField K.obj → IsField L.obj → ∀ (φ : K ⟶ L) (x : F.obj K),
      F.map φ x ∈ G.obj L → x ∈ G.obj K := by
  refine ⟨fun h K L hK hL φ x hx ↦ ?_, fun h ↦ ⟨fun _ ↦ Subtype.val_injective, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := h.mem_range_of_map_mem_range hK hL φ ⟨⟨_, hx⟩, rfl⟩
    exact y.property
  · rintro K L hK hL φ x ⟨y, hy⟩
    exact ⟨⟨x, h hK hL φ x (hy ▸ y.property)⟩, rfl⟩

omit [Fact p.Prime] in
/-- If the inclusions of two subfunctors are fieldwise embeddings, so is that of their
intersection. -/
theorem IsFieldwiseEmbedding.inf {G G' : Subfunctor F} (hG : IsFieldwiseEmbedding G.ι)
    (hG' : IsFieldwiseEmbedding G'.ι) : IsFieldwiseEmbedding (G ⊓ G').ι :=
  isFieldwiseEmbedding_ι_iff.2 fun hK hL φ x hx ↦ by
    rw [Subfunctor.min_obj, Set.mem_inter_iff] at hx ⊢
    exact ⟨isFieldwiseEmbedding_ι_iff.1 hG hK hL φ x hx.1,
      isFieldwiseEmbedding_ι_iff.1 hG' hK hL φ x hx.2⟩

omit [Fact p.Prime] in
/-- If the inclusion of a subfunctor `G` of `F` is a fieldwise embedding, so is that of its
preimage under any natural map `f : F' ⟶ F`. -/
theorem IsFieldwiseEmbedding.preimage {F' : PerfectFpAlgCat.{w} p R ⥤ Type v} {G : Subfunctor F}
    (hG : IsFieldwiseEmbedding G.ι) (f : F' ⟶ F) : IsFieldwiseEmbedding (G.preimage f).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun hK hL φ x hx ↦ by
    rw [Subfunctor.preimage_obj, Set.mem_preimage, NatTrans.naturality_apply] at hx
    exact isFieldwiseEmbedding_ι_iff.1 hG hK hL φ (f.app _ x) hx

omit [Fact p.Prime] in
/-- The inclusion of a subfunctor `G` of `F` is a fieldwise embedding if for every `x ∈ F(A)` there
are ideals `I` and `J` of `A` such that a map `φ : A ⟶ B` carries `x` into `G(B)` exactly when `φ`
sends `I` to zero and `J` to the unit ideal. -/
theorem isFieldwiseEmbedding_ι_of_exists_ideal {G : Subfunctor F}
    (h : ∀ {A : PerfectFpAlgCat.{w} p R} (x : F.obj A), ∃ I J : Ideal A.obj,
      ∀ {B : PerfectFpAlgCat.{w} p R} (φ : A ⟶ B), F.map φ x ∈ G.obj B ↔
        I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj) ∧
          J.map (φ.hom.hom : A.obj →+* B.obj) = ⊤) :
    IsFieldwiseEmbedding G.ι :=
  .of_exists_ideal (fun _ _ ↦ Subtype.val_injective) fun x ↦ by simpa using h x

omit [Fact p.Prime] in
/-- **Intersections of closed conditions are closed.** Let `x ∈ F(A)`, and suppose that for each of
two subfunctors of `F` there is an ideal of `A` which a map `φ : A ⟶ B` sends to zero exactly when
it carries `x` into the subfunctor. Then there is such an ideal for their intersection. -/
theorem exists_ideal_map_mem_inf_iff {G G' : Subfunctor F} {A : PerfectFpAlgCat.{w} p R}
    {x : F.obj A}
    (hG : ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{w} p R} (φ : A ⟶ B),
      F.map φ x ∈ G.obj B ↔ I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj))
    (hG' : ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{w} p R} (φ : A ⟶ B),
      F.map φ x ∈ G'.obj B ↔ I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj)) :
    ∃ I : Ideal A.obj, ∀ {B : PerfectFpAlgCat.{w} p R} (φ : A ⟶ B),
      F.map φ x ∈ (G ⊓ G').obj B ↔ I ≤ RingHom.ker (φ.hom.hom : A.obj →+* B.obj) := by
  obtain ⟨I, hI⟩ := hG
  obtain ⟨J, hJ⟩ := hG'
  exact ⟨I ⊔ J, fun φ ↦ by rw [Subfunctor.min_obj, Set.mem_inter_iff, hI, hJ, sup_le_iff]⟩

omit [Fact p.Prime] in
/-- If the inclusion of the subfunctor `G` into `F` is a fieldwise embedding, then so is its
inclusion into every larger subfunctor. -/
theorem IsFieldwiseEmbedding.homOfLe {G G' : Subfunctor F} (hG : IsFieldwiseEmbedding G.ι)
    (h : G ≤ G') : IsFieldwiseEmbedding (Subfunctor.homOfLe h) where
  injective hK x y hxy := hG.injective hK <| by
    rw [← Subfunctor.homOfLe_ι h, NatTrans.comp_app, types_comp_apply, types_comp_apply, hxy]
  mem_range_of_map_mem_range := by
    rintro K L hK hL φ x ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hG.mem_range_of_map_mem_range hK hL φ (x := G'.ι.app K x) ⟨y, by
      rw [← Subfunctor.homOfLe_ι h, NatTrans.comp_app, types_comp_apply, hy,
        NatTrans.naturality_apply]⟩
    exact ⟨z, Subtype.ext (by simpa using hz)⟩

end FunctorOfPoints.Perfect

end TauCeti
