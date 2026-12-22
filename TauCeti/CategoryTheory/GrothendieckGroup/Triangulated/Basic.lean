/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.CategoryTheory.Triangulated.FullSubcategory

/-!
# Triangulated `K₀` of a pretriangulated category

The triangulated Grothendieck group `TauCeti.TriangulatedK0 C` of an essentially small
pretriangulated category `C` is the free abelian group on the isomorphism classes of objects
modulo the relations `[Y] = [X] + [Z]`, one for each distinguished triangle
`X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. It is the universal recipient of an invariant which is constant on
isomorphism classes and additive on distinguished triangles.

The construction is the presentation engine of
`TauCeti/CategoryTheory/GrothendieckGroup/Presentation.lean` applied to the triangle relations,
so the skeleton and shrink choices are made once and for all there, and the whole public API
below is phrased in terms of objects and distinguished triangles of `C`.

Unlike exact `K₀`, triangulated `K₀` sees the shift: the distinguished triangle
`X ⟶ 0 ⟶ X⟦1⟧ ⟶ X⟦1⟧` forces `[X⟦1⟧] = -[X]`, hence `[X⟦n⟧] = (-1)ⁿ[X]` for every integer `n`.
The sign is recorded by `Int.negOnePow`, so that one statement covers negative shifts as well.
The biproduct triangles are distinguished, so the class map is additive on biproducts and
`TauCeti.TriangulatedK0.fromSplit` compares split `K₀` with triangulated `K₀`.

## Main definitions

* `TauCeti.triangleRelation T`: the relation `[T.obj₂] - [T.obj₁] - [T.obj₃]` attached to a
  triangle, and `TauCeti.triangulatedRelations C` the family of those attached to the
  distinguished triangles.
* `TauCeti.TriangulatedK0 C`: triangulated `K₀`, with class map `TauCeti.TriangulatedK0.of`.
* `TauCeti.TriangulatedK0.AdditiveInvariant C G`: an isomorphism-invariant, triangle-additive
  function on objects, and `TauCeti.TriangulatedK0.lift` the bijection between such invariants and
  homomorphisms out of `K₀`.
* `TauCeti.TriangulatedK0.map` and `TauCeti.TriangulatedK0.mapEquiv`: functoriality for
  triangulated functors and invariance under triangulated equivalences.
* `TauCeti.TriangulatedK0.BiadditiveInvariant C D G`: a function on pairs of objects which is
  additive on distinguished triangles in each variable, and
  `TauCeti.TriangulatedK0.BiadditiveInvariant.bilift` its descent to a biadditive map.
* `TauCeti.TriangulatedK0.map₂`: the biadditive map induced by a bifunctor which is triangulated
  in each variable.
* `TauCeti.TriangulatedK0.fromSplit`: the canonical comparison from split `K₀`.
* `TauCeti.triangulatedObjectRelations C`: the triangle relations as integral combinations of
  objects, and `TauCeti.TriangulatedK0.isoClassModelEquiv m`: the canonical isomorphism from
  `TriangulatedK0 C` to the group they present over a model `m` of the isomorphism classes of `C`
  (`TauCeti.IsoClassModel`), such as a chosen skeleton.

## Main results

* `TauCeti.TriangulatedK0.of_distTriang`: the defining relation, with
  `TauCeti.TriangulatedK0.of_biprod` and `TauCeti.TriangulatedK0.of_eq_zero_of_isZero` its
  biproduct and zero-object consequences.
* `TauCeti.TriangulatedK0.of_fullSubcategory_distTriang`: in a full triangulated subcategory, a
  distinguished triangle of the ambient category with vertices in the subcategory gives the
  defining relation.
* `TauCeti.TriangulatedK0.of_shift_one` and `TauCeti.TriangulatedK0.of_shift`: the class of a
  shift, `[X⟦1⟧] = -[X]` and `[X⟦n⟧] = (-1)ⁿ[X]`;
  `TauCeti.TriangulatedK0.of_shift_eq_of_iff_even`: if `2 • [X] ≠ 0`, then `[X⟦n⟧] = [X]` exactly
  when `n` is even; `AddMonoidHom.map_map_triangulatedK0_of_shift`:
  its image `Z(v[X⟦n⟧]) = (-1)ⁿ Z(v[X])` under additive maps `v : K₀ →+ Λ` and `Z : Λ →+ M`, for
  any `Λ` with `[AddZero Λ]` and any `M` with `[SubtractionMonoid M]`.
* `TauCeti.TriangulatedK0.apply_of_obj_of_comp_map_eq` and `TauCeti.TriangulatedK0.comp_map_comp`:
  if `b ∘ K₀(F) = g ∘ a` for homomorphisms `a` out of `K₀(C)` and `b` out of `K₀(D)`, then
  `b [F(X)] = g (a [X])`, and such squares compose.
* `TauCeti.TriangulatedK0.of_surjective`: every element of triangulated `K₀` is the class of a
  single object, with `TauCeti.TriangulatedK0.mem_range_map_iff` and
  `TauCeti.TriangulatedK0.mem_range_map_ι_iff` characterizing the ranges of `map F` and `map P.ι`.
* `TauCeti.TriangulatedK0.lift`: the universal property. Triangle-additive invariants with
  values in `G` correspond bijectively to homomorphisms `TriangulatedK0 C →+ G`.
* `TauCeti.TriangulatedK0.BiadditiveInvariant.bilift_of_of` and
  `TauCeti.TriangulatedK0.BiadditiveInvariant.bilift_unique`: the two-variable universal property,
  and `TauCeti.TriangulatedK0.map₂_of_of`: a bifunctor sends `([X], [Y])` to `[F(X, Y)]`.
* `TauCeti.TriangulatedK0.fromSplit_surjective` and
  `TauCeti.TriangulatedK0.map_comp_fromSplit`: triangulated `K₀` is a quotient of split `K₀`,
  naturally in a triangulated functor.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Exercise II.9.15, where `K₀` of a triangulated category is presented by the distinguished
  triangles, and Section 6 for the presentation engine consumed here.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w w' w'' v v' v'' u u' u''

section Relations

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [EssentiallySmall.{w} C]

/-- The relation `[T.obj₂] - [T.obj₁] - [T.obj₃]` attached to a triangle. Triangulated `K₀`
imposes it for every distinguished triangle. -/
noncomputable def triangleRelation (T : Triangle C) : FreeAddCommGroup (ObjectCode C) :=
  freeOf T.obj₂ - freeOf T.obj₁ - freeOf T.obj₃

/-- The defining equation of `TauCeti.triangleRelation`. -/
@[simp]
lemma triangleRelation_def (T : Triangle C) :
    triangleRelation T = freeOf T.obj₂ - freeOf T.obj₁ - freeOf T.obj₃ := (rfl)

/-- An additive homomorphism annihilates the relation of a triangle exactly when it is additive
on that triangle. This evaluates a triangle relation once and for all, for both the quotient map
presenting triangulated `K₀` and the free extension of an invariant. -/
lemma map_triangleRelation_eq_zero_iff {G : Type*} [AddGroup G]
    (f : FreeAddCommGroup (ObjectCode C) →+ G) (T : Triangle C) :
    f (triangleRelation T) = 0 ↔ f (freeOf T.obj₂) = f (freeOf T.obj₁) + f (freeOf T.obj₃) := by
  rw [triangleRelation_def, sub_sub, map_sub, map_add, sub_eq_zero]

/-- The free map of a functor commuting with the shift carries the relation of a triangle to the
relation of its image. -/
lemma freeMap_triangleRelation {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
    [EssentiallySmall.{w'} D] (F : C ⥤ D) [F.CommShift ℤ] (T : Triangle C) :
    freeMap F (triangleRelation T) = triangleRelation (F.mapTriangle.obj T) := by
  simp only [triangleRelation_def, map_sub, freeMap_freeOf]
  rfl

end Relations

section TriangulatedRelations

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

/-- The family of triangle relations presenting the triangulated `K₀` of a pretriangulated
category. -/
def triangulatedRelations : Set (FreeAddCommGroup (ObjectCode C)) :=
  {r | ∃ T : Triangle C, T ∈ distTriang C ∧ r = triangleRelation T}

variable {C}

lemma mem_triangulatedRelations_iff {r : FreeAddCommGroup (ObjectCode C)} :
    r ∈ triangulatedRelations C ↔ ∃ T : Triangle C, T ∈ distTriang C ∧ r = triangleRelation T :=
  Iff.rfl

lemma triangleRelation_mem_triangulatedRelations {T : Triangle C} (hT : T ∈ distTriang C) :
    triangleRelation T ∈ triangulatedRelations C :=
  ⟨T, hT, rfl⟩

end TriangulatedRelations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [EssentiallySmall.{w'} D]

variable (C) in
/-- The Grothendieck group of an essentially small pretriangulated category: the free abelian
group on the isomorphism classes of objects, modulo `[Y] = [X] + [Z]` for every distinguished
triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. -/
def TriangulatedK0 : Type w := PresentedK0 (triangulatedRelations C)

instance : AddCommGroup (TriangulatedK0 C) :=
  inferInstanceAs (AddCommGroup (PresentedK0 (triangulatedRelations C)))

namespace TriangulatedK0

/-- The class of an object in triangulated `K₀`. -/
noncomputable def of (X : C) : TriangulatedK0 C := PresentedK0.of X

lemma of_congr {X Y : C} (e : X ≅ Y) : (of X : TriangulatedK0 C) = of Y :=
  PresentedK0.of_congr e

/-- **The defining relation of triangulated `K₀`**: the class of the middle term of a
distinguished triangle is the sum of the classes of its two outer terms. -/
theorem of_distTriang {T : Triangle C} (hT : T ∈ distTriang C) :
    (of T.obj₂ : TriangulatedK0 C) = of T.obj₁ + of T.obj₃ := by
  have h := (map_triangleRelation_eq_zero_iff
    (PresentedK0.mk (rels := triangulatedRelations C)) T).1
    (PresentedK0.mk_eq_zero_of_mem (triangleRelation_mem_triangulatedRelations hT))
  rwa [PresentedK0.mk_freeOf, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf] at h

/-- The defining relation of triangulated `K₀`, stated for a triangle presented by its three
maps. -/
theorem of_eq_add_of_distTriang {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) : (of Y : TriangulatedK0 C) = of X + of Z :=
  of_distTriang hT

/-- The class of the cone of a distinguished triangle is the difference of the classes of its
first two terms. -/
theorem of_eq_sub_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C) :
    (of T.obj₃ : TriangulatedK0 C) = of T.obj₂ - of T.obj₁ := by
  rw [of_distTriang hT, add_sub_cancel_left]

/-- The class of the zero object vanishes: it is the third term of the contractible triangle. -/
@[simp]
theorem of_zero : (of (0 : C) : TriangulatedK0 C) = 0 := by
  have h : (of (0 : C) : TriangulatedK0 C) = of (0 : C) + of (0 : C) :=
    of_eq_add_of_distTriang (contractible_distinguished (0 : C))
  simpa using h

/-- The class of an object which is zero vanishes. -/
@[simp]
theorem of_eq_zero_of_isZero {X : C} (hX : IsZero X) : (of X : TriangulatedK0 C) = 0 := by
  rw [of_congr (hX.iso (isZero_zero C)), of_zero]

/-- The class of a biproduct is the sum of the classes: the biproduct triangles are
distinguished. -/
@[simp]
theorem of_biprod (X Y : C) : (of (X ⊞ Y) : TriangulatedK0 C) = of X + of Y :=
  of_distTriang (binaryBiproductTriangle_distinguished X Y)

/-- **The class of a shift**: `[X⟦1⟧] = -[X]`, forced by the distinguished triangle
`X ⟶ 0 ⟶ X⟦1⟧ ⟶ X⟦1⟧`. -/
theorem of_shift_one (X : C) : (of (X⟦(1 : ℤ)⟧) : TriangulatedK0 C) = -of X :=
  eq_neg_of_add_eq_zero_right
    ((of_eq_add_of_distTriang (contractible_distinguished₂ X)).symm.trans of_zero)

/-- **The class of an iterated shift**: `[X⟦n⟧] = (-1)ⁿ[X]` for every integer `n`, the sign being
`Int.negOnePow n`. -/
@[simp]
theorem of_shift (n : ℤ) (X : C) :
    (of (X⟦n⟧) : TriangulatedK0 C) = (n.negOnePow : ℤ) • of X := by
  have hpred : ∀ m : ℤ, (m - 1).negOnePow = -m.negOnePow := fun m => by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  induction n using Int.induction_on with
  | zero => simp [of_congr ((shiftFunctorZero C ℤ).app X)]
  | succ n ih =>
    rw [of_congr ((shiftFunctorAdd' C (n : ℤ) 1 ((n : ℤ) + 1) rfl).app X), Functor.comp_obj,
      of_shift_one, ih, Int.negOnePow_succ, Units.val_neg, neg_zsmul]
  | pred n ih =>
    have h : (of (X⟦(-(n : ℤ))⟧) : TriangulatedK0 C) = -of (X⟦(-(n : ℤ) - 1)⟧) := by
      rw [of_congr ((shiftFunctorAdd' C (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by simp)).app X),
        Functor.comp_obj, of_shift_one]
    rw [hpred, Units.val_neg, neg_zsmul, ← ih, h, neg_neg]

/-- **A shift preserves a class not killed by `2` exactly when it is even.** If `2 • [X] = 0` then
every shift preserves `[X]`, since `[X⟦n⟧] = ±[X]`. -/
theorem of_shift_eq_of_iff_even {n : ℤ} {X : C} (hX : 2 • (of X : TriangulatedK0 C) ≠ 0) :
    (of (X⟦n⟧) : TriangulatedK0 C) = of X ↔ Even n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [Int.negOnePow_even n h]⟩
  by_contra hn
  rw [of_shift, Int.negOnePow_odd n (Int.not_even_iff_odd.1 hn), Units.val_neg, Units.val_one,
    neg_one_zsmul] at h
  exact hX (isSelfNeg_iff_two_nsmul_eq_zero.1 (isSelfNeg_iff.2 h))

/-- For additive maps `v : K₀ →+ Λ` and `Z : Λ →+ M`, a shift by `n` multiplies `Z(v[X])` by the
sign `Int.negOnePow n`. `Λ` needs only `[AddZero Λ]`, a zero and an addition with no laws, and `M`
needs `[SubtractionMonoid M]`. -/
theorem _root_.AddMonoidHom.map_map_triangulatedK0_of_shift {Λ M : Type*} [AddZero Λ]
    [SubtractionMonoid M] (Z : Λ →+ M)
    (v : TriangulatedK0 C →+ Λ) (n : ℤ) (X : C) :
    Z (v (of (X⟦n⟧))) = (n.negOnePow : ℤ) • Z (v (of X)) := by
  rw [of_shift, ← AddMonoidHom.comp_apply Z v, map_zsmul, AddMonoidHom.comp_apply]

/-- The image of the class map generates triangulated `K₀`. -/
theorem closure_range_of : AddSubgroup.closure (Set.range (of : C → TriangulatedK0 C)) = ⊤ :=
  PresentedK0.closure_range_of

/-- Induction on the classes of objects of `C`: no skeleton representative is ever mentioned. -/
@[elab_as_elim]
theorem induction_on {motive : TriangulatedK0 C → Prop} (x : TriangulatedK0 C)
    (zero : motive 0) (of : ∀ X : C, motive (TriangulatedK0.of X))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive x :=
  PresentedK0.induction_on x zero of add neg

/-- **Every element of triangulated `K₀` is the class of a single object**: sums are realised by
biproducts and negatives by shifts, since `[X⟦1⟧] = -[X]`. -/
theorem of_surjective : Function.Surjective (of : C → TriangulatedK0 C) := fun x => by
  induction x using induction_on with
  | zero => exact ⟨0, of_zero⟩
  | of X => exact ⟨X, rfl⟩
  | add x y hx hy =>
      obtain ⟨X, rfl⟩ := hx
      obtain ⟨Y, rfl⟩ := hy
      exact ⟨X ⊞ Y, of_biprod X Y⟩
  | neg x hx =>
      obtain ⟨X, rfl⟩ := hx
      exact ⟨X⟦(1 : ℤ)⟧, of_shift_one X⟩

section HomExt

variable {G : Type*} [AddMonoid G]

/-- Two homomorphisms out of triangulated `K₀` agreeing on the classes of objects are equal. -/
@[ext]
theorem hom_ext {f g : TriangulatedK0 C →+ G} (h : ∀ X : C, f (of X) = g (of X)) : f = g :=
  PresentedK0.hom_ext h

end HomExt

/-- A homomorphism into triangulated `K₀` whose range contains the class of every object is
surjective. -/
theorem surjective_of_forall_of_mem_range {G : Type*} [AddGroup G] {f : G →+ TriangulatedK0 C}
    (h : ∀ X : C, of X ∈ f.range) : Function.Surjective f :=
  PresentedK0.surjective_of_forall_of_mem_range h

variable {G : Type*} [AddCommGroup G]

variable (C) in
/-- An additive invariant for triangulated `K₀`: a function on objects of `C` additive on the
distinguished triangles. It is then constant on isomorphism classes
(`TauCeti.TriangulatedK0.AdditiveInvariant.map_iso`). These are exactly the data that factor
through `TauCeti.TriangulatedK0 C`; see `TauCeti.TriangulatedK0.lift`. -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on an object. -/
  obj : C → G
  /-- The value on the middle term of a distinguished triangle is the sum of the outer values. -/
  map_distTriang : ∀ ⦃T : Triangle C⦄, T ∈ distTriang C → obj T.obj₂ = obj T.obj₁ + obj T.obj₃

omit [EssentiallySmall.{w} C] in
/-- **An additive invariant takes equal values on isomorphic objects.** Additivity on distinguished
triangles alone forces invariance under isomorphisms of objects, which is the invariance the
presentation of triangulated `K₀` requires. -/
theorem AdditiveInvariant.map_iso (a : AdditiveInvariant C G) ⦃X Y : C⦄ (e : X ≅ Y) :
    a.obj X = a.obj Y := by
  have h0 : a.obj (0 : C) = 0 := by
    simpa using a.map_distTriang (contractible_distinguished (0 : C))
  have hT : Triangle.mk e.hom (0 : Y ⟶ (0 : C)) (0 : (0 : C) ⟶ X⟦(1 : ℤ)⟧) ∈ distTriang C :=
    (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance)
  simpa [h0] using (a.map_distTriang hT).symm

private def AdditiveInvariant.toPresented (a : AdditiveInvariant C G) :
    PresentedK0.AdditiveInvariant (triangulatedRelations C) G where
  obj := a.obj
  map_iso := a.map_iso
  map_rel := by
    rintro _ ⟨T, hT, rfl⟩
    rw [map_triangleRelation_eq_zero_iff, freeLift_freeOf a.map_iso,
      freeLift_freeOf a.map_iso, freeLift_freeOf a.map_iso]
    exact a.map_distTriang hT

/-- **The universal property of triangulated `K₀`**: triangle-additive invariants with values in
`G` correspond bijectively to additive homomorphisms `TriangulatedK0 C →+ G`. -/
noncomputable def lift : AdditiveInvariant C G ≃ (TriangulatedK0 C →+ G) where
  toFun a := PresentedK0.lift a.toPresented
  invFun f :=
    { obj := fun X => f (of X)
      map_distTriang := fun _ hT => by rw [of_distTriang hT, map_add] }
  left_inv a := by ext X; exact PresentedK0.lift_of a.toPresented X
  right_inv f := hom_ext fun X => PresentedK0.lift_of _ X

@[simp]
lemma lift_of (a : AdditiveInvariant C G) (X : C) : lift a (of X) = a.obj X :=
  PresentedK0.lift_of a.toPresented X

/-- Any homomorphism agreeing with a triangle-additive invariant on object classes is its induced
lift. -/
theorem lift_unique (a : AdditiveInvariant C G) (f : TriangulatedK0 C →+ G)
    (hf : ∀ X : C, f (of X) = a.obj X) : f = lift a :=
  hom_ext fun X => by rw [hf, lift_of]

@[simp]
lemma lift_symm_apply_obj (f : TriangulatedK0 C →+ G) (X : C) :
    ((lift (C := C) (G := G)).symm f).obj X = f (of X) := (rfl)

section Functoriality

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- A triangulated functor carries every chosen relation of the source into the relations of the
target. -/
private theorem mapsTo_triangulatedRelations :
    ∀ r ∈ triangulatedRelations C,
      freeMap F r ∈ AddSubgroup.closure (triangulatedRelations D) := by
  rintro _ ⟨T, hT, rfl⟩
  rw [freeMap_triangleRelation]
  exact AddSubgroup.subset_closure
    (triangleRelation_mem_triangulatedRelations (F.map_distinguished T hT))

/-- **Functoriality of triangulated `K₀`**: a triangulated functor induces a homomorphism of
triangulated Grothendieck groups. -/
noncomputable def map : TriangulatedK0 C →+ TriangulatedK0 D :=
  PresentedK0.map F (mapsTo_triangulatedRelations F)

@[simp]
lemma map_of (X : C) : map F (of X) = (of (F.obj X) : TriangulatedK0 D) :=
  PresentedK0.map_of F _ X

/-- Any homomorphism sending object classes to the classes of their images is the induced map. -/
theorem map_unique (f : TriangulatedK0 C →+ TriangulatedK0 D)
    (hf : ∀ X : C, f (of X) = (of (F.obj X) : TriangulatedK0 D)) : f = map F :=
  hom_ext fun X => by rw [hf, map_of]

variable (C) in
/-- The identity functor induces the identity of triangulated `K₀`. -/
@[simp]
theorem map_id : map (𝟭 C) = AddMonoidHom.id (TriangulatedK0 C) :=
  PresentedK0.map_id _

/-- The induced maps of a composite of triangulated functors compose. -/
@[simp]
theorem map_comp {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
    [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]
    [EssentiallySmall.{w''} K] (H : D ⥤ K) [H.CommShift ℤ] [H.IsTriangulated] :
    map (F ⋙ H) = (map H).comp (map F) :=
  PresentedK0.map_comp F H _ _ _

/-- Triangulated functors with isomorphic values on every object induce the same map. -/
theorem map_congr {F' : C ⥤ D} [F'.CommShift ℤ] [F'.IsTriangulated]
    (h : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X)) : map F = map F' :=
  PresentedK0.map_congr h _ _

variable {F} in
/-- If homomorphisms `a` and `b` out of the triangulated Grothendieck groups of `C` and `D` satisfy
`b ∘ K₀(F) = g ∘ a`, then `b [F(X)] = g (a [X])` for every object `X` of `C`. -/
theorem apply_of_obj_of_comp_map_eq {Λ Λ' : Type*} [AddZero Λ] [AddZero Λ']
    {a : TriangulatedK0 C →+ Λ} {b : TriangulatedK0 D →+ Λ'} {g : Λ →+ Λ'}
    (h : b.comp (map F) = g.comp a) (X : C) : b (of (F.obj X)) = g (a (of X)) := by
  simpa using DFunLike.congr_fun h (of X)

variable {F} in
/-- If `b ∘ K₀(F) = g ∘ a` and `c ∘ K₀(H) = g' ∘ b`, then `c ∘ K₀(F ⋙ H) = (g' ∘ g) ∘ a`. -/
theorem comp_map_comp {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
    [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]
    [EssentiallySmall.{w''} K] {H : D ⥤ K} [H.CommShift ℤ] [H.IsTriangulated] {Λ Λ' Λ'' : Type*}
    [AddZero Λ] [AddZero Λ'] [AddZero Λ''] {a : TriangulatedK0 C →+ Λ} {b : TriangulatedK0 D →+ Λ'}
    {c : TriangulatedK0 K →+ Λ''} {g : Λ →+ Λ'} {g' : Λ' →+ Λ''} (h : b.comp (map F) = g.comp a)
    (h' : c.comp (map H) = g'.comp b) : c.comp (map (F ⋙ H)) = (g'.comp g).comp a := by
  ext x
  obtain ⟨X, rfl⟩ := of_surjective x
  simp [apply_of_obj_of_comp_map_eq h', apply_of_obj_of_comp_map_eq h]

/-- An element of `TriangulatedK0 D` lies in the range of `map F` if and only if it is the class
of `F.obj X` for some object `X : C`. -/
theorem mem_range_map_iff {y : TriangulatedK0 D} :
    y ∈ (map F).range ↔ ∃ X : C, (of (F.obj X) : TriangulatedK0 D) = y := by
  rw [AddMonoidHom.mem_range, of_surjective.exists]
  simp only [map_of]

end Functoriality

section Equivalence

variable (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]

/-- **Equivalence invariance of triangulated `K₀`**: an equivalence whose functor is triangulated
induces an isomorphism of triangulated Grothendieck groups. The inverse functor inherits a
compatible shift and is triangulated (`CategoryTheory.Equivalence.commShiftInverse`,
`CategoryTheory.Equivalence.IsTriangulated.mk'`), so no data about it is needed. -/
noncomputable def mapEquiv : TriangulatedK0 C ≃+ TriangulatedK0 D :=
  letI := e.commShiftInverse ℤ
  letI : e.CommShift ℤ := e.commShift_of_functor ℤ
  letI : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  PresentedK0.mapEquiv e (mapsTo_triangulatedRelations e.functor)
    (mapsTo_triangulatedRelations e.inverse)

@[simp]
lemma mapEquiv_of (X : C) : mapEquiv e (of X) = (of (e.functor.obj X) : TriangulatedK0 D) :=
  PresentedK0.mapEquiv_of e _ _ X

@[simp]
lemma mapEquiv_symm_of (Y : D) :
    (mapEquiv e).symm (of Y) = (of (e.inverse.obj Y) : TriangulatedK0 C) :=
  PresentedK0.mapEquiv_symm_of e _ _ Y

/-- The homomorphism underlying equivalence invariance is the map induced by the functor. -/
@[simp]
lemma mapEquiv_toAddMonoidHom :
    ((mapEquiv e : TriangulatedK0 C ≃+ TriangulatedK0 D) : TriangulatedK0 C →+ TriangulatedK0 D) =
      map e.functor :=
  PresentedK0.mapEquiv_toAddMonoidHom e _ _

end Equivalence

section Biadditive

variable (C D) in
/-- A biadditive invariant for triangulated `K₀`: a function on pairs of objects which, in each
variable separately, is additive on distinguished triangles. It is then constant on isomorphism
classes in each variable, by `TauCeti.TriangulatedK0.AdditiveInvariant.map_iso`. These are exactly
the data that descend to a biadditive map `TriangulatedK0 C →+ TriangulatedK0 D →+ G`; see
`TauCeti.TriangulatedK0.BiadditiveInvariant.bilift` and
`TauCeti.TriangulatedK0.BiadditiveInvariant.bilift_unique`. -/
@[ext]
structure BiadditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on a pair of objects. -/
  obj : C → D → G
  /-- The invariant is additive on distinguished triangles in the first variable. -/
  map_distTriang₁ : ∀ ⦃T : Triangle C⦄, T ∈ distTriang C → ∀ Y : D,
    obj T.obj₂ Y = obj T.obj₁ Y + obj T.obj₃ Y
  /-- The invariant is additive on distinguished triangles in the second variable. -/
  map_distTriang₂ : ∀ (X : C) ⦃T : Triangle D⦄, T ∈ distTriang D →
    obj X T.obj₂ = obj X T.obj₁ + obj X T.obj₃

namespace BiadditiveInvariant

variable (a : BiadditiveInvariant C D G)

/-- Regard a triangle-additive invariant in two variables as an invariant for the two
`triangulatedRelations` presentations. -/
private def toPresented :
    PresentedK0.BiadditiveInvariant (triangulatedRelations C) (triangulatedRelations D) G :=
  let left (Y : D) : AdditiveInvariant C G :=
    { obj := fun X => a.obj X Y
      map_distTriang _ hT := a.map_distTriang₁ hT Y }
  let right (X : C) : AdditiveInvariant D G :=
    { obj := a.obj X
      map_distTriang _ hT := a.map_distTriang₂ X hT }
  { obj := a.obj
    map_iso₁ := fun {_ _} e Y => (left Y).map_iso e
    map_iso₂ := fun X {_ _} e => (right X).map_iso e
    map_rel₁ := fun r hr Y => (left Y).toPresented.map_rel r hr
    map_rel₂ := fun X => (right X).toPresented.map_rel }

/-- Descend a biadditive invariant through both triangulated Grothendieck groups. -/
noncomputable def bilift : TriangulatedK0 C →+ TriangulatedK0 D →+ G :=
  a.toPresented.bilift

/-- The two-variable descent evaluates on object classes as the original invariant. -/
@[simp]
lemma bilift_of_of (X : C) (Y : D) : a.bilift (of X) (of Y) = a.obj X Y := by
  rw [bilift]
  exact a.toPresented.bilift_of_of X Y

/-- The two-variable descent is the unique biadditive map with the prescribed values on pairs of
object classes. -/
theorem bilift_unique (b : TriangulatedK0 C →+ TriangulatedK0 D →+ G)
    (hb : ∀ (X : C) (Y : D), b (of X) (of Y) = a.obj X Y) : b = a.bilift := by
  rw [bilift]
  exact a.toPresented.bilift_unique b hb

end BiadditiveInvariant

variable {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [EssentiallySmall.{w''} K]
  (F : C ⥤ D ⥤ K) [∀ X, (F.obj X).CommShift ℤ] [∀ X, (F.obj X).IsTriangulated]
  [∀ Y, (F.flip.obj Y).CommShift ℤ] [∀ Y, (F.flip.obj Y).IsTriangulated]

/-- The class `[F(X, Y)]` of a bifunctor which is triangulated in each variable, as a biadditive
invariant. -/
private noncomputable def map₂Invariant : BiadditiveInvariant C D (TriangulatedK0 K) where
  obj X Y := of ((F.obj X).obj Y)
  map_distTriang₁ T hT Y := of_distTriang ((F.flip.obj Y).map_distinguished T hT)
  map_distTriang₂ X T hT := of_distTriang ((F.obj X).map_distinguished T hT)

/-- **Biadditivity of triangulated `K₀`**: a bifunctor which is triangulated in each variable
separately induces a biadditive map of triangulated Grothendieck groups, sending the pair of
classes `([X], [Y])` to `[F(X, Y)]`. No compatibility between the two commutations with the shift
is needed. -/
noncomputable def map₂ : TriangulatedK0 C →+ TriangulatedK0 D →+ TriangulatedK0 K :=
  (map₂Invariant F).bilift

/-- The biadditive map induced by a bifunctor sends a pair of object classes to the class of the
image of the pair. -/
@[simp]
lemma map₂_of_of (X : C) (Y : D) : map₂ F (of X) (of Y) = of ((F.obj X).obj Y) :=
  (map₂Invariant F).bilift_of_of X Y

end Biadditive

section FullSubcategory

variable (P : ObjectProperty C) [P.IsTriangulated] [EssentiallySmall.{w'} P.FullSubcategory]

omit [EssentiallySmall.{w} C] in
/-- In triangulated `K₀` of a full triangulated subcategory, a distinguished triangle of the
ambient category whose three vertices lie in the subcategory gives the defining relation. The
triangle need not be one of the subcategory: its connecting morphism is only required to exist in
the ambient category. -/
theorem of_fullSubcategory_distTriang {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : P T.obj₁)
    (h₂ : P T.obj₂) (h₃ : P T.obj₃) :
    (of (⟨T.obj₂, h₂⟩ : P.FullSubcategory) : TriangulatedK0 P.FullSubcategory) =
      of (⟨T.obj₁, h₁⟩ : P.FullSubcategory) + of (⟨T.obj₃, h₃⟩ : P.FullSubcategory) := by
  -- `T` is isomorphic to the image of a distinguished triangle of the subcategory.
  obtain ⟨T', hT', ⟨e⟩⟩ := P.exists_distTriang_mapTriangle_iso hT h₁ h₂
  rw [← of_congr (P.fullyFaithfulι.preimageIso (X := T'.obj₁) (Y := ⟨T.obj₁, h₁⟩)
      (Triangle.π₁.mapIso e)),
    ← of_congr (P.fullyFaithfulι.preimageIso (X := T'.obj₂) (Y := ⟨T.obj₂, h₂⟩)
      (Triangle.π₂.mapIso e)),
    ← of_congr (P.fullyFaithfulι.preimageIso (X := T'.obj₃) (Y := ⟨T.obj₃, h₃⟩)
      (Triangle.π₃.mapIso e))]
  exact of_distTriang hT'

/-- An element of `TriangulatedK0 C` lies in the range of `map P.ι` if and only if it is the
class of an object satisfying `P`. -/
theorem mem_range_map_ι_iff {x : TriangulatedK0 C} :
    x ∈ (map P.ι).range ↔ ∃ X : C, P X ∧ (of X : TriangulatedK0 C) = x := by
  rw [mem_range_map_iff]
  simp only [ObjectProperty.ι_obj]
  exact ⟨fun ⟨X, hX⟩ => ⟨X.obj, X.property, hX⟩, fun ⟨X, hP, hX⟩ => ⟨⟨X, hP⟩, hX⟩⟩

end FullSubcategory

section Comparison

variable (C) in
/-- **The canonical comparison from split `K₀` to triangulated `K₀`.** It is induced by the class
map, which respects the biproduct relations because the biproduct triangles are distinguished. -/
noncomputable def fromSplit : SplitK0 C →+ TriangulatedK0 C :=
  SplitK0.lift
    { obj := fun X => of X
      map_iso := fun _ _ e => of_congr e
      map_biprod := of_biprod }

@[simp]
lemma fromSplit_of (X : C) : fromSplit C (SplitK0.of X) = (of X : TriangulatedK0 C) :=
  SplitK0.lift_of _ X

/-- The canonical comparison out of split `K₀` is the unique homomorphism preserving the classes
of objects. -/
theorem fromSplit_unique (f : SplitK0 C →+ TriangulatedK0 C)
    (hf : ∀ X : C, f (SplitK0.of X) = (of X : TriangulatedK0 C)) : f = fromSplit C :=
  SplitK0.hom_ext fun X => by rw [hf, fromSplit_of]

/-- The canonical comparison out of split `K₀` is surjective: the classes of objects generate
triangulated `K₀`, so triangulated `K₀` is a quotient of split `K₀`. -/
theorem fromSplit_surjective : Function.Surjective (fromSplit C) :=
  surjective_of_forall_of_mem_range fun X => ⟨SplitK0.of X, fromSplit_of X⟩

/-- **Naturality of the comparison out of split `K₀`** in a triangulated functor, which is in
particular additive and so also acts on split `K₀`. -/
theorem map_comp_fromSplit (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    (map F).comp (fromSplit C) = (fromSplit D).comp (SplitK0.map F) :=
  SplitK0.hom_ext fun X => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromSplit_of, map_of,
      SplitK0.map_of, fromSplit_of]

end Comparison

end TriangulatedK0

section IsoClassModel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- The triangle relations `[T.obj₂] - [T.obj₁] - [T.obj₃]` of the distinguished triangles of
`C` as integral combinations of objects, before passing to isomorphism classes. Their codes are
the relations `TauCeti.triangulatedRelations C`, so they present triangulated `K₀` over every
model of the isomorphism classes of `C`. -/
def triangulatedObjectRelations : Set (FreeAddCommGroup C) :=
  {r | ∃ T : Triangle C, T ∈ distTriang C ∧ r = .of T.obj₂ - .of T.obj₁ - .of T.obj₃}

/-- Membership in the family of object-level triangle relations. -/
@[simp]
lemma mem_triangulatedObjectRelations_iff {r : FreeAddCommGroup C} :
    r ∈ triangulatedObjectRelations C ↔
      ∃ T : Triangle C, T ∈ distTriang C ∧ r = .of T.obj₂ - .of T.obj₁ - .of T.obj₃ :=
  (Iff.rfl)

variable [EssentiallySmall.{w} C]

/-- The codes of the object-level triangle relations are the triangle relations presenting
triangulated `K₀`. -/
lemma image_triangulatedObjectRelations :
    FreeAddCommGroup.map objectCode '' triangulatedObjectRelations C = triangulatedRelations C := by
  ext r
  simp [mem_triangulatedRelations_iff, freeOf_def, eq_comm]

namespace TriangulatedK0

variable {I J : Type*}

/-- Triangulated `K₀` presented over a model `m` of the isomorphism classes of `C`: the canonical
isomorphism from `TriangulatedK0 C` to the free abelian group on the index type of `m` modulo the
codes of the triangle relations. It preserves the class of every object, so triangulated `K₀`
does not depend on the skeleton used to build it. -/
noncomputable def isoClassModelEquiv (m : IsoClassModel C I) :
    TriangulatedK0 C ≃+ m.K0 (triangulatedObjectRelations C) :=
  IsoClassModel.K0.presentedK0Equiv m image_triangulatedObjectRelations

@[simp]
lemma isoClassModelEquiv_of (m : IsoClassModel C I) (X : C) :
    isoClassModelEquiv m (of X) = IsoClassModel.K0.of X :=
  IsoClassModel.K0.presentedK0Equiv_of _ X

@[simp]
lemma isoClassModelEquiv_symm_of (m : IsoClassModel C I) (X : C) :
    (isoClassModelEquiv m).symm (IsoClassModel.K0.of X) = of X :=
  IsoClassModel.K0.presentedK0Equiv_symm_of _ X

/-- The presentations of triangulated `K₀` over two models differ by the canonical isomorphism
`TauCeti.IsoClassModel.K0.equiv` between them. -/
@[simp]
lemma isoClassModelEquiv_trans_equiv (m : IsoClassModel C I) (m' : IsoClassModel C J) :
    (isoClassModelEquiv m).trans (IsoClassModel.K0.equiv m m' (triangulatedObjectRelations C)) =
      isoClassModelEquiv m' :=
  AddEquiv.toAddMonoidHom_injective (hom_ext fun X => by simp)

end TriangulatedK0

end IsoClassModel

end TauCeti
