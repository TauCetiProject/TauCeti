/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.Algebra.Category.CommAlgCat.CutsOutLocus
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Algebra.Category.CommAlgCat.Quotient

/-!
# The complement of a set of rational points

Let `F` be a presheaf on the affine site of a commutative ring `k`, and let `s ⊆ F(k)` be a set of
rational points. The subfunctor `TauCeti.FunctorOfPoints.offPoints s` of `F` consists of the points
none of whose values in fields comes from a point of `s`. Cohomology of `F` relative to
`offPoints s` is cohomology with support in `s`; this is the support condition for the classes of
rational points, and openness of `offPoints s` is what allows excision and Mayer–Vietoris to be
applied to it.

Here `F` is *separated* (`CategoryTheory.Functor.IsSeparated`, on commutative `k`-algebras) if it
has closed diagonal: for two points `x, y ∈ F(A)`, the maps `φ : A ⟶ B` with `F(φ) x = F(φ) y` are
those that kill a fixed ideal of `A`. This is not the sheaf-theoretic notion of a separated
presheaf. If `F` is separated and `s` is finite, `offPoints s` is open: the points coming from one
rational point form a closed subfunctor, and the fieldwise complement of a closed subfunctor is
open (`TauCeti.FunctorOfPoints.IsClosedSubfunctor.isOpenSubfunctor_of_mem_iff`).

## Main definitions

* `TauCeti.FunctorOfPoints.constPt z A`: the image in `F(A)` of `z ∈ F(k)` under `k → A`.
* `TauCeti.FunctorOfPoints.ComesFromPoints s A x`: the point `x ∈ F(A)` is the image of a point
  of `s`.
* `TauCeti.FunctorOfPoints.fromPoints s`: the subfunctor of the points that come from `s`.
* `TauCeti.FunctorOfPoints.offPoints s`: the points none of whose values in fields comes from `s`.

## Main results

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isOpenSubfunctor_of_mem_iff`: the points none of
  whose values in fields lies in a closed subfunctor form an open subfunctor.
* `TauCeti.FunctorOfPoints.isClosedSubfunctor_fromPoints_singleton`: for `F` separated, the points
  coming from one rational point form a closed subfunctor.
* `TauCeti.FunctorOfPoints.isOpenSubfunctor_offPoints`: for `F` separated and `s` finite,
  `offPoints s` is open.
* `TauCeti.FunctorOfPoints.mem_offPoints_iff_of_isField`: for `F` separated, a point with values in
  a field lies in `offPoints s` if and only if it does not come from `s`.
* `TauCeti.FunctorOfPoints.offPoints_union`, `TauCeti.FunctorOfPoints.offPoints_empty`: `offPoints`
  turns unions into intersections.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declarations `New.Variety.ComesFromPoints`,
  `New.Variety.offPoints`, `New.Variety.isOpenSubfunctor_offPoints`,
  `New.Variety.map_map_structureMap`); Apache 2.0, Copyright 2026 Anthropic, PBC. The definitions
  and statements are adapted from these declarations.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}

/-- The *constant point* of `F` with values in a `k`-algebra `A` given by `z ∈ F(k)`: the image of
`z` under the structure map `k → A`. -/
def constPt (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) : F.obj (op (op A)) :=
  F.map (ofHom (Algebra.ofId k A)).op.op z

/-- The defining formula of `TauCeti.FunctorOfPoints.constPt`. -/
lemma constPt_def (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) :
    constPt z A = F.map (ofHom (Algebra.ofId k A)).op.op z :=
  (rfl)

/-- Maps of `k`-algebras carry constant points to constant points. -/
@[simp]
lemma map_constPt (z : F.obj (op (op (of k k)))) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    F.map φ.op.op (constPt z A) = constPt z B := by
  rw [constPt, constPt, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  have h : ofHom (Algebra.ofId k A) ≫ φ = ofHom (Algebra.ofId k B) :=
    CommAlgCat.hom_ext (AlgHom.ext fun r ↦ φ.hom.commutes r)
  rw [h]

/-- The constant point with values in `k` given by `z` is `z`. -/
@[simp]
lemma constPt_self (z : F.obj (op (op (of k k)))) : constPt z (of k k) = z := by
  have h : ofHom (Algebra.ofId k k) = 𝟙 (of k k) := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  rw [constPt, h, op_id, op_id, Functor.map_id_apply]

/-- Morphisms of presheaves carry constant points to constant points. -/
@[simp]
lemma app_constPt {G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) :
    p.app _ (constPt z A) = constPt (p.app _ z) A :=
  NatTrans.naturality_apply p _ z

/-- A point `x ∈ F(A)` *comes from* a set `s` of rational points if it is the image of a point of
`s` under `k → A`. -/
def ComesFromPoints (s : Set (F.obj (op (op (of k k))))) (A : CommAlgCat.{u} k)
    (x : F.obj (op (op A))) : Prop :=
  ∃ z ∈ s, constPt z A = x

/-- Unfolds `TauCeti.FunctorOfPoints.ComesFromPoints`. -/
lemma comesFromPoints_iff {s : Set (F.obj (op (op (of k k))))} {A : CommAlgCat.{u} k}
    {x : F.obj (op (op A))} : ComesFromPoints s A x ↔ ∃ z ∈ s, constPt z A = x :=
  Iff.rfl

/-- A point that comes from `s` still does after any map of `k`-algebras. -/
lemma ComesFromPoints.map {s : Set (F.obj (op (op (of k k))))} {A B : CommAlgCat.{u} k}
    {x : F.obj (op (op A))} (h : ComesFromPoints s A x) (φ : A ⟶ B) :
    ComesFromPoints s B (F.map φ.op.op x) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z, hz, (map_constPt z φ).symm⟩

/-- A point comes from `{z}` if and only if it is the constant point given by `z`. -/
@[simp]
lemma comesFromPoints_singleton_iff {z : F.obj (op (op (of k k)))} {A : CommAlgCat.{u} k}
    {x : F.obj (op (op A))} : ComesFromPoints {z} A x ↔ constPt z A = x := by
  simp [comesFromPoints_iff]

/-- The subfunctor of the points of `F` that come from the set `s` of rational points. -/
def fromPoints (s : Set (F.obj (op (op (of k k))))) : Subfunctor F where
  obj A := {x | ComesFromPoints s A.unop.unop x}
  map f _ hx := hx.map f.unop.unop

/-- Membership in `fromPoints s`. -/
@[simp]
lemma mem_fromPoints_iff {s : Set (F.obj (op (op (of k k))))} {A : CommAlgCat.{u} k}
    {x : F.obj (op (op A))} : x ∈ (fromPoints s).obj (op (op A)) ↔ ComesFromPoints s A x :=
  Iff.rfl

/-- Let `G` be a closed subfunctor of `F`, and let `H` consist of the points none of whose values in
fields lies in `G`. Then `H` is open: for a point `x ∈ F(A)` and the ideal `J` of `A` cutting out
where `x` lies in `G`, a map `A ⟶ B` lands in `H` exactly when no map from `B` to a field kills `J`,
that is, when `J` generates the unit ideal of `B`. -/
theorem IsClosedSubfunctor.isOpenSubfunctor_of_mem_iff {G H : Subfunctor F}
    (hG : IsClosedSubfunctor G)
    (hH : ∀ (A : CommAlgCat.{u} k) (x : F.obj (op (op A))), x ∈ H.obj (op (op A)) ↔
      ∀ (K : CommAlgCat.{u} k) (φ : A ⟶ K), IsField K → F.map φ.op.op x ∉ G.obj (op (op K))) :
    IsOpenSubfunctor H := by
  refine (isOpenSubfunctor_iff _).2 fun A x ↦ ?_
  obtain ⟨J, hJ⟩ := (isClosedSubfunctor_iff _).1 hG A x
  refine ⟨J, fun B φ ↦ ?_⟩
  rw [Ideal.map_eq_top_iff_forall_isField_not_le_ker, hH]
  refine forall₃_congr fun K ψ _ ↦ not_congr ?_
  rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, hJ]
  exact ⟨fun h a ha ↦ RingHom.mem_ker.2 (h a ha), fun h a ha ↦ RingHom.mem_ker.1 (h ha)⟩

/-- The subfunctor of the points of `F` none of whose values in fields comes from the set `s` of
rational points. -/
def offPoints (s : Set (F.obj (op (op (of k k))))) : Subfunctor F where
  obj A := {x | ∀ (K : CommAlgCat.{u} k) (φ : A.unop.unop ⟶ K), IsField K →
    ¬ ComesFromPoints s K (F.map φ.op.op x)}
  map f x hx K φ hK := by
    simpa [op_comp, Functor.map_comp] using hx K (f.unop.unop ≫ φ) hK

/-- Membership in `offPoints s`. -/
@[simp]
lemma mem_offPoints_iff {s : Set (F.obj (op (op (of k k))))} {A : CommAlgCat.{u} k}
    {x : F.obj (op (op A))} :
    x ∈ (offPoints s).obj (op (op A)) ↔ ∀ (K : CommAlgCat.{u} k) (φ : A ⟶ K), IsField K →
      ¬ ComesFromPoints s K (F.map φ.op.op x) :=
  Iff.rfl

/-- On commutative `k`-algebras, `offPoints s` is the locus where no value in a field comes from
`s`. -/
lemma whiskerLeft_offPoints (s : Set (F.obj (op (op (of k k))))) :
    (offPoints s).whiskerLeft (opOp _) =
      (opOp (CommAlgCat.{u} k) ⋙ F).fieldLocus fun K x ↦ ¬ ComesFromPoints s K x := by
  ext A x
  rw [Subfunctor.mem_whiskerLeft_obj_iff, Functor.mem_fieldLocus_iff]
  exact mem_offPoints_iff

/-- Every point avoids the empty set of rational points. -/
@[simp]
lemma offPoints_empty : offPoints (∅ : Set (F.obj (op (op (of k k))))) = ⊤ := by
  ext ⟨⟨A⟩⟩ x
  simp [comesFromPoints_iff]

/-- A point avoids `s ∪ t` if and only if it avoids `s` and `t`. -/
lemma offPoints_union (s t : Set (F.obj (op (op (of k k))))) :
    offPoints (s ∪ t) = offPoints s ⊓ offPoints t := by
  ext ⟨⟨A⟩⟩ x
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_offPoints_iff, comesFromPoints_iff,
    Set.mem_union, or_and_right, exists_or, not_or, forall_and]

/-- `offPoints` reverses inclusions. -/
lemma offPoints_anti {s t : Set (F.obj (op (op (of k k))))} (h : s ⊆ t) :
    offPoints t ≤ offPoints s := by
  rw [← Set.union_eq_self_of_subset_left h, offPoints_union]
  exact inf_le_left

/-- A point with values in a field that avoids `s` does not come from `s`. -/
lemma not_comesFromPoints_of_mem_offPoints {s : Set (F.obj (op (op (of k k))))}
    {K : CommAlgCat.{u} k} (hK : IsField K) {x : F.obj (op (op K))}
    (hx : x ∈ (offPoints s).obj (op (op K))) : ¬ ComesFromPoints s K x := by
  simpa using mem_offPoints_iff.1 hx K (𝟙 K) hK

variable (hF : (opOp (CommAlgCat.{u} k) ⋙ F).IsSeparated
  (forget₂ (CommAlgCat.{u} k) CommRingCat))
include hF

/-- For a separated `F`, the points coming from one rational point `z` form a closed subfunctor:
`F(φ) x` is the constant point given by `z` exactly when `φ` kills the ideal where `x` and the
constant point agree. -/
theorem isClosedSubfunctor_fromPoints_singleton (z : F.obj (op (op (of k k)))) :
    IsClosedSubfunctor (fromPoints {z}) := (isClosedSubfunctor_iff _).2 fun A x ↦ by
  obtain ⟨J, hJ⟩ := Functor.isSeparated_iff.1 hF (constPt z A) x
  refine ⟨J, fun B φ ↦ ?_⟩
  rw [mem_fromPoints_iff, comesFromPoints_singleton_iff, ← map_constPt z φ]
  exact (hJ φ).trans
    ⟨fun h a ha ↦ RingHom.mem_ker.1 (h ha), fun h a ha ↦ RingHom.mem_ker.2 (h a ha)⟩

/-- For a separated `F` (`CategoryTheory.Functor.IsSeparated`, closed diagonal), the complement of
finitely many rational points is open. -/
theorem isOpenSubfunctor_offPoints {s : Set (F.obj (op (op (of k k))))} (hs : s.Finite) :
    IsOpenSubfunctor (offPoints s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact offPoints_empty (F := F) ▸ isOpenSubfunctor_top
  | @insert z s _ _ ih =>
    rw [Set.insert_eq, offPoints_union]
    exact ((isClosedSubfunctor_fromPoints_singleton hF z).isOpenSubfunctor_of_mem_iff
      fun _ _ ↦ mem_offPoints_iff).inf ih

/-- For a separated `F`, a point with values in a field avoids `s` if and only if it does not come
from `s`. -/
lemma mem_offPoints_iff_of_isField {s : Set (F.obj (op (op (of k k))))} {K : CommAlgCat.{u} k}
    (hK : IsField K) {x : F.obj (op (op K))} :
    x ∈ (offPoints s).obj (op (op K)) ↔ ¬ ComesFromPoints s K x := by
  refine ⟨not_comesFromPoints_of_mem_offPoints hK, fun h L φ hL ⟨z, hz, hzx⟩ ↦ h ⟨z, hz, ?_⟩⟩
  -- `φ` is injective, as `K` is a field and `L` is nontrivial, so `F.map φ` is injective.
  let : Field K := hK.toField
  have : Nontrivial L := hL.nontrivial
  exact hF.map_injective_of_injective φ (φ.hom : K →+* L).injective ((map_constPt z φ).trans hzx)

/-- Over a field `k` and for a separated `F`, a rational point avoids `s` if and only if it is not
in `s`. -/
lemma mem_offPoints_self_iff (hk : IsField k) {s : Set (F.obj (op (op (of k k))))}
    {z : F.obj (op (op (of k k)))} : z ∈ (offPoints s).obj (op (op (of k k))) ↔ z ∉ s := by
  rw [mem_offPoints_iff_of_isField hF hk]
  simp [comesFromPoints_iff]

end TauCeti.FunctorOfPoints
