/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.Quasicategory.Core

/-!
# Comparing the two homotopy categories of a quasicategory

Mathlib constructs the homotopy category of an arbitrary simplicial set by generators and
relations, and also constructs the homotopy category of a 2-truncated quasicategory by taking
homotopy classes of edges. For a quasicategory the two constructions agree. The comparison
functors here fix the vertices and the classes of edges, and are mutually inverse.

In particular an edge is an equivalence exactly when its class in the generators-and-relations
homotopy category is invertible. This is the form needed when using comparison functors out
of that homotopy category, for example for the differential graded nerve. The class of an
equivalence is invertible in any simplicial set
(`SSet.Edge.IsEquivalence.isIso_homotopyCategoryHomMk`). In a quasicategory, edges with the same
class are equivalences together (`SSet.Edge.isEquivalence_iff_of_homMk_eq`).

The comparison also describes the generators-and-relations homotopy category of a quasicategory
directly: every morphism between two vertices is the class of an edge
(`SSet.HomotopyCategory.homMk_surjective`), two edges have the same class exactly when a
`2`-simplex exhibits one as a composite of the identity and the other
(`SSet.HomotopyCategory.homMk_eq_homMk_iff`), every isomorphism between two vertices is the class of
an equivalence (`CategoryTheory.Iso.exists_isEquivalence_homMk_eq_hom`), the class of an edge is
the composite of the classes of two others exactly when a `2`-simplex exhibits it as their composite
(`SSet.HomotopyCategory.homMk_comp_homMk_eq_iff`), and two vertices are isomorphic exactly when an
equivalence joins them (`SSet.HomotopyCategory.nonempty_iso_mk_iff`). Consequently a map into a
quasicategory is essentially surjective on homotopy categories exactly when every vertex of the
target is joined by an equivalence to a vertex of the image
(`SSet.essSurj_mapHomotopyCategory_iff`). For a constant map from a nonempty simplicial set to a
connected Kan complex this always holds (`SSet.essSurj_mapHomotopyCategory_const`).

For arbitrary simplicial sets, two edges with the same underlying `1`-simplex have the same class
up to identifications of their endpoints
(`SSet.HomotopyCategory.congr_eqToHom_comp_homMk_comp_eqToHom`), in particular up to an isomorphism
of their targets when they have the same source (`SSet.HomotopyCategory.exists_iso_of_edge_eq`). A
composite of two classes of edges is the class of a third exactly when it is so after identifying
the endpoints (`SSet.Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff`), taking opposite edges gives a functor
to the opposite of the homotopy category of the opposite simplicial set
(`SSet.HomotopyCategory.toOp`), so edges with the same class have opposites with the same class
(`SSet.HomotopyCategory.homMk_op_congr`), and the induced functors of homotopy categories preserve
identities and composition (`SSet.mapHomotopyCategory_id`, `SSet.mapHomotopyCategory_comp`). The
image of a degenerate edge has invertible class
(`SSet.Edge.isIso_homotopyCategoryHomMk_map_mk'_σ_zero`), and the image of an
edge `(a, b)` of a product has invertible class as soon as the images of `(a, σ₀ y₀)` and
`(σ₀ x₁, b)` do, as it is their composite
(`SSet.Edge.isIso_homotopyCategoryHomMk_map_mk'_tensor`). On morphisms, compatibility with
composition is `SSet.mapHomotopyCategory_comp_map`.

For an arbitrary simplicial-set map, `SSet.HomotopyCategory.edgeClass` represents the image of
an edge with endpoints transported by equalities; its congruence and composition lemmas do not
require a quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and §1.2.4.
-/

public section

open CategoryTheory SimplicialObject.Truncated
open scoped Simplicial

namespace SSet.Truncated

universe u

variable (X : Truncated.{u} 2) [Quasicategory₂ X]

namespace HomotopyCategory₂

/-- From homotopy classes of edges to the generators-and-relations homotopy category. -/
noncomputable def toHomotopyCategory : HomotopyCategory₂ X ⥤ X.HomotopyCategory :=
  desc HomotopyCategory.mk (fun e ↦ HomotopyCategory.homMk e)
    HomotopyCategory.homMk_id (fun h ↦ HomotopyCategory.homMk_comp_homMk h)

/-- The comparison fixes vertices. -/
@[simp]
lemma toHomotopyCategory_obj_mk (x : X _⦋0⦌₂) :
    (toHomotopyCategory X).obj (mk x) = HomotopyCategory.mk x :=
  (rfl)

/-- The comparison sends an edge class to the same edge in the generators-and-relations
homotopy category. -/
@[simp]
lemma toHomotopyCategory_map_homMk {x y : X _⦋0⦌₂} (e : Edge x y) :
    (toHomotopyCategory X).map (homMk e) =
      eqToHom (toHomotopyCategory_obj_mk X x) ≫ HomotopyCategory.homMk e ≫
        eqToHom (toHomotopyCategory_obj_mk X y).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  unfold toHomotopyCategory
  exact heq_of_eq (desc_map_homMk ..)

end HomotopyCategory₂

namespace HomotopyCategory

/-- From the generators-and-relations homotopy category to homotopy classes of edges. -/
noncomputable def toHomotopyCategory₂ : X.HomotopyCategory ⥤ HomotopyCategory₂ X :=
  lift HomotopyCategory₂.mk (fun e ↦ HomotopyCategory₂.homMk e)
    (fun x ↦ HomotopyCategory₂.homMk_id (.mk x))
    (fun h ↦ h.homotopyCategory₂_fac)

/-- The inverse comparison fixes vertices. -/
@[simp]
lemma toHomotopyCategory₂_obj_mk (x : X _⦋0⦌₂) :
    (toHomotopyCategory₂ X).obj (mk x) = HomotopyCategory₂.mk x :=
  lift_obj_mk ..

/-- The inverse comparison sends an edge to its homotopy class. -/
@[simp]
lemma toHomotopyCategory₂_map_homMk {x y : X _⦋0⦌₂} (e : Edge x y) :
    (toHomotopyCategory₂ X).map (homMk e) =
      eqToHom (toHomotopyCategory₂_obj_mk X x) ≫ HomotopyCategory₂.homMk e ≫
        eqToHom (toHomotopyCategory₂_obj_mk X y).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  unfold toHomotopyCategory₂
  exact heq_of_eq (lift_map_homMk ..)

/-- Taking homotopy classes of edges and then imposing the composition relations is the
identity on the generators-and-relations homotopy category. -/
@[simp]
lemma toHomotopyCategory₂_comp_toHomotopyCategory :
    toHomotopyCategory₂ X ⋙ HomotopyCategory₂.toHomotopyCategory X = 𝟭 _ := by
  refine functor_ext (fun _ ↦ by simp) ?_
  intro x y e
  simp [eqToHom_map]

end HomotopyCategory

namespace HomotopyCategory₂

/-- Imposing the composition relations and then taking homotopy classes of edges is the
identity on the edge-class homotopy category. -/
@[simp]
lemma toHomotopyCategory_comp_toHomotopyCategory₂ :
    toHomotopyCategory X ⋙ HomotopyCategory.toHomotopyCategory₂ X = 𝟭 _ := by
  refine functor_ext (fun _ ↦ by simp) ?_
  intro x y e
  simp [eqToHom_map]

/-- The edge-class and generators-and-relations homotopy categories are canonically equivalent,
by functors which are inverse on the nose. -/
noncomputable def equivalence : HomotopyCategory₂ X ≌ X.HomotopyCategory where
  functor := toHomotopyCategory X
  inverse := HomotopyCategory.toHomotopyCategory₂ X
  unitIso := eqToIso (toHomotopyCategory_comp_toHomotopyCategory₂ X).symm
  counitIso := eqToIso (HomotopyCategory.toHomotopyCategory₂_comp_toHomotopyCategory X)
  functor_unitIso_comp _ := by simp [eqToHom_map]

/-- The forward functor of the comparison equivalence is the canonical edge-class map. -/
@[simp]
lemma equivalence_functor : (equivalence X).functor = toHomotopyCategory X :=
  (rfl)

/-- The inverse functor of the comparison equivalence sends edges to their homotopy classes. -/
@[simp]
lemma equivalence_inverse : (equivalence X).inverse = HomotopyCategory.toHomotopyCategory₂ X :=
  (rfl)

instance : (toHomotopyCategory X).IsEquivalence :=
  (equivalence X).isEquivalence_functor

end HomotopyCategory₂

end SSet.Truncated

namespace SSet.Edge

/-- In any simplicial set, the class of an equivalence in the generators-and-relations homotopy
category is an isomorphism, with inverse the class of an inverse edge. -/
lemma IsEquivalence.isIso_homotopyCategoryHomMk {X : SSet.{u}} {x y : X _⦋0⦌} {e : X.Edge x y}
    (he : e.IsEquivalence) : IsIso (HomotopyCategory.homMk e) :=
  ⟨HomotopyCategory.homMk he.invStruct.inv,
    (HomotopyCategory.homMk_comp_homMk he.invStruct.homInvId).trans (HomotopyCategory.homMk_id x),
    (HomotopyCategory.homMk_comp_homMk he.invStruct.invHomId).trans (HomotopyCategory.homMk_id y)⟩

/-- In any simplicial set, two edges with the same underlying `1`-simplex have classes in the
homotopy category that are isomorphisms together. -/
lemma isIso_homotopyCategoryHomMk_iff_of_edge_eq {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    {e : X.Edge x₀ x₁} {e' : X.Edge y₀ y₁} (h : e.edge = e'.edge) :
    IsIso (HomotopyCategory.homMk e) ↔ IsIso (HomotopyCategory.homMk e') := by
  obtain rfl : x₀ = y₀ := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : x₁ = y₁ := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- The image of a degenerate edge under a map of simplicial sets has invertible class in the
homotopy category: it is the class of the identity of the image vertex. -/
lemma isIso_homotopyCategoryHomMk_map_mk'_σ_zero {X Z : SSet.{u}} (φ : X ⟶ Z) (x : X _⦋0⦌) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' (X.σ 0 x)).map φ)) := by
  rw [isIso_homotopyCategoryHomMk_iff_of_edge_eq (e' := Edge.id (φ.app _ x))
    (by rw [Edge.map_edge, Edge.mk'_edge, Edge.id_edge, σ_naturality_apply]),
    HomotopyCategory.homMk_id]
  infer_instance

open MonoidalCategory in
/-- In the homotopy category, the image under a map `φ : X ⊗ Y ⟶ Z` of an edge `(a, b)` of a
product is invertible as soon as the images of `(a, σ₀ y₀)` and `(σ₀ x₁, b)` are, where `y₀` is the
source of `b` and `x₁` the target of `a`: the `2`-simplex `(σ₁ a, σ₀ b)` exhibits `(a, b)` as the
composite of these two edges.

The decomposition follows Mathlib's
`SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk` for `2`-truncated
simplicial sets, which composes the same two edges through `SSet.Truncated.Edge.CompStruct.tensor`
of `CompStruct.compId` and `CompStruct.idComp`. -/
lemma isIso_homotopyCategoryHomMk_map_mk'_tensor {X Y Z : SSet.{u}} (φ : X ⊗ Y ⟶ Z)
    (a : X _⦋1⦌) (b : Y _⦋1⦌)
    (h₁ : IsIso (HomotopyCategory.homMk
      ((Edge.mk' ((a, Y.σ 0 (Y.δ 1 b)) : (X ⊗ Y) _⦋1⦌)).map φ)))
    (h₂ : IsIso (HomotopyCategory.homMk
      ((Edge.mk' ((X.σ 0 (X.δ 0 a), b) : (X ⊗ Y) _⦋1⦌)).map φ))) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' ((a, b) : (X ⊗ Y) _⦋1⦌)).map φ)) := by
  have h := (CompStruct.compId (Edge.mk' a)).tensor (CompStruct.idComp (Edge.mk' b))
  have : IsIso (HomotopyCategory.homMk (((Edge.mk' a).tensor (.id (Y.δ 1 b))).map φ)) :=
    (isIso_homotopyCategoryHomMk_iff_of_edge_eq (by simp only [Edge.map_edge, Edge.tensor_edge,
      Edge.mk'_edge, Edge.id_edge])).1 h₁
  have : IsIso (HomotopyCategory.homMk (((Edge.id (X.δ 0 a)).tensor (Edge.mk' b)).map φ)) :=
    (isIso_homotopyCategoryHomMk_iff_of_edge_eq (by simp only [Edge.map_edge, Edge.tensor_edge,
      Edge.mk'_edge, Edge.id_edge])).1 h₂
  refine (isIso_homotopyCategoryHomMk_iff_of_edge_eq
    (e' := ((Edge.mk' a).tensor (Edge.mk' b)).map φ)
    (by simp only [Edge.map_edge, Edge.tensor_edge, Edge.mk'_edge])).2 ?_
  rw [← HomotopyCategory.homMk_comp_homMk (h.map φ)]
  infer_instance

variable {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}

/-- An edge of a quasicategory is an equivalence exactly when its class in the
generators-and-relations homotopy category is an isomorphism. -/
lemma isEquivalence_iff_isIso_homotopyCategoryHomMk (e : X.Edge x y) :
    e.IsEquivalence ↔ IsIso (HomotopyCategory.homMk e) := by
  rw [isEquivalence_iff_isIso,
    ← isIso_iff_of_reflects_iso _ (Truncated.HomotopyCategory₂.toHomotopyCategory _),
    Truncated.HomotopyCategory₂.toHomotopyCategory_map_homMk]
  simp [HomotopyCategory.homMk]

/-- Being an equivalence of a quasicategory depends only on the class of an edge in the homotopy
category. -/
lemma isEquivalence_iff_of_homMk_eq {e e' : X.Edge x y}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    e.IsEquivalence ↔ e'.IsEquivalence := by
  rw [isEquivalence_iff_isIso_homotopyCategoryHomMk, h,
    isEquivalence_iff_isIso_homotopyCategoryHomMk]

end SSet.Edge

namespace SSet.HomotopyCategory


variable {Q Q' T : SSet.{u}}

/-- For a map `q : Q ⟶ T` and an edge `η` of `Q`, the class of `q η` in the homotopy category of
`T`, as a morphism between any two vertices equal to the endpoints of `q η`. -/
noncomputable def edgeClass (q : Q ⟶ T) {a b : Q _⦋0⦌} (η : Q.Edge a b) {z z' : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z') : mk z ⟶ mk z' :=
  homMk (Edge.mk (q.app _ η.edge) (by rw [← h, ← δ_naturality_apply, η.src_eq])
    (by rw [← h', ← δ_naturality_apply, η.tgt_eq]))

/-- The transported image class is represented by the mapped edge with its endpoints changed. -/
lemma edgeClass_eq_homMk (q : Q ⟶ T) {a b : Q _⦋0⦌} (η : Q.Edge a b) {z z' : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z') :
    edgeClass q η h h' = homMk ((η.map q).ofEq h h') :=
  (rfl)

/-- `SSet.HomotopyCategory.edgeClass q η` depends only on the edge `q η`. -/
lemma edgeClass_congr {q : Q ⟶ T} {q' : Q' ⟶ T} {a b : Q _⦋0⦌} {a' b' : Q' _⦋0⦌}
    {η : Q.Edge a b} {η' : Q'.Edge a' b'} {z z' : T _⦋0⦌}
    (h₀ : q.app _ a = z) (h₁ : q.app _ b = z') (h₀' : q'.app _ a' = z) (h₁' : q'.app _ b' = z')
    (h : q.app _ η.edge = q'.app _ η'.edge) :
    edgeClass q η h₀ h₁ = edgeClass q' η' h₀' h₁' := by
  simp only [edgeClass, h]

/-- If `q η` is degenerate, its class is an identity. -/
lemma edgeClass_eq_id (q : Q ⟶ T) {a b : Q _⦋0⦌} {η : Q.Edge a b} {z : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z) (e : q.app _ η.edge = T.σ 0 z) :
    edgeClass q η h h' = 𝟙 _ := by
  rw [← homMk_id, edgeClass]
  exact congrArg homMk (Edge.ext e)

/-- The class of a composite of edges is the composite of their classes. -/
lemma edgeClass_comp (q : Q ⟶ T) {a b c : Q _⦋0⦌} {η : Q.Edge a b} {η' : Q.Edge b c}
    {η'' : Q.Edge a c} (s : Edge.CompStruct η η' η'') {z z' z'' : T _⦋0⦌}
    (h : q.app _ a = z) (h' : q.app _ b = z') (h'' : q.app _ c = z'') :
    edgeClass q η h h' ≫ edgeClass q η' h' h'' = edgeClass q η'' h h'' := by
  subst h h' h''
  exact homMk_comp_homMk (s.map q)

variable {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}

/-- The comparison functor sends the class of an edge to the class of the same edge. -/
private lemma toHomotopyCategory_map_homMk_toTruncated (e : X.Edge x y) :
    (Truncated.HomotopyCategory₂.toHomotopyCategory ((truncation 2).obj X)).map
        (Truncated.HomotopyCategory₂.homMk e.toTruncated) =
      homMk e := by
  rw [Truncated.HomotopyCategory₂.toHomotopyCategory_map_homMk]
  -- The two `eqToHom` factors are identities, since the comparison fixes vertices by definition.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- In a quasicategory, every morphism of the homotopy category between two vertices is the class
of an edge. -/
lemma homMk_surjective : Function.Surjective (homMk : X.Edge x y → (mk x ⟶ mk y)) := by
  intro φ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (⟨x⟩ : Truncated.HomotopyCategory₂ ((truncation 2).obj X)) ⟶ ⟨y⟩,
      (Truncated.HomotopyCategory₂.toHomotopyCategory _).map ψ = φ :=
    (Truncated.HomotopyCategory₂.toHomotopyCategory _).map_surjective φ
  obtain ⟨e, rfl⟩ := Truncated.HomotopyCategory₂.homMk_surjective ψ
  exact ⟨Edge.ofTruncated e, (toHomotopyCategory_map_homMk_toTruncated _).symm.trans hψ⟩

/-- In a quasicategory, two edges with the same endpoints have the same class in the homotopy
category exactly when a `2`-simplex exhibits the second as a composite of the identity and the
first. -/
lemma homMk_eq_homMk_iff (e e' : X.Edge x y) :
    homMk e = homMk e' ↔ Nonempty (Edge.CompStruct (.id x) e e') := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · obtain ⟨h⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR.1
      ((Truncated.HomotopyCategory₂.toHomotopyCategory ((truncation 2).obj X)).map_injective
        ((toHomotopyCategory_map_homMk_toTruncated e).trans
          (h.trans (toHomotopyCategory_map_homMk_toTruncated e').symm)))
    exact ⟨.ofTruncated h⟩
  · exact (toHomotopyCategory_map_homMk_toTruncated e).symm.trans
      ((congrArg (Truncated.HomotopyCategory₂.toHomotopyCategory ((truncation 2).obj X)).map
        (Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR.2 ⟨h.toTruncated⟩)).trans
        (toHomotopyCategory_map_homMk_toTruncated e'))

/-- In a quasicategory, the class of an edge `g` is the composite of the classes of `e` and `f`
exactly when a `2`-simplex exhibits `g` as a composite of `e` and `f`. -/
lemma homMk_comp_homMk_eq_iff {z : X _⦋0⦌} (e : X.Edge x y) (f : X.Edge y z) (g : X.Edge x z) :
    homMk e ≫ homMk f = homMk g ↔ Nonempty (Edge.CompStruct e f g) := by
  refine ⟨fun h ↦ ?_, fun ⟨h⟩ ↦ homMk_comp_homMk h⟩
  obtain ⟨h⟩ := Truncated.Edge.CompStruct.nonempty_iff.2
    ((Truncated.HomotopyCategory₂.toHomotopyCategory ((truncation 2).obj X)).map_injective
      ((Functor.map_comp _ _ _).trans ((congrArg₂ _ (toHomotopyCategory_map_homMk_toTruncated e)
        (toHomotopyCategory_map_homMk_toTruncated f)).trans
          (h.trans (toHomotopyCategory_map_homMk_toTruncated g).symm))))
  exact ⟨.ofTruncated h⟩

/-- In a quasicategory, every isomorphism between two vertices in the homotopy category is the
class of an equivalence. -/
lemma _root_.CategoryTheory.Iso.exists_isEquivalence_homMk_eq_hom
    (i : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, e.IsEquivalence ∧ SSet.HomotopyCategory.homMk e = i.hom := by
  obtain ⟨e, he⟩ := homMk_surjective i.hom
  exact ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 (he ▸ inferInstance), he⟩

/-- In a quasicategory, two vertices are isomorphic in the homotopy category exactly when an
equivalence joins them. -/
lemma nonempty_iso_mk_iff : Nonempty (mk x ≅ mk y) ↔ ∃ e : X.Edge x y, e.IsEquivalence := by
  refine ⟨fun ⟨i⟩ ↦ i.exists_isEquivalence_homMk_eq_hom.imp fun _ ↦ And.left, fun ⟨e, he⟩ ↦ ?_⟩
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
  exact ⟨asIso (homMk e)⟩

end SSet.HomotopyCategory

namespace SSet

namespace HomotopyCategory

/-- Two edges with the same underlying `1`-simplex have the same class in the homotopy category,
up to identifications of their endpoints. -/
lemma congr_eqToHom_comp_homMk_comp_eqToHom {V : SSet.{u}} {a b : V.HomotopyCategory}
    {x y x' y' : V _⦋0⦌} (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge)
    (hx : a = mk x) (hy : mk y = b) (hx' : a = mk x') (hy' : mk y' = b) :
    eqToHom hx ≫ homMk e ≫ eqToHom hy = eqToHom hx' ≫ homMk e' ≫ eqToHom hy' := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := by cases e; cases e'; cases h; rfl
  rfl

/-- Homotopic edges stay homotopic after their endpoints are transported along equalities. -/
lemma homMk_ofEq_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e e' : Edge x y}
    (h : homMk e = homMk e') (hx : x = x') (hy : y = y') :
    homMk (e.ofEq hx hy) = homMk (e'.ofEq hx hy) := by
  subst hx hy
  exact h

/-- A map of simplicial sets sends edges with the same class to edges with the same class. -/
lemma homMk_map_congr {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} {e e' : Edge x y}
    (h : homMk e = homMk e') : homMk (e.map f) = homMk (e'.map f) :=
  (mapHomotopyCategory_map_homMk f e).symm.trans
    ((congrArg (mapHomotopyCategory f).map h).trans (mapHomotopyCategory_map_homMk f e'))

/-- Two edges out of `x` with the same `1`-simplex agree in the homotopy category up to an
isomorphism of their targets. It serves to compare edges whose targets are equal, but not by
definition. -/
lemma exists_iso_of_edge_eq {V : SSet.{u}} {x y z : V _⦋0⦌} {e : Edge x y} {e' : Edge x z}
    (h : e.edge = e'.edge) : ∃ i : mk y ≅ mk z, homMk e ≫ i.hom = homMk e' := by
  have p : mk y = mk z := by rw [← e.tgt_eq, h, e'.tgt_eq]
  exact ⟨eqToIso p, by simpa using congr_eqToHom_comp_homMk_comp_eqToHom e e' h rfl p rfl rfl⟩

/-- Whether the classes of two edges compose to the class of a third does not change when their
endpoints are replaced by equal vertices. -/
lemma _root_.SSet.Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff {V : SSet.{u}}
    {x y z x' y' z' : V _⦋0⦌} (e : Edge x y) (d : Edge y z) (k : Edge x z) (hx : x = x')
    (hy : y = y') (hz : z = z') :
    homMk (e.ofEq hx hy) ≫ homMk (d.ofEq hy hz) = homMk (k.ofEq hx hz) ↔
      homMk e ≫ homMk d = homMk k := by
  subst hx hy hz
  rfl

/-- The functor from the homotopy category of `V` to the opposite of the homotopy category of
`V.op` which sends a vertex to itself and the class of an edge to the class of the opposite edge. -/
def toOp (V : SSet.{u}) : V.HomotopyCategory ⥤ V.op.HomotopyCategoryᵒᵖ :=
  Truncated.HomotopyCategory.lift (fun x ↦ .op (mk (V.opObjEquiv.symm x)))
    (fun e ↦ (homMk (Edge.ofTruncated e).op).op)
    (fun x ↦ congrArg Quiver.Hom.op ((congrArg homMk (Edge.op_id x)).trans (homMk_id _)))
    (fun h ↦ congrArg Quiver.Hom.op (homMk_comp_homMk (Edge.CompStruct.ofTruncated h).op))

@[simp]
lemma toOp_obj_mk {V : SSet.{u}} (x : V _⦋0⦌) :
    (toOp V).obj (mk x) = .op (mk (V.opObjEquiv.symm x)) :=
  (rfl)

/-- The functor `toOp` sends the class of an edge to the class of the opposite edge, up to the
identifications `toOp_obj_mk` of the endpoints. -/
@[simp]
lemma toOp_map_homMk {V : SSet.{u}} {x y : V _⦋0⦌} (e : Edge x y) :
    (toOp V).map (homMk e) =
      eqToHom (toOp_obj_mk x) ≫ (homMk e.op).op ≫ eqToHom (toOp_obj_mk y).symm := by
  -- By definition `homMk e` is the truncated class of `e.toTruncated`, and passing from `e` to
  -- `e.toTruncated` and back by `Edge.ofTruncated` gives `e`.
  have h : (toOp V).map (homMk e) = (homMk e.op).op :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _
      (fun h ↦ congrArg Quiver.Hom.op (homMk_comp_homMk (Edge.CompStruct.ofTruncated h).op))
      e.toTruncated
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two edges with the same class in the homotopy category have opposites with the same class in
the homotopy category of the opposite simplicial set. -/
lemma homMk_op_congr {V : SSet.{u}} {x y : V _⦋0⦌} {e e' : Edge x y} (h : homMk e = homMk e') :
    homMk e.op = homMk e'.op :=
  Quiver.Hom.op_inj <| by
    simpa only [toOp_map_homMk, cancel_epi, cancel_mono] using congrArg (toOp V).map h

end HomotopyCategory

/-- The identity map of a simplicial set induces the identity functor on its homotopy category. -/
@[simp]
lemma mapHomotopyCategory_id (X : SSet.{u}) : mapHomotopyCategory (𝟙 X) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_id X)

/-- The functor of homotopy categories induced by a composite of maps of simplicial sets is the
composite of the induced functors. -/
@[simp]
lemma mapHomotopyCategory_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

/-- The functor of homotopy categories induced by a composite of maps of simplicial sets, on
morphisms. -/
lemma mapHomotopyCategory_comp_map {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (f ≫ g)).map φ =
      (mapHomotopyCategory g).map ((mapHomotopyCategory f).map φ) :=
  eq_of_heq (Functor.hcongr_hom (mapHomotopyCategory_comp f g) φ)

/-- In a quasicategory, any two consecutive edges have a composite. -/
lemma Edge.exists_compStruct {X : SSet.{u}} [Quasicategory X] {x y z : X _⦋0⦌} (e : X.Edge x y)
    (f : X.Edge y z) : ∃ g : X.Edge x z, Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨g, hg⟩ := HomotopyCategory.homMk_surjective
    (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk f)
  exact ⟨g, (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 hg.symm⟩

/-- A map is essentially surjective on homotopy categories exactly when each vertex of
the target is isomorphic in the homotopy category to the image of a vertex. -/
lemma essSurj_mapHomotopyCategory_iff_exists_iso {X Y : SSet.{u}} (f : X ⟶ Y) :
    (mapHomotopyCategory f).EssSurj ↔ ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk (f.app _ x) ≅ HomotopyCategory.mk y) := by
  refine ⟨fun _ y ↦ ?_, fun h ↦ ⟨fun b ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory f) (HomotopyCategory.mk y)
    induction a with | mk x => exact ⟨x, ha⟩
  · induction b with | mk y => ?_
    obtain ⟨x, hx⟩ := h y
    exact ⟨HomotopyCategory.mk x, hx⟩

/-- A map `f : X ⟶ Y` to a quasicategory is essentially surjective on homotopy categories exactly
when every vertex of `Y` is joined by an equivalence to a vertex in the image of `f`. -/
lemma essSurj_mapHomotopyCategory_iff {X Y : SSet.{u}} [Quasicategory Y] (f : X ⟶ Y) :
    (mapHomotopyCategory f).EssSurj ↔
      ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Edge (f.app _ x) y), e.IsEquivalence := by
  simp only [essSurj_mapHomotopyCategory_iff_exists_iso, HomotopyCategory.nonempty_iso_mk_iff]

/-- A map into a Kan complex is essentially surjective on homotopy categories if and only
if it is surjective on connected components. -/
lemma essSurj_mapHomotopyCategory_iff_surjective_mapπ₀ {K L : SSet.{u}}
    [KanComplex K] (f : L ⟶ K) :
    (mapHomotopyCategory f).EssSurj ↔ Function.Surjective (mapπ₀ f) := by
  rw [essSurj_mapHomotopyCategory_iff]
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    obtain ⟨y, e, -⟩ := h x
    exact ⟨π₀.mk y, π₀.sound e⟩
  · intro h x
    obtain ⟨c, hc⟩ := h (π₀.mk x)
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge (f.app _ y) x).1 hc
    exact ⟨y, e, e.isEquivalence_of_kanComplex⟩

/-- A constant map from a nonempty simplicial set to a connected Kan complex is essentially
surjective on homotopy categories. In particular this applies to the inclusion of a vertex. -/
instance essSurj_mapHomotopyCategory_const {K L : SSet.{u}} [KanComplex K] [K.IsPreconnected]
    [L.Nonempty] (x : K _⦋0⦌) : (mapHomotopyCategory (const x : L ⟶ K)).EssSurj :=
  have := (π₀.nonempty_iff L).2 ‹_›
  (essSurj_mapHomotopyCategory_iff_surjective_mapπ₀ _).2 (Function.surjective_to_subsingleton _)

end SSet
