/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Transport on the components of fibres

For a right fibration `p : E ⟶ S`, the components of the fibres form a presheaf on the
homotopy category of `S`. Along an edge of the base, transport takes the component of the
target of any lift to the component of its source. We need only the lifting properties
against the two final horns in dimensions one and two. The base can be any simplicial set.

This presheaf is natural in commutative squares and commutes with pullback. On a fixed
base these presheaves assemble into `SSet.RightFibrations.π₀PresheafFunctor`.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.fiber

variable {E F S T : SSet.{u}} {p : E ⟶ S} {q : F ⟶ T} {x y z : S _⦋0⦌}

variable {g : E ⟶ F} {f : S ⟶ T}

/-- The induced morphism of fibres in a commutative square of simplicial sets. -/
noncomputable def mapOfCommSq (sq : CommSq g p q f) (x : S _⦋0⦌) :
    (fiber p x : SSet) ⟶ fiber q (f.app _ x) :=
  fiber.lift ((fiber p x).ι ≫ g) q (f.app _ x) (by
    rw [Category.assoc, sq.w, fiber.ι_comp_assoc, const_comp])

@[reassoc (attr := simp)]
lemma mapOfCommSq_ι (sq : CommSq g p q f) (x : S _⦋0⦌) :
    mapOfCommSq sq x ≫ (fiber q (f.app _ x)).ι = (fiber p x).ι ≫ g :=
  fiber.lift_ι _ _ _ _

lemma mapOfCommSq_apply (sq : CommSq g p q f) {n : SimplexCategoryᵒᵖ}
    (a : (fiber p x : SSet).obj n) :
    ((mapOfCommSq sq x).app _ a).val = g.app _ a.val :=
  congrArg (fun t ↦ t.app _ a) (mapOfCommSq_ι sq x)

/-- For a pullback square the fibre map is the canonical comparison isomorphism. -/
lemma mapOfCommSq_eq_isoOfIsPullback_hom (sq : IsPullback g p q f) (x : S _⦋0⦌) :
    mapOfCommSq sq.toCommSq x = (isoOfIsPullback sq x).hom := by
  rw [← cancel_mono (fiber q (f.app _ x)).ι, mapOfCommSq_ι, isoOfIsPullback_hom_ι]

/-- A lift ending at a given point of the target fibre starts in the source fibre. -/
lemma exists_lift_edge (p : E ⟶ S) [HasLiftingProperty Λ[1, 1].ι p]
    (e : Edge x y) (b : (fiber p y : SSet) _⦋0⦌) :
    ∃ (a : (fiber p x : SSet) _⦋0⦌) (l : Edge a.val b.val), p.app _ l.edge = e.edge := by
  obtain ⟨l, hl, h⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ p b.val e.edge
    (e.tgt_eq.trans (app_coe_obj₀ p b).symm)
  have he : p.app _ (E.δ 1 l) = x := by rw [δ_naturality_apply, h, e.src_eq]
  exact ⟨basePoint p he, Edge.mk l (coe_basePoint p he).symm hl, h⟩

/-- Two lifts with common target have their sources joined by an edge in the fibre. -/
lemma nonempty_edge_of_lifts [HasLiftingProperty Λ[2, 2].ι p]
    {a a' : (fiber p x : SSet) _⦋0⦌} {b : E _⦋0⦌} (e : Edge x y)
    (l : Edge a.val b) (l' : Edge a'.val b)
    (hl : p.app _ l.edge = e.edge) (hl' : p.app _ l'.edge = e.edge) :
    Nonempty (Edge a a') := by
  let t := Edge.CompStruct.idComp e
  obtain ⟨g, -, hg⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ p l' l t.simplex
    (t.d₀.trans hl'.symm) (t.d₁.trans hl.symm)
  have h := mem_fiber_of_app_eq_map p x g.edge (SimplexCategory.σ 0)
    (hg.trans (t.d₂.trans (Edge.id_edge x)))
  exact ⟨Edge.mk ⟨_, h⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)⟩

/-- Vertically related targets of lifts give sources in the same component of the fibre. -/
lemma π₀_mk_eq_of_lifts [HasLiftingProperty Λ[2, 2].ι p]
    {a a' : (fiber p x : SSet) _⦋0⦌} {b b' : (fiber p y : SSet) _⦋0⦌}
    (e : Edge x y) (l : Edge a.val b.val) (l' : Edge a'.val b'.val)
    (hl : p.app _ l.edge = e.edge) (hl' : p.app _ l'.edge = e.edge) (v : Edge b b') :
    π₀.mk a = π₀.mk a' := by
  let t := Edge.CompStruct.compId e
  have hv : p.app _ v.edge.val = (Edge.id y).edge := by
    rw [Edge.id_edge, SimplicialObject.σ]
    exact ((mem_fiber_iff _ _ _).1 v.edge.property).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ S.map f.op y) (Subsingleton.elim _ _))
  obtain ⟨g, -, hg⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ p
    (v.map (fiber p y).ι) l' t.simplex (t.d₀.trans hv.symm) (t.d₁.trans hl'.symm)
  obtain ⟨w⟩ := nonempty_edge_of_lifts (a := a) (a' := a') e l g hl (hg.trans t.d₂)
  exact π₀.sound w

variable (p) [HasLiftingProperty Λ[1, 1].ι p] [HasLiftingProperty Λ[2, 2].ι p]

/-- Contravariant transport along an edge on components of the fibres. -/
noncomputable def transportπ₀ (e : Edge x y) :
    π₀ (fiber p y : SSet) → π₀ (fiber p x : SSet) :=
  π₀.lift (fun b ↦ π₀.mk (exists_lift_edge p e b).choose) (by
    intro b b' v
    obtain ⟨l, hl⟩ := (exists_lift_edge p e b).choose_spec
    obtain ⟨l', hl'⟩ := (exists_lift_edge p e b').choose_spec
    exact π₀_mk_eq_of_lifts e l l' hl hl' v)

/-- Transport takes the target component of any lift to its source component. -/
lemma transportπ₀_mk_of_lift (e : Edge x y)
    {a : (fiber p x : SSet) _⦋0⦌} {b : (fiber p y : SSet) _⦋0⦌}
    (l : Edge a.val b.val) (hl : p.app _ l.edge = e.edge) :
    transportπ₀ p e (π₀.mk b) = π₀.mk a := by
  rw [transportπ₀, π₀.lift_mk]
  obtain ⟨l', hl'⟩ := (exists_lift_edge p e b).choose_spec
  obtain ⟨v⟩ := nonempty_edge_of_lifts (a := (exists_lift_edge p e b).choose)
    (a' := a) e l' l hl' hl
  exact π₀.sound v

@[simp]
lemma transportπ₀_id (x : S _⦋0⦌) (a : π₀ (fiber p x : SSet)) :
    transportπ₀ p (Edge.id x) a = a := by
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  exact transportπ₀_mk_of_lift p _ (Edge.id a.val) (by
    rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply, app_coe_obj₀])

/-- The three transport maps on a triangle in the base satisfy the composition law. -/
lemma transportπ₀_comp {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (c : π₀ (fiber p z : SSet)) :
    transportπ₀ p e (transportπ₀ p f c) = transportπ₀ p g c := by
  obtain ⟨c, rfl⟩ := π₀.mk_surjective c
  obtain ⟨b, l, hl⟩ := exists_lift_edge p f c
  obtain ⟨a, m, hm⟩ := exists_lift_edge p g c
  obtain ⟨n, -, hn⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ p l m t.simplex
    (t.d₀.trans hl.symm) (t.d₁.trans hm.symm)
  rw [transportπ₀_mk_of_lift p f l hl, transportπ₀_mk_of_lift p g m hm]
  exact transportπ₀_mk_of_lift p e n (hn.trans t.d₂)

/-- The presheaf of components of the fibres, with restriction along each edge
given by lifting with prescribed target. -/
@[expose]
noncomputable def π₀Presheaf : S.HomotopyCategoryᵒᵖ ⥤ Type u :=
  (Truncated.HomotopyCategory.lift (V := (truncation 2).obj S) (D := (Type u)ᵒᵖ)
    (fun x ↦ op (π₀ (fiber p x : SSet)))
    (fun e ↦ (TypeCat.ofHom (transportπ₀ p (Edge.ofTruncated e))).op)
    (fun x ↦ Quiver.Hom.unop_inj (by
      ext a
      exact transportπ₀_id p x a))
    (fun t ↦ Quiver.Hom.unop_inj (by
      ext a
      exact transportπ₀_comp p (Edge.CompStruct.ofTruncated t) a))).leftOp

@[simp]
lemma π₀Presheaf_obj_mk (x : S _⦋0⦌) :
    (π₀Presheaf p).obj (op (HomotopyCategory.mk x)) = π₀ (fiber p x : SSet) := rfl

@[simp]
lemma π₀Presheaf_map_homMk (e : Edge x y) :
    (π₀Presheaf p).map (HomotopyCategory.homMk e).op = TypeCat.ofHom (transportπ₀ p e) := by
  -- On a generating edge the opposite of the lifted functor appends an identity.
  exact Category.comp_id (TypeCat.ofHom (transportπ₀ p e))

variable {p} [HasLiftingProperty Λ[1, 1].ι q] [HasLiftingProperty Λ[2, 2].ι q]

/-- Transport is natural for maps of the total simplicial sets over maps of bases. -/
lemma transportπ₀_mapOfCommSq (sq : CommSq g p q f) (e : Edge x y)
    (b : π₀ (fiber p y : SSet)) :
    transportπ₀ q (e.map f) (mapπ₀ (mapOfCommSq sq y) b) =
      mapπ₀ (mapOfCommSq sq x) (transportπ₀ p e b) := by
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  obtain ⟨a, l, hl⟩ := exists_lift_edge p e b
  rw [transportπ₀_mk_of_lift p e l hl, mapπ₀_mk, mapπ₀_mk]
  let m : Edge ((mapOfCommSq sq x).app _ a).val ((mapOfCommSq sq y).app _ b).val :=
    Edge.mk (g.app _ l.edge)
      (by rw [← δ_naturality_apply, l.src_eq, mapOfCommSq_apply])
      (by rw [← δ_naturality_apply, l.tgt_eq, mapOfCommSq_apply])
  apply transportπ₀_mk_of_lift q (e.map f) m
  have h := congrArg (fun k ↦ k.app _ l.edge) sq.w
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hl] at h
  exact h

private lemma π₀Presheaf_naturality (sq : CommSq g p q f) {X Y : S.HomotopyCategory}
    (e : X ⟶ Y) :
    (π₀Presheaf p).map e.op ≫
        TypeCat.ofHom (mapπ₀ (mapOfCommSq sq (HomotopyCategory.objEquiv X))) =
      TypeCat.ofHom (mapπ₀ (mapOfCommSq sq (HomotopyCategory.objEquiv Y))) ≫
        ((mapHomotopyCategory f).op ⋙ π₀Presheaf q).map e.op := by
  induction e using HomotopyCategory.hom_rec with
  | homMk e =>
    rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, mapHomotopyCategory_map_homMk,
      π₀Presheaf_map_homMk]
    erw [π₀Presheaf_map_homMk q (e.map f)]
    ext a
    exact (transportπ₀_mapOfCommSq sq e a).symm
  | comp e e' he he' =>
    rw [op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, he]
    erw [← Category.assoc, he', Category.assoc]

/-- A commutative square induces a map to the presheaf of fibre components restricted
along the functor of homotopy categories. -/
noncomputable def π₀PresheafMap (sq : CommSq g p q f) :
    π₀Presheaf p ⟶ (mapHomotopyCategory f).op ⋙ π₀Presheaf q where
  app X := TypeCat.ofHom (mapπ₀ (mapOfCommSq sq (HomotopyCategory.objEquiv X.unop)))
  naturality _ _ e := π₀Presheaf_naturality sq e.unop

@[simp]
lemma π₀PresheafMap_app_mk (sq : CommSq g p q f) (x : S _⦋0⦌) :
    (π₀PresheafMap sq).app (op (HomotopyCategory.mk x)) =
      TypeCat.ofHom (mapπ₀ (mapOfCommSq sq x)) := (rfl)

omit [HasLiftingProperty Λ[1, 1].ι p] [HasLiftingProperty Λ[2, 2].ι p] in
/-- Taking the presheaf of fibre components commutes with pullback. -/
lemma isIso_π₀PresheafMap_of_isPullback (sq : IsPullback g p q f) :
    letI := sq.hasLiftingProperty Λ[1, 1].ι
    letI := sq.hasLiftingProperty Λ[2, 2].ι
    IsIso (π₀PresheafMap sq.toCommSq) := by
  have := sq.hasLiftingProperty Λ[1, 1].ι
  have := sq.hasLiftingProperty Λ[2, 2].ι
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  obtain ⟨X⟩ := X
  cases X with
  | mk x =>
    rw [π₀PresheafMap_app_mk, mapOfCommSq_eq_isoOfIsPullback_hom sq]
    exact inferInstanceAs (IsIso (π₀Functor.mapIso (isoOfIsPullback sq x)).hom)

end SSet.fiber

namespace SSet

/-- The full subcategory of simplicial sets over `S` spanned by the right fibrations. -/
abbrev RightFibrations (S : SSet.{u}) :=
  ObjectProperty.FullSubcategory (fun X : Over S ↦ RightFibration X.hom)

namespace RightFibrations

variable {S : SSet.{u}} {X Y : RightFibrations S}

instance rightFibration_hom (X : RightFibrations S) : RightFibration X.obj.hom := X.property

instance hasLiftingProperty_horn₁₁ (X : RightFibrations S) :
    HasLiftingProperty Λ[1, 1].ι X.obj.hom :=
  (rightFibration_iff_hasLiftingProperty _).1 X.property (1 : Fin 2) (by decide)

instance hasLiftingProperty_horn₂₂ (X : RightFibrations S) :
    HasLiftingProperty Λ[2, 2].ι X.obj.hom :=
  (rightFibration_iff_hasLiftingProperty _).1 X.property (2 : Fin 3) (by decide)

/-- A morphism of right fibrations acts on components fibre by fibre. -/
noncomputable def mapπ₀Presheaf (g : X ⟶ Y) :
    fiber.π₀Presheaf X.obj.hom ⟶ fiber.π₀Presheaf Y.obj.hom where
  app x := TypeCat.ofHom
    (mapπ₀ (fiber.map g.hom.left g.hom.w (HomotopyCategory.objEquiv x.unop)))
  naturality x y e := by
    have sq : CommSq g.hom.left X.obj.hom Y.obj.hom (𝟙 S) :=
      ⟨g.hom.w.trans (Category.comp_id _).symm⟩
    have h := fiber.π₀Presheaf_naturality sq e.unop
    have hi : mapHomotopyCategory (𝟙 S) = 𝟭 _ := congrArg Cat.Hom.toFunctor (hoFunctor.map_id S)
    have hm (s : S _⦋0⦌) : fiber.mapOfCommSq sq s = fiber.map g.hom.left g.hom.w s := by
      rw [← cancel_mono (fiber Y.obj.hom s).ι, fiber.map_ι]
      exact fiber.mapOfCommSq_ι sq s
    have he : (mapHomotopyCategory (𝟙 S)).map e.unop = e.unop :=
      eq_of_heq (Functor.hcongr_hom hi e.unop)
    rw [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op, he, hm, hm] at h
    exact h

@[simp]
lemma mapπ₀Presheaf_app_mk (g : X ⟶ Y) (x : S _⦋0⦌) :
    (mapπ₀Presheaf g).app (op (HomotopyCategory.mk x)) =
      TypeCat.ofHom (mapπ₀ (fiber.map g.hom.left g.hom.w x)) := (rfl)

/-- The functor from right fibrations on `S` to presheaves on the homotopy category of
`S`, taking components of the fibres. -/
@[expose, simps obj map]
noncomputable def π₀PresheafFunctor (S : SSet.{u}) :
    RightFibrations S ⥤ S.HomotopyCategoryᵒᵖ ⥤ Type u where
  obj X := fiber.π₀Presheaf X.obj.hom
  map g := mapπ₀Presheaf g
  map_id X := by
    ext x a
    obtain ⟨x⟩ := x
    cases x with
    | mk x =>
      rw [mapπ₀Presheaf_app_mk]
      change mapπ₀ (fiber.map (𝟙 _) (Category.id_comp X.obj.hom) x) a = a
      rw [fiber.map_id]
      exact mapπ₀_id_apply a
  map_comp g h := by
    ext x a
    obtain ⟨x⟩ := x
    cases x with
    | mk x =>
      rw [NatTrans.comp_app, mapπ₀Presheaf_app_mk, mapπ₀Presheaf_app_mk, mapπ₀Presheaf_app_mk]
      change mapπ₀ (fiber.map (g.hom.left ≫ h.hom.left) _ x) a =
        mapπ₀ (fiber.map h.hom.left h.hom.w x) (mapπ₀ (fiber.map g.hom.left g.hom.w x) a)
      rw [fiber.map_comp _ g.hom.w _ h.hom.w]
      exact mapπ₀_comp_apply _ _ a

end RightFibrations

end SSet
