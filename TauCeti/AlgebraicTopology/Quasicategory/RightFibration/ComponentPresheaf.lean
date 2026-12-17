/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.Fiber

-- Identify the space of lifts with the fibre of postcomposition in the proof below.
import all TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Detecting right anodyne extensions by spaces of lifts

For a right fibration `p : E ⟶ S`, the components of the fibres form a presheaf on the
homotopy category of `S`. Along an edge of the base, transport takes the component of the
target of any lift to the component of its source. We need only the lifting properties
against the two final horns in dimensions one and two. The base can be any simplicial set.

This presheaf is natural in commutative squares. Applied to powers of a right fibration,
it controls extension of partial lifts as the base diagram varies.

A monomorphism is right anodyne exactly when every partial section of every right
fibration over the codomain extends up to homotopy. The test can be made over any
diagram admitting the identity as a retract in the homotopy category. Naturality of
the component presheaf reduces this to the identity. Lifting a path in the Kan complex
of partial sections then gives a strict lift.

## References

* J. Lurie, _Higher Topos Theory_, §§2.1.1–2.1.3.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet.fiber

variable {E F S T : SSet.{u}} {p : E ⟶ S} {q : F ⟶ T} {x y z : S _⦋0⦌}

variable {g : E ⟶ F} {f : S ⟶ T}

/-- Each base edge lifts to an edge ending at any prescribed point of its target fibre. -/
lemma exists_lift_edge (p : E ⟶ S) [HasLiftingProperty Λ[1, 1].ι p]
    (e : Edge x y) (b : (fiber p y : SSet) _⦋0⦌) :
    ∃ (a : (fiber p x : SSet) _⦋0⦌) (l : Edge a.val b.val), p.app _ l.edge = e.edge := by
  obtain ⟨l, hl, h⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ p b.val e.edge
    (e.tgt_eq.trans (app_coe_obj₀ p b).symm)
  have he : p.app _ (E.δ 1 l) = x := by rw [δ_naturality_apply, h, e.src_eq]
  exact ⟨basePoint p he, Edge.mk l (coe_basePoint p he).symm hl, h⟩

/-- Lifts of the same edge with common target have sources joined in the fibre. -/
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
    (π₀Presheaf p).obj (op (HomotopyCategory.mk x)) = π₀ (fiber p x : SSet) := (rfl)

@[simp]
lemma π₀Presheaf_map_homMk (e : Edge x y) :
    (π₀Presheaf p).map (HomotopyCategory.homMk e).op =
      eqToHom (π₀Presheaf_obj_mk p y) ≫ TypeCat.ofHom (transportπ₀ p e) ≫
        eqToHom (π₀Presheaf_obj_mk p x).symm := by
  -- The presheaf values at mk are fibre components by reduction, so the casts are identities.
  change _ = 𝟙 _ ≫ TypeCat.ofHom (transportπ₀ p e) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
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
    -- The mapped objects reduce to mk of the image vertices only after unfolding the functor.
    erw [π₀Presheaf_map_homMk q (e.map f)]
    ext a
    exact (transportπ₀_mapOfCommSq sq e a).symm
  | comp e e' he he' =>
    rw [op_comp, Functor.map_comp, Functor.map_comp, Category.assoc, he]
    -- The component at the intermediate object uses the composite presheaf by reduction.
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
      eqToHom (π₀Presheaf_obj_mk p x) ≫ TypeCat.ofHom (mapπ₀ (mapOfCommSq sq x)) ≫
        eqToHom (π₀Presheaf_obj_mk q (f.app _ x)).symm := by
  -- On mk x the object equivalence reduces to x and the image object reduces to mk (f x).
  change _ = 𝟙 _ ≫ TypeCat.ofHom (mapπ₀ (mapOfCommSq sq x)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

end SSet.fiber

namespace SSet.ihomOver

open MonoidalClosed

variable {E S K L : SSet.{u}} (p : E ⟶ S) (i : L ⟶ K)

private lemma preSquare :
    CommSq ((MonoidalClosed.pre i).app E) ((ihom K).map p) ((ihom L).map p)
      ((MonoidalClosed.pre i).app S) :=
  ⟨((MonoidalClosed.pre i).naturality p).symm⟩

private lemma surjective_mapOfCommSq_iff {X Y B C : SSet.{u}} {a : X ⟶ Y} {b : B ⟶ C}
    {q : X ⟶ B} {r : Y ⟶ C} (sq : CommSq a q r b) {x : B _⦋0⦌} {y : C _⦋0⦌}
    (hy : b.app _ x = y) (g : (fiber q x : SSet) ⟶ fiber r y)
    (hg : g ≫ (fiber r y).ι = (fiber q x).ι ≫ a) :
    Function.Surjective (mapπ₀ (fiber.mapOfCommSq sq x)) ↔ Function.Surjective (mapπ₀ g) := by
  subst y
  rw [fiber.eq_mapOfCommSq sq x hg]

variable [RightFibration p]

local instance hornOne (X : SSet.{u}) :
    HasLiftingProperty Λ[1, 1].ι ((ihom X).map p) :=
  (rightFibration_iff_hasLiftingProperty _).1 inferInstance (1 : Fin 2) (by decide)

local instance hornTwo (X : SSet.{u}) :
    HasLiftingProperty Λ[2, 2].ι ((ihom X).map p) :=
  (rightFibration_iff_hasLiftingProperty _).1 inferInstance (2 : Fin 3) (by decide)

private lemma epi_app_pre_iff (f : K ⟶ S) :
    Epi ((fiber.π₀PresheafMap (preSquare p i)).app
      (op (HomotopyCategory.mk ((ihomObj₀Equiv K S).symm f)))) ↔
      Function.Surjective (mapπ₀ (pre (p := p) (f := f) i)) := by
  refine (ofHom_epi_iff_surjective (mapπ₀ (fiber.mapOfCommSq (preSquare p i)
    ((ihomObj₀Equiv K S).symm f)))).trans ?_
  exact surjective_mapOfCommSq_iff (preSquare p i) (pre_app_app_ihomObj₀Equiv_symm i f)
    (pre (p := p) (f := f) i) (pre_ι i)

/-- If a diagram is a retract of another in the homotopy category of the diagram space,
extension of partial lifts up to homotopy descends from the larger diagram. -/
theorem surjective_mapπ₀_pre_of_retract {f g : K ⟶ S}
    (e : HomotopyCategory.mk ((ihomObj₀Equiv K S).symm f) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv K S).symm g)) [IsSplitMono e]
    (h : Function.Surjective (mapπ₀ (pre (p := p) (f := g) i))) :
    Function.Surjective (mapπ₀ (pre (p := p) (f := f) i)) := by
  rw [← epi_app_pre_iff] at h ⊢
  let α := fiber.π₀PresheafMap (preSquare p i)
  refine @epi_of_epi _ _ _ _ _ ((fiber.π₀Presheaf ((ihom K).map p)).map e.op) _ ?_
  rw [α.naturality e.op]
  infer_instance

end SSet.ihomOver

namespace SSet

/-- A right anodyne extension allows every partial lift to be extended, hence also
every component of partial lifts. The base diagram is arbitrary. -/
lemma rightAnodyneExtensions.surjective_mapπ₀_pre {X Y E S : SSet.{u}} {i : X ⟶ Y}
    (hi : rightAnodyneExtensions i) (p : E ⟶ S) [RightFibration p] (f : Y ⟶ S) :
    Function.Surjective (mapπ₀ (ihomOver.pre (p := p) (f := f) i)) := by
  intro c
  obtain ⟨a, rfl⟩ := π₀.mk_surjective c
  have := hi.hasLiftingProperty p
  let sq : CommSq (ihomOver.obj₀Equiv a).val i p f := ⟨(ihomOver.obj₀Equiv a).property⟩
  refine ⟨π₀.mk (ihomOver.obj₀Equiv.symm ⟨sq.lift, sq.fac_right⟩), ?_⟩
  rw [mapπ₀_mk]
  apply congrArg π₀.mk
  apply ihomOver.obj₀Equiv.injective
  apply Subtype.ext
  rw [ihomOver.obj₀Equiv_pre_app_coe, Equiv.apply_symm_apply]
  exact sq.fac_left

end SSet

open MonoidalClosed Limits
namespace SSet

variable {X Y E : SSet.{u}} (i : X ⟶ Y) [Mono i]

/-- If every partial lift of a fixed base diagram extends up to homotopy,
each extends strictly. -/
lemma exists_section_of_surjective_mapπ₀_pre {S : SSet.{u}} (p : E ⟶ S) [RightFibration p]
    (f : Y ⟶ S) (h : Function.Surjective (mapπ₀ (ihomOver.pre (p := p) (f := f) i)))
    (g : X ⟶ E) (hg : g ≫ p = i ≫ f) :
    ∃ l : Y ⟶ E, i ≫ l = g ∧ l ≫ p = f := by
  let r := ihomOver.pre (p := p) (f := f) i
  have : RightFibration r :=
    ⟨rightFibrations.of_isPullback (ihomOver.isPullback_pre (.ofHasPullback internalHom i p))
      (rightFibration_pullbackObjObjπ _).mem⟩
  have : KanComplex (ihomOver p (i ≫ f) : SSet) :=
    fiber.kanComplex_of_rightFibration ((ihom X).map p) _
  let a := (ihomOver.obj₀Equiv (p := p) (f := i ≫ f)).symm ⟨g, hg⟩
  obtain ⟨b⟩ := nonempty_fiber_of_surjective_mapπ₀ r h a
  refine ⟨(ihomOver.obj₀Equiv b.val).val, ?_, (ihomOver.obj₀Equiv b.val).property⟩
  rw [← ihomOver.obj₀Equiv_pre_app_coe, fiber.app_coe_obj₀ r b]
  exact congrArg Subtype.val (ihomOver.obj₀Equiv.apply_symm_apply _)

/-- A monomorphism is right anodyne if partial sections of all right fibrations
over the codomain extend up to homotopy. -/
theorem rightAnodyneExtensions_of_surjective_mapπ₀_pre
    (h : ∀ {E : SSet.{u}} (p : E ⟶ Y) [RightFibration p],
      Function.Surjective (mapπ₀ (ihomOver.pre (p := p) (f := 𝟙 Y) i))) :
    rightAnodyneExtensions i := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {g f} sq ↦ ?_⟩
  have : RightFibration (pullback.snd p f) := .of_isPullback (IsPullback.of_hasPullback p f)
  obtain ⟨l, hl, hl'⟩ := exists_section_of_surjective_mapπ₀_pre i _ (𝟙 Y)
    (h (pullback.snd p f)) (pullback.lift g i sq.w) (by rw [pullback.lift_snd, Category.comp_id])
  refine ⟨⟨⟨l ≫ pullback.fst p f, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hl, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hl', Category.id_comp]

end SSet

namespace SSet

/-- A monomorphism is right anodyne precisely when partial lifts extend on components
against every right fibration over the codomain. One can test over any endomorphism
of which the identity diagram is a retract in the homotopy category. In particular,
one can use any diagram naturally equivalent to the identity. -/
theorem rightAnodyneExtensions_iff_surjective_mapπ₀_pre {X Y : SSet.{u}} (i : X ⟶ Y)
    [Mono i] {g : Y ⟶ Y}
    (e : HomotopyCategory.mk ((ihomObj₀Equiv Y Y).symm (𝟙 Y)) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv Y Y).symm g)) [IsSplitMono e] :
    rightAnodyneExtensions i ↔ ∀ {E : SSet.{u}} (p : E ⟶ Y) [RightFibration p],
      Function.Surjective (mapπ₀ (ihomOver.pre (p := p) (f := g) i)) := by
  constructor
  · exact fun hi _ p _ ↦ hi.surjective_mapπ₀_pre p g
  · intro h
    apply rightAnodyneExtensions_of_surjective_mapπ₀_pre i
    intro E p hp
    exact ihomOver.surjective_mapπ₀_pre_of_retract p i (f := 𝟙 Y) e (h p)

end SSet
