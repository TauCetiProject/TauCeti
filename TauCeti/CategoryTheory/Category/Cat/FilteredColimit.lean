/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A concrete filtered-colimit model in `Cat`

For a filtered diagram of small categories, we form the filtered colimits of the
object and total-morphism types. Source and target are induced maps between these
two colimits, and the hom-types are their fibres. This gives an elementary model
in which finite systems of objects, morphisms and equations can be lifted to a
single stage.

## Main definitions

* `CategoryTheory.Cat.totalArrowsFunctor`: the total type of morphisms in a category.
* `CategoryTheory.Cat.FilteredColimitModel.category`: the concrete filtered colimit.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat

open CategoryTheory Limits

/-- The total type of morphisms of a category, with their source and target objects. -/
abbrev TotalArrows (C : Cat.{v, v}) := Σ X Y : C, (X ⟶ Y)

/-- Map a total morphism along a functor. -/
def TotalArrows.map {C E : Cat.{v, v}} (F : C ⟶ E) (f : TotalArrows C) : TotalArrows E :=
  ⟨F.toFunctor.obj f.1, F.toFunctor.obj f.2.1, F.toFunctor.map f.2.2⟩

/-- The total-morphism functor from categories to types. -/
@[simps]
def totalArrowsFunctor : Cat.{v, v} ⥤ Type v where
  obj C := TotalArrows C
  map F := ↾(TotalArrows.map F)

namespace FilteredColimitModel

variable {J : Type v} [SmallCategory J] (D : J ⥤ Cat.{v, v})

/-- Objects in the concrete filtered-colimit model. -/
abbrev Obj := (D ⋙ Cat.objects).ColimitType

/-- Unlabelled morphisms in the concrete filtered-colimit model. -/
abbrev Arr := (D ⋙ totalArrowsFunctor).ColimitType

/-- The object represented at a stage. -/
def objι (j : J) (X : D.obj j) : Obj D :=
  (D ⋙ Cat.objects).ιColimitType j X

/-- The unlabelled morphism represented at a stage. -/
def arrι (j : J) (f : TotalArrows (D.obj j)) : Arr D :=
  (D ⋙ totalArrowsFunctor).ιColimitType j f

/-- Transport of a stage object along a diagram morphism. -/
lemma objι_map {i j : J} (f : i ⟶ j) (X : D.obj i) :
    objι D j ((D.map f).toFunctor.obj X) = objι D i X :=
  (D ⋙ Cat.objects).ιColimitType_map f X

/-- Transport of a stage morphism along a diagram morphism. -/
lemma arrι_map {i j : J} (f : i ⟶ j) (a : TotalArrows (D.obj i)) :
    arrι D j (TotalArrows.map (D.map f) a) = arrι D i a :=
  (D ⋙ totalArrowsFunctor).ιColimitType_map f a

/-- The cocone of object maps underlying the source map. -/
def sourceCocone : (D ⋙ totalArrowsFunctor).CoconeTypes where
  pt := Obj D
  ι j f := objι D j f.1
  ι_naturality f := by
    funext g
    exact (D ⋙ Cat.objects).ιColimitType_map f g.1

/-- The cocone of object maps underlying the target map. -/
def targetCocone : (D ⋙ totalArrowsFunctor).CoconeTypes where
  pt := Obj D
  ι j f := objι D j f.2.1
  ι_naturality f := by
    funext g
    exact (D ⋙ Cat.objects).ιColimitType_map f g.2.1

/-- Source of an unlabelled morphism in the filtered-colimit model. -/
def source : Arr D → Obj D :=
  (D ⋙ totalArrowsFunctor).descColimitType (sourceCocone D)

/-- Target of an unlabelled morphism in the filtered-colimit model. -/
def target : Arr D → Obj D :=
  (D ⋙ totalArrowsFunctor).descColimitType (targetCocone D)

@[simp] lemma source_arrι (j : J) (f : TotalArrows (D.obj j)) :
    source D (arrι D j f) = objι D j f.1 := rfl

@[simp] lemma target_arrι (j : J) (f : TotalArrows (D.obj j)) :
    target D (arrι D j f) = objι D j f.2.1 := rfl

/-- Morphisms with prescribed source and target in the concrete model. -/
abbrev Hom (X Y : Obj D) := {f : Arr D // source D f = X ∧ target D f = Y}

/-- A stage representative of a morphism. -/
structure HomRep {X Y : Obj D} (f : Hom D X Y) where
  /-- The stage of the representative. -/
  j : J
  /-- The unlabelled morphism at that stage. -/
  mor : TotalArrows (D.obj j)
  /-- The representative maps to the given quotient morphism. -/
  eq : arrι D j mor = f.val

/-- Every morphism has a stage representative. -/
noncomputable def rep {X Y : Obj D} (f : Hom D X Y) : HomRep D f :=
  ⟨(D ⋙ totalArrowsFunctor).ιColimitType_jointly_surjective f.val |>.choose,
    (D ⋙ totalArrowsFunctor).ιColimitType_jointly_surjective f.val |>.choose_spec.choose,
    (D ⋙ totalArrowsFunctor).ιColimitType_jointly_surjective f.val |>.choose_spec.choose_spec⟩

@[simp] lemma arrι_rep {X Y : Obj D} (f : Hom D X Y) :
    arrι D (rep D f).j (rep D f).mor = f.val := (rep D f).eq

/-- The source equation of a stage representative. -/
lemma source_rep {X Y : Obj D} (f : Hom D X Y) :
    objι D (rep D f).j (rep D f).mor.1 = X := by
  rw [← source_arrι, arrι_rep]
  exact f.property.1

/-- The target equation of a stage representative. -/
lemma target_rep {X Y : Obj D} (f : Hom D X Y) :
    objι D (rep D f).j (rep D f).mor.2.1 = Y := by
  rw [← target_arrι, arrι_rep]
  exact f.property.2

variable [IsFiltered J]

/-- Equality of stage representatives is detected at a common later stage. -/
lemma exists_stage_eq_of_arrι_eq {j j' : J} {f : TotalArrows (D.obj j)}
    {g : TotalArrows (D.obj j')} (h : arrι D j f = arrι D j' g) :
    ∃ (k : J) (u : j ⟶ k) (u' : j' ⟶ k),
      TotalArrows.map (D.map u) f = TotalArrows.map (D.map u') g :=
  ((D ⋙ totalArrowsFunctor).ιColimitType_eq_iff_of_isFiltered f g).mp h

/-- Equality of stage objects is detected at a common later stage. -/
lemma exists_stage_eq_of_objι_eq {j j' : J} {X : D.obj j} {Y : D.obj j'}
    (h : objι D j X = objι D j' Y) :
    ∃ (k : J) (u : j ⟶ k) (u' : j' ⟶ k),
      (D.map u).toFunctor.obj X = (D.map u').toFunctor.obj Y :=
  ((D ⋙ Cat.objects).ιColimitType_eq_iff_of_isFiltered X Y).mp h

/-- A stage representative of an object. -/
structure ObjRep (X : Obj D) where
  /-- The stage of the representative. -/
  j : J
  /-- The object at that stage. -/
  obj : D.obj j
  /-- The representative maps to the given quotient object. -/
  eq : objι D j obj = X

/-- Every object has a stage representative. -/
noncomputable def objectRep (X : Obj D) : ObjRep D X :=
  ⟨(D ⋙ Cat.objects).ιColimitType_jointly_surjective X |>.choose,
    (D ⋙ Cat.objects).ιColimitType_jointly_surjective X |>.choose_spec.choose,
    (D ⋙ Cat.objects).ιColimitType_jointly_surjective X |>.choose_spec.choose_spec⟩

omit [IsFiltered J] in
@[simp] lemma objι_objectRep (X : Obj D) :
    objι D (objectRep D X).j (objectRep D X).obj = X := (objectRep D X).eq

namespace HomRep

omit [IsFiltered J] in
/-- The source equation of any stage representative. -/
lemma source {X Y : Obj D} {f : Hom D X Y} (r : HomRep D f) :
    objι D r.j r.mor.1 = X := by
  rw [← source_arrι, r.eq]
  exact f.property.1

omit [IsFiltered J] in
/-- The target equation of any stage representative. -/
lemma target {X Y : Obj D} {f : Hom D X Y} (r : HomRep D f) :
    objι D r.j r.mor.2.1 = Y := by
  rw [← target_arrι, r.eq]
  exact f.property.2

end HomRep

/-- A finite family of stages and arrows has a common cocone. -/
lemma exists_finite_cocone {ι κ : Type*} [Finite ι] [Finite κ]
    (O : ι → J) (s t : κ → ι) (f : ∀ k, O (s k) ⟶ O (t k)) :
    ∃ (k : J) (u : ∀ i, O i ⟶ k), ∀ a, f a ≫ u (t a) = u (s a) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let O' : Finset J := Finset.univ.image O
  let H : Finset (Σ' (X Y : J) (_ : X ∈ O') (_ : Y ∈ O'), X ⟶ Y) :=
    Finset.univ.image fun a ↦
      ⟨O (s a), O (t a), by simp [O'], by simp [O'], f a⟩
  obtain ⟨k, u, hu⟩ := IsFiltered.sup_exists O' H
  exact ⟨k, fun i ↦ u (by simp [O']), fun a ↦
    hu _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))⟩

/-- Compose two total morphisms using an equality between the middle objects. -/
def TotalArrows.comp {C : Cat.{v, v}} {f g : TotalArrows C}
    (h : f.2.1 = g.1) : TotalArrows C :=
  ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩

@[simp] lemma TotalArrows.comp_src {C : Cat.{v, v}} {f g : TotalArrows C}
    (h : f.2.1 = g.1) : (TotalArrows.comp h).1 = f.1 := rfl

@[simp] lemma TotalArrows.comp_tgt {C : Cat.{v, v}} {f g : TotalArrows C}
    (h : f.2.1 = g.1) : (TotalArrows.comp h).2.1 = g.2.1 := rfl

@[simp] lemma TotalArrows.map_map {C E F : Cat.{v, v}} (f : C ⟶ E) (g : E ⟶ F)
    (a : TotalArrows C) : TotalArrows.map g (TotalArrows.map f a) = TotalArrows.map (f ≫ g) a :=
  rfl

/-- Mapping a functor preserves composition of total morphisms. -/
lemma TotalArrows.map_comp {C E : Cat.{v, v}} (F : C ⟶ E) {f g : TotalArrows C}
    (h : f.2.1 = g.1) :
    TotalArrows.map F (TotalArrows.comp h) =
      TotalArrows.comp (f := TotalArrows.map F f) (g := TotalArrows.map F g)
        (congrArg F.toFunctor.obj h) := by
  simp [TotalArrows.map, TotalArrows.comp, eqToHom_map]

/-- Composition of total morphisms respects equality of both factors. -/
lemma TotalArrows.comp_congr {C : Cat.{v, v}} {f f' g g' : TotalArrows C}
    (hf : f = f') (hg : g = g') {h : f.2.1 = g.1} {h' : f'.2.1 = g'.1} :
    TotalArrows.comp h = TotalArrows.comp h' := by
  subst f'
  subst g'
  rfl

/-- Associativity of composition of total morphisms. -/
lemma TotalArrows.comp_assoc {C : Cat.{v, v}} {f g h : TotalArrows C}
    (hf : f.2.1 = g.1) (hg : g.2.1 = h.1) :
    TotalArrows.comp (f := TotalArrows.comp hf) (g := h) hg =
      TotalArrows.comp (f := f) (g := TotalArrows.comp hg) hf := by
  simp [TotalArrows.comp, Category.assoc]

/-- Data exhibiting a composite of two quotient morphisms at one stage. -/
structure CompData {X Y Z : Obj D} (f : Hom D X Y) (g : Hom D Y Z) where
  /-- A representative of the first morphism. -/
  left : HomRep D f
  /-- A representative of the second morphism. -/
  right : HomRep D g
  /-- A common stage. -/
  k : J
  /-- The first representative maps to the common stage. -/
  u : left.j ⟶ k
  /-- The second representative maps to the common stage. -/
  v : right.j ⟶ k
  /-- The middle objects agree at the common stage. -/
  mid : (D.map u).toFunctor.obj left.mor.2.1 =
    (D.map v).toFunctor.obj right.mor.1

namespace CompData

variable {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}

/-- The first morphism transported to the common stage. -/
def leftMap (c : CompData D f g) : TotalArrows (D.obj c.k) :=
  TotalArrows.map (D.map c.u) c.left.mor

/-- The second morphism transported to the common stage. -/
def rightMap (c : CompData D f g) : TotalArrows (D.obj c.k) :=
  TotalArrows.map (D.map c.v) c.right.mor

/-- The composite at the common stage. -/
def arrow (c : CompData D f g) : TotalArrows (D.obj c.k) :=
  TotalArrows.comp (f := c.leftMap) (g := c.rightMap) c.mid

/-- The quotient morphism represented by a composition datum. -/
def hom (c : CompData D f g) : Hom D X Z :=
  ⟨arrι D c.k c.arrow, by
    constructor
    · rw [source_arrι]
      -- The source of a total composite is the source of its first factor.
      change objι D c.k ((D.map c.u).toFunctor.obj c.left.mor.1) = X
      exact ((D ⋙ Cat.objects).ιColimitType_map c.u c.left.mor.1).trans c.left.source
    · rw [target_arrι]
      -- The target of a total composite is the target of its second factor.
      change objι D c.k ((D.map c.v).toFunctor.obj c.right.mor.2.1) = Z
      exact ((D ⋙ Cat.objects).ιColimitType_map c.v c.right.mor.2.1).trans
        c.right.target⟩

/-- Composition data exists for any choice of stage representatives. -/
noncomputable def ofReps (r : HomRep D f) (s : HomRep D g) : CompData D f g :=
  let e := exists_stage_eq_of_objι_eq D (r.target.trans s.source.symm)
  ⟨r, s, e.choose, e.choose_spec.choose, e.choose_spec.choose_spec.choose,
    e.choose_spec.choose_spec.choose_spec⟩

end CompData

omit [IsFiltered J] in
/-- Transport along a diagram identity is the identity on total morphisms. -/
lemma TotalArrows.map_id_stage (j : J) (a : TotalArrows (D.obj j)) :
    TotalArrows.map (D.map (𝟙 j)) a = a := by
  rw [D.map_id]
  rfl

omit [IsFiltered J] in
/-- Functoriality of total-morphism transport along a filtered diagram. -/
lemma TotalArrows.map_map_stage {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (a : TotalArrows (D.obj i)) :
    TotalArrows.map (D.map g) (TotalArrows.map (D.map f) a) =
      TotalArrows.map (D.map (f ≫ g)) a := by
  rw [D.map_comp]
  rfl

namespace HomRep

/-- Two representatives have equal transports to a common stage above prescribed stages. -/
lemma exists_common_transport {X Y : Obj D} {f : Hom D X Y}
    (r s : HomRep D f) {kr ks : J} (ur : r.j ⟶ kr) (us : s.j ⟶ ks) :
    ∃ (k : J) (a : kr ⟶ k) (b : ks ⟶ k),
      TotalArrows.map (D.map a) (TotalArrows.map (D.map ur) r.mor) =
        TotalArrows.map (D.map b) (TotalArrows.map (D.map us) s.mor) := by
  classical
  obtain ⟨k₀, v, w, h⟩ := exists_stage_eq_of_arrι_eq D (r.eq.trans s.eq.symm)
  let O : Finset J := {kr, ks, k₀, r.j, s.j}
  let H : Finset (Σ' (X Y : J) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    {⟨r.j, kr, by simp [O], by simp [O], ur⟩,
     ⟨s.j, ks, by simp [O], by simp [O], us⟩,
     ⟨r.j, k₀, by simp [O], by simp [O], v⟩,
     ⟨s.j, k₀, by simp [O], by simp [O], w⟩}
  obtain ⟨k, u, hu⟩ := IsFiltered.sup_exists O H
  have hur : ur ≫ u (by simp [O] : kr ∈ O) = u (by simp [O] : r.j ∈ O) :=
    hu _ _ (by simp [H])
  have hus : us ≫ u (by simp [O] : ks ∈ O) = u (by simp [O] : s.j ∈ O) :=
    hu _ _ (by simp [H])
  have hv : v ≫ u (by simp [O] : k₀ ∈ O) = u (by simp [O] : r.j ∈ O) :=
    hu _ _ (by simp [H])
  have hw : w ≫ u (by simp [O] : k₀ ∈ O) = u (by simp [O] : s.j ∈ O) :=
    hu _ _ (by simp [H])
  refine ⟨k, u (by simp [O]), u (by simp [O]), ?_⟩
  calc
    _ = TotalArrows.map (D.map (ur ≫ u (by simp [O] : kr ∈ O))) r.mor :=
      TotalArrows.map_map_stage D ur _ _
    _ = TotalArrows.map (D.map (v ≫ u (by simp [O] : k₀ ∈ O))) r.mor := by
      rw [hur, hv]
    _ = TotalArrows.map (D.map (u (by simp [O] : k₀ ∈ O)))
        (TotalArrows.map (D.map v) r.mor) := (TotalArrows.map_map_stage D v _ _).symm
    _ = TotalArrows.map (D.map (u (by simp [O] : k₀ ∈ O)))
        (TotalArrows.map (D.map w) s.mor) := congrArg _ h
    _ = TotalArrows.map (D.map (w ≫ u (by simp [O] : k₀ ∈ O))) s.mor :=
      TotalArrows.map_map_stage D w _ _
    _ = TotalArrows.map (D.map (us ≫ u (by simp [O] : ks ∈ O))) s.mor := by
      rw [hw, hus]
    _ = _ := (TotalArrows.map_map_stage D us _ _).symm

end HomRep

namespace CompData

/-- Any two composition data represent the same quotient morphism. -/
lemma hom_eq {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}
    (c d : CompData D f g) : c.hom = d.hom := by
  obtain ⟨kl, al, bl, hl⟩ := HomRep.exists_common_transport D c.left d.left c.u d.u
  obtain ⟨kr, ar, br, hr⟩ := HomRep.exists_common_transport D c.right d.right c.v d.v
  obtain ⟨k, p, q, hp, hq⟩ := IsFiltered.bowtie al ar bl br
  apply Subtype.ext
  apply ((D ⋙ totalArrowsFunctor).ιColimitType_eq_iff_of_isFiltered _ _).mpr
  refine ⟨k, al ≫ p, bl ≫ p, ?_⟩
  -- Expose the total-morphism functor before comparing the two stage composites.
  change TotalArrows.map (D.map (al ≫ p)) c.arrow =
    TotalArrows.map (D.map (bl ≫ p)) d.arrow
  simp only [arrow, leftMap, rightMap, TotalArrows.map_comp]
  have hl'' :
      TotalArrows.map (D.map (al ≫ p)) (TotalArrows.map (D.map c.u) c.left.mor) =
        TotalArrows.map (D.map (bl ≫ p)) (TotalArrows.map (D.map d.u) d.left.mor) := by
    simpa only [TotalArrows.map_map, ← D.map_comp, Category.assoc] using
      congrArg (TotalArrows.map (D.map p)) hl
  have hr'' :
      TotalArrows.map (D.map (ar ≫ q)) (TotalArrows.map (D.map c.v) c.right.mor) =
        TotalArrows.map (D.map (br ≫ q)) (TotalArrows.map (D.map d.v) d.right.mor) := by
    simpa only [TotalArrows.map_map, ← D.map_comp, Category.assoc] using
      congrArg (TotalArrows.map (D.map q)) hr
  apply TotalArrows.comp_congr
  · exact hl''
  · simpa only [← hp, ← hq] using hr''

end CompData

/-- The chosen composition datum for two morphisms. -/
noncomputable def compData {X Y Z : Obj D} (f : Hom D X Y) (g : Hom D Y Z) :
    CompData D f g := CompData.ofReps (D := D) (rep D f) (rep D g)

/-- Composition in the concrete filtered-colimit model. -/
noncomputable def comp {X Y Z : Obj D} (f : Hom D X Y) (g : Hom D Y Z) : Hom D X Z :=
  (compData D f g).hom

/-- Every composition datum computes the chosen composite. -/
lemma comp_eq {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}
    (c : CompData D f g) : comp D f g = c.hom :=
  CompData.hom_eq D (compData D f g) c

/-- The identity total morphism at an object. -/
def TotalArrows.id {C : Cat.{v, v}} (X : C) : TotalArrows C := ⟨X, X, 𝟙 X⟩

@[simp] lemma TotalArrows.map_id {C E : Cat.{v, v}} (F : C ⟶ E) (X : C) :
    TotalArrows.map F (TotalArrows.id X) = TotalArrows.id (F.toFunctor.obj X) := by
  simp [TotalArrows.map, TotalArrows.id]

/-- Equality of objects gives equality of their identity total morphisms. -/
lemma TotalArrows.id_congr {C : Cat.{v, v}} {X Y : C} (h : X = Y) :
    TotalArrows.id X = TotalArrows.id Y := by subst Y; rfl

/-- Right composition with an identity total morphism. -/
lemma TotalArrows.comp_id {C : Cat.{v, v}} {f : TotalArrows C} {X : C}
    (h : f.2.1 = X) : TotalArrows.comp (g := TotalArrows.id X) h = f := by
  rcases f with ⟨X, Y, f⟩
  dsimp only at h
  subst Y
  simp [TotalArrows.comp, TotalArrows.id]

/-- Left composition with an identity total morphism. -/
lemma TotalArrows.id_comp {C : Cat.{v, v}} {f : TotalArrows C} {X : C}
    (h : X = f.1) : TotalArrows.comp (f := TotalArrows.id X) h = f := by
  rcases f with ⟨X, Y, f⟩
  dsimp only at h
  subst X
  simp [TotalArrows.comp, TotalArrows.id]

namespace ObjRep

/-- The identity arrow represented by an object representative. -/
def idArrow {X : Obj D} (r : ObjRep D X) : TotalArrows (D.obj r.j) :=
  TotalArrows.id r.obj

/-- The identity quotient morphism represented by an object representative. -/
def idHom {X : Obj D} (r : ObjRep D X) : Hom D X X :=
  ⟨arrι D r.j r.idArrow, by simpa [idArrow, TotalArrows.id] using r.eq,
    by simpa [idArrow, TotalArrows.id] using r.eq⟩

/-- An object representative as a representative of its identity morphism. -/
def idRep {X : Obj D} (r : ObjRep D X) : HomRep D r.idHom :=
  ⟨r.j, r.idArrow, rfl⟩

end ObjRep

/-- The identity in the concrete filtered-colimit model. -/
noncomputable def id (X : Obj D) : Hom D X X := (objectRep D X).idHom

/-- Any object representative computes the chosen identity. -/
lemma id_eq {X : Obj D} (r : ObjRep D X) : id D X = r.idHom := by
  obtain ⟨k, u, v, h⟩ := exists_stage_eq_of_objι_eq D
    ((objectRep D X).eq.trans r.eq.symm)
  apply Subtype.ext
  apply ((D ⋙ totalArrowsFunctor).ιColimitType_eq_iff_of_isFiltered _ _).mpr
  refine ⟨k, u, v, ?_⟩
  change TotalArrows.map (D.map u) (TotalArrows.id _) =
    TotalArrows.map (D.map v) (TotalArrows.id _)
  simpa only [TotalArrows.map_id] using TotalArrows.id_congr h

/-- Right identity for composition in the concrete model. -/
lemma comp_id {X Y : Obj D} (f : Hom D X Y) : comp D f (id D Y) = f := by
  let r := objectRep D Y
  rw [id_eq D r]
  let c := CompData.ofReps (D := D) (rep D f) r.idRep
  rw [comp_eq D c]
  apply Subtype.ext
  change arrι D c.k c.arrow = f.val
  have ha : c.arrow = TotalArrows.map (D.map c.u) (rep D f).mor := by
    -- Expose the stage composite before cancelling its right identity.
    change TotalArrows.comp (f := c.leftMap) (g := c.rightMap) c.mid = _
    have hr : c.rightMap = TotalArrows.id c.rightMap.1 := by
      change TotalArrows.map (D.map c.v) (TotalArrows.id c.right.mor.1) = _
      exact TotalArrows.map_id _ _
    exact (TotalArrows.comp_congr rfl hr).trans
      (TotalArrows.comp_id (by
        simpa only [CompData.leftMap, CompData.rightMap, TotalArrows.id,
          TotalArrows.map] using c.mid))
  rw [ha]
  exact ((D ⋙ totalArrowsFunctor).ιColimitType_map c.u (rep D f).mor).trans (rep D f).eq

/-- Left identity for composition in the concrete model. -/
lemma id_comp {X Y : Obj D} (f : Hom D X Y) : comp D (id D X) f = f := by
  let r := objectRep D X
  rw [id_eq D r]
  let c := CompData.ofReps (D := D) r.idRep (rep D f)
  rw [comp_eq D c]
  apply Subtype.ext
  change arrι D c.k c.arrow = f.val
  have ha : c.arrow = TotalArrows.map (D.map c.v) (rep D f).mor := by
    -- Expose the stage composite before cancelling its left identity.
    change TotalArrows.comp (f := c.leftMap) (g := c.rightMap) c.mid = _
    have hl : c.leftMap = TotalArrows.id c.leftMap.2.1 := by
      change TotalArrows.map (D.map c.u) (TotalArrows.id c.left.mor.2.1) = _
      exact TotalArrows.map_id _ _
    exact (TotalArrows.comp_congr hl rfl).trans
      (TotalArrows.id_comp (by
        simpa only [CompData.leftMap, CompData.rightMap, TotalArrows.id,
          TotalArrows.map] using c.mid))
  rw [ha]
  exact ((D ⋙ totalArrowsFunctor).ιColimitType_map c.v (rep D f).mor).trans (rep D f).eq

/-- Mapping along an identity functor is the identity on total morphisms. -/
lemma TotalArrows.map_id_functor {C : Cat.{v, v}} (f : TotalArrows C) :
    TotalArrows.map (𝟙 C) f = f := rfl

/-- Data exhibiting a threefold composite at one stage. -/
structure TripleData {W X Y Z : Obj D} (f : Hom D W X) (g : Hom D X Y)
    (h : Hom D Y Z) where
  /-- A representative of the first morphism. -/
  left : HomRep D f
  /-- A representative of the second morphism. -/
  middle : HomRep D g
  /-- A representative of the third morphism. -/
  right : HomRep D h
  /-- A common stage. -/
  k : J
  /-- The first representative maps to the common stage. -/
  u : left.j ⟶ k
  /-- The second representative maps to the common stage. -/
  v : middle.j ⟶ k
  /-- The third representative maps to the common stage. -/
  w : right.j ⟶ k
  /-- The first middle-object equation. -/
  mid₁ : (D.map u).toFunctor.obj left.mor.2.1 =
    (D.map v).toFunctor.obj middle.mor.1
  /-- The second middle-object equation. -/
  mid₂ : (D.map v).toFunctor.obj middle.mor.2.1 =
    (D.map w).toFunctor.obj right.mor.1

namespace TripleData

variable {W X Y Z : Obj D} {f : Hom D W X} {g : Hom D X Y} {h : Hom D Y Z}

/-- Three representatives can be transported to a stage with both composites defined. -/
noncomputable def ofReps (r : HomRep D f) (s : HomRep D g) (t : HomRep D h) :
    TripleData D f g h :=
  let e₁ := exists_stage_eq_of_objι_eq D (r.target.trans s.source.symm)
  let e₂ := exists_stage_eq_of_objι_eq D (s.target.trans t.source.symm)
  let u₁ := e₁.choose_spec.choose
  let v₁ := e₁.choose_spec.choose_spec.choose
  let u₂ := e₂.choose_spec.choose
  let v₂ := e₂.choose_spec.choose_spec.choose
  let e := IsFiltered.span v₁ u₂
  let a := e.choose_spec.choose
  let b := e.choose_spec.choose_spec.choose
  have hab : v₁ ≫ a = u₂ ≫ b := e.choose_spec.choose_spec.choose_spec
  have h₁ : (D.map (u₁ ≫ a)).toFunctor.obj r.mor.2.1 =
      (D.map (v₁ ≫ a)).toFunctor.obj s.mor.1 := by
    simpa only [D.map_comp, Cat.Hom.comp_obj] using
      congrArg (D.map a).toFunctor.obj e₁.choose_spec.choose_spec.choose_spec
  have h₂ : (D.map (v₁ ≫ a)).toFunctor.obj s.mor.2.1 =
      (D.map (v₂ ≫ b)).toFunctor.obj t.mor.1 := by
    rw [hab]
    simpa only [D.map_comp, Cat.Hom.comp_obj] using
      congrArg (D.map b).toFunctor.obj e₂.choose_spec.choose_spec.choose_spec
  ⟨r, s, t, e.choose, u₁ ≫ a, v₁ ≫ a, v₂ ≫ b, h₁, h₂⟩

/-- The left-hand composition data in a threefold composite. -/
def pairLeft (t : TripleData D f g h) : CompData D f g :=
  ⟨t.left, t.middle, t.k, t.u, t.v, t.mid₁⟩

/-- The right-hand composition data in a threefold composite. -/
def pairRight (t : TripleData D f g h) : CompData D g h :=
  ⟨t.middle, t.right, t.k, t.v, t.w, t.mid₂⟩

/-- The right pair as a stage representative. -/
def pairRightRep (t : TripleData D f g h) : HomRep D t.pairRight.hom :=
  ⟨t.k, t.pairRight.arrow, rfl⟩

/-- The left pair as a stage representative. -/
def pairLeftRep (t : TripleData D f g h) : HomRep D t.pairLeft.hom :=
  ⟨t.k, t.pairLeft.arrow, rfl⟩

/-- Data for the right-associated threefold composite. -/
def leftData (t : TripleData D f g h) : CompData D f t.pairRight.hom where
  left := t.left
  right := t.pairRightRep
  k := t.k
  u := t.u
  v := 𝟙 t.k
  mid := by simpa [pairRightRep, pairRight, CompData.leftMap, CompData.arrow,
    TotalArrows.comp, TotalArrows.map] using t.mid₁

/-- Data for the left-associated threefold composite. -/
def rightData (t : TripleData D f g h) : CompData D t.pairLeft.hom h where
  left := t.pairLeftRep
  right := t.right
  k := t.k
  u := 𝟙 t.k
  v := t.w
  mid := by simpa [pairLeftRep, pairLeft, CompData.rightMap, CompData.arrow,
    TotalArrows.comp, TotalArrows.map] using t.mid₂

omit [IsFiltered J] in
/-- The two associations give the same total morphism at the common stage. -/
lemma arrow_eq (t : TripleData D f g h) : t.leftData.arrow = t.rightData.arrow := by
  simpa only [leftData, rightData, pairLeft, pairRight, pairLeftRep, pairRightRep,
    CompData.arrow, CompData.leftMap, CompData.rightMap, D.map_id, TotalArrows.map_id_functor]
    using (TotalArrows.comp_assoc
      (f := TotalArrows.map (D.map t.u) t.left.mor)
      (g := TotalArrows.map (D.map t.v) t.middle.mor)
      (h := TotalArrows.map (D.map t.w) t.right.mor) t.mid₁ t.mid₂).symm

end TripleData

/-- Associativity of composition in the concrete filtered-colimit model. -/
lemma comp_assoc {W X Y Z : Obj D} (f : Hom D W X) (g : Hom D X Y) (h : Hom D Y Z) :
    comp D f (comp D g h) = comp D (comp D f g) h := by
  let t := TripleData.ofReps (D := D) (rep D f) (rep D g) (rep D h)
  rw [comp_eq D t.pairRight, comp_eq D t.pairLeft,
    comp_eq D t.leftData, comp_eq D t.rightData]
  apply Subtype.ext
  change arrι D t.k t.leftData.arrow = arrι D t.k t.rightData.arrow
  rw [t.arrow_eq]

/-- The category structure on the concrete filtered-colimit model. -/
noncomputable instance category : Category.{v} (Obj D) where
  Hom X Y := Hom D X Y
  id := id D
  comp f g := comp D f g
  id_comp := id_comp D
  comp_id := comp_id D
  assoc f g h := (comp_assoc D f g h).symm

end FilteredColimitModel

end CategoryTheory.Cat
