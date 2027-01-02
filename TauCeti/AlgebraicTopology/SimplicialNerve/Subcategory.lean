/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.CategoryTheory.Enriched.Basic

/-!
# Simplicial nerves of subcategories

Restrict a simplicial category simultaneously on objects and on morphisms. On mapping
simplicial sets we take the full subcomplexes on the selected morphisms. The resulting
map of simplicial nerves is a monomorphism, even though it need not be fully faithful.
-/

public section

open CategoryTheory SimplicialCategory Simplicial SSet

universe w v u u₁ u₂ u₃

namespace CategoryTheory.EnrichedFunctor

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {A : Type u₁} {C : Type u₂} {D : Type u₃}
  [EnrichedCategory V A] [EnrichedCategory V C] [EnrichedCategory V D]

private lemma congr_map_of_eq {G H : EnrichedFunctor V A D} (h : G = H)
    (i j : A) (e : (G.obj i ⟶[V] G.obj j) = (H.obj i ⟶[V] H.obj j)) :
    G.map i j ≫ eqToHom e = H.map i j := by
  subst H
  simp

/-- Cancellation of an enriched functor injective on objects and monic on hom objects. -/
theorem injective_postcomp (F : EnrichedFunctor V C D) (hobj : Function.Injective F.obj)
    [∀ a b, Mono (F.map a b)] :
    Function.Injective (fun G : EnrichedFunctor V A C ↦ G.comp V F) := by
  intro G H h
  have he (i : A) : G.obj i = H.obj i := hobj (congrArg (fun K ↦ K.obj i) h)
  refine EnrichedFunctor.ext V he fun i j ↦ ?_
  rw [← cancel_mono (F.map (H.obj i) (H.obj j)), Category.assoc,
    ← F.map_comp_eqToHom (he i) (he j), ← Category.assoc]
  exact congr_map_of_eq h i j _

end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.SimplicialNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C]
  [Category.{v} D] [SimplicialCategory D]

/-- A simplicial functor injective on objects and on each mapping simplicial set
induces a monomorphism on simplicial nerves. -/
theorem mono_simplicialNerveMap_of_mono (F : EnrichedFunctor SSet.{v} C D)
    (hobj : Function.Injective F.obj) [∀ a b, Mono (F.map a b)] :
    Mono (simplicialNerveMap F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro G H h
  rw [simplicialNerveMap_app, simplicialNerveMap_app] at h
  exact F.injective_postcomp hobj h

variable (P : ObjectProperty C) (W : MorphismProperty C) [W.IsMultiplicative]

/-- The simplicial category restricted to objects satisfying `P` and morphisms
satisfying `W`. -/
abbrev Restricted :=
  ObjectProperty.FullSubcategory (fun X : WideSubcategory W ↦ P X.obj)

/-- Inclusion of the restricted simplicial category. -/
noncomputable abbrev inclusion : EnrichedFunctor SSet.{v} (Restricted P W) C where
  obj X := X.obj.obj
  map X Y := (WideSubcategory.simplicialInclusion W).map X.obj Y.obj
  map_id X := (WideSubcategory.simplicialInclusion W).map_id X.obj
  map_comp X Y Z := (WideSubcategory.simplicialInclusion W).map_comp X.obj Y.obj Z.obj

instance (X Y : Restricted P W) : Mono ((inclusion P W).map X Y) :=
  inferInstanceAs (Mono ((WideSubcategory.simplicialInclusion W).map X.obj Y.obj))

theorem inclusion_injective : Function.Injective (inclusion P W).obj := by
  rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩ (h : x = y)
  subst y
  rfl

/-- The simplicial nerve of a restriction is a simplicial subset of the original nerve. -/
instance : Mono (simplicialNerveMap (inclusion P W)) :=
  mono_simplicialNerveMap_of_mono _ (inclusion_injective P W)

instance [∀ a b : C, KanComplex (sHom a b)] (X Y : Restricted P W) : KanComplex (sHom X Y) :=
  inferInstanceAs (KanComplex (sHom X.obj Y.obj))

/-- Edges of the restricted simplicial nerve between fixed vertices correspond exactly to
the morphisms satisfying the chosen property. -/
noncomputable def restrictedEdgeEquiv (X Y : Restricted P W) :
    (SimplicialNerve (Restricted P W)).Edge ((vertexEquiv _).symm X) ((vertexEquiv _).symm Y) ≃
      {f : X.obj.obj ⟶ Y.obj.obj // W f} :=
  homEquiv.trans
    { toFun f := ⟨f.hom.hom, f.hom.property⟩
      invFun f := ObjectProperty.homMk ⟨f.val, f.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The inclusion on nerves forgets the proof of the morphism property. -/
theorem homEquiv_map_inclusion {X Y : Restricted P W}
    (e : (SimplicialNerve (Restricted P W)).Edge ((vertexEquiv _).symm X)
      ((vertexEquiv _).symm Y)) :
    homEquiv ((e.map (simplicialNerveMap (inclusion P W))).ofEq
      (simplicialNerveMap_app_vertexEquiv_symm (inclusion P W) X)
      (simplicialNerveMap_app_vertexEquiv_symm (inclusion P W) Y)) =
      (restrictedEdgeEquiv P W X Y e).val := by
  rw [homEquiv_ofEq_map_simplicialNerveMap]
  apply (eHomEquiv SSet).injective
  rw [Equiv.apply_symm_apply]
  exact WideSubcategory.eHomEquiv_ι (homEquiv e).hom

/-- Vertices of the restricted nerve are precisely the selected objects. -/
noncomputable def restrictedVertexEquiv :
    SimplicialNerve (Restricted P W) _⦋0⦌ ≃ {X : C // P X} :=
  (vertexEquiv _).trans
    { toFun X := ⟨X.obj.obj, X.property⟩
      invFun x := ⟨⟨x.val⟩, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem vertexEquiv_map_inclusion (x : SimplicialNerve (Restricted P W) _⦋0⦌) :
    vertexEquiv C ((simplicialNerveMap (inclusion P W)).app _ x) =
      (restrictedVertexEquiv P W x).val :=
  vertexEquiv_simplicialNerveMap_app (inclusion P W) x

end CategoryTheory.SimplicialNerve
