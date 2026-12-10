/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Comparison

/-!
# Equivalence between empty-vertical double categories and strict 2-categories

For any strict double category `D`, the globular double presentation of its horizontal
strict bicategory embeds into `D` via `TauCeti.StrictDoubleCategory.ofGlobularDouble`,
naturally in strict double functors. This inclusion exhibits the globular double
presentation as a coreflection of strict double categories into strict 2-categories:
strict double functors from `GlobularDouble.doubleCategory B` to `D` correspond
bijectively to strict 2-functors from `B` to `D.HorizontalBicategory`, naturally in both
arguments. In particular, `StrictPseudofunctor.globularDoubleFunctor` is a bijection on
strict 2-functors.

When the vertical arrows of `D` are paths in an empty quiver, `D` has no nontrivial
vertical boundaries, so `TauCeti.StrictDoubleCategory.toGlobularDouble` provides a strict
two-sided inverse to `ofGlobularDouble`, yielding a strict double isomorphism
`TauCeti.StrictDoubleCategory.globularDoubleIso` between `D` and
`GlobularDouble.doubleCategory D.HorizontalBicategory`. Consequently, strict double
functors out of an empty-vertical strict double category `D₁` into any strict double
category `D₂` correspond bijectively to strict 2-functors from `D₁.HorizontalBicategory`
to `D₂.HorizontalBicategory`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
-/

public section

universe s s₁ s₂ s₃ u u₁ u₂ u₃ h h₁ h₂ h₃ v v₁ v₂ v₃ w w' w'' v' v'' u' u''

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

section OfGlobularDouble

namespace StrictDoubleCategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- Include the globular double presentation of `D.HorizontalBicategory` into `D` by
forgetting the globular wrapper on objects, horizontal edges, and cells, and sending empty
vertical paths to vertical identity edges. -/
@[expose]
noncomputable def ofGlobularDouble :
    StrictDoubleFunctor (GlobularDouble.doubleCategory D.HorizontalBicategory) D where
  obj a := a.obj
  hMap p := p.edge
  hMap_id _ := rfl
  hMap_comp _ _ := rfl
  vMap {a _} l := by
    cases l with
    | nil => exact edgeId V a.obj
    | cons _ f => exact f.elim
  vMap_id _ := rfl
  vMap_comp {a _ _} l r := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      cases r with
      | cons _ f => exact f.elim
      | nil => exact (Category.id_comp (self := V) (edgeId V a.obj)).symm
  map {a b c d p q l r} α := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      cases r with
      | cons _ f => exact f.elim
      | nil => exact (GlobularDouble.cellEquiv D.HorizontalBicategory p q α).cell
  map_hId {a _} l := by
    cases l with
    | cons _ f => exact f.elim
    | nil =>
      dsimp only [edgeId, StrictBicategory.category]
      rw [GlobularDouble.cellEquiv_hId, HorizontalGlobular.id_cell, Cell.cast_rfl]
      exact (D.hId_id a.obj).symm
  map_vId p := by
    dsimp only [edgeId, Quiver.pathCategory_id]
    rw [GlobularDouble.cellEquiv_vId, HorizontalGlobular.id_cell, Cell.cast_rfl]
  map_hComp {_ _ _ _ _ _ p q r t l m n} α β := by
    cases l <;> cases m <;> cases n <;> try contradiction
    dsimp only [edgeComp, StrictBicategory.category]
    rw [GlobularDouble.cellEquiv_hComp, HorizontalBicategory.hComp_cell, Cell.cast_rfl]
  map_vComp {_ _ _ _ _ _ p q r l m n t} α β := by
    cases l <;> cases m <;> cases n <;> cases t <;> try contradiction
    dsimp only [edgeComp, Quiver.pathCategory_comp, Quiver.Path.comp_nil]
    rw [GlobularDouble.cellEquiv_vComp, HorizontalGlobular.comp_cell]

variable {D}

@[simp]
theorem ofGlobularDouble_obj (a : D.HorizontalBicategory) :
    D.ofGlobularDouble.obj a = a.obj := (rfl)

@[simp]
theorem ofGlobularDouble_hMap {a b : D.HorizontalBicategory}
    (p : Edge (StrictBicategory.category D.HorizontalBicategory) a b) :
    D.ofGlobularDouble.hMap p = p.edge := (rfl)

@[simp]
theorem ofGlobularDouble_vMap_nil (a : D.HorizontalBicategory) :
    D.ofGlobularDouble.vMap
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) a) =
      edgeId V a.obj := (rfl)

@[simp]
theorem ofGlobularDouble_map {a b : D.HorizontalBicategory} {p q : a ⟶ b}
    (α : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell p q
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) a)
      (@Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) b)) :
    D.ofGlobularDouble.map α =
      (GlobularDouble.cellEquiv D.HorizontalBicategory p q α).cell := (rfl)

variable (D) in
/-- Evaluating the horizontal bicategory after `ofGlobularDouble` recovers
`GlobularDouble.evaluation` on `D.HorizontalBicategory`. -/
@[simp]
theorem ofGlobularDouble_mapHorizontalBicategory :
    D.ofGlobularDouble.mapHorizontalBicategory =
      GlobularDouble.evaluation D.HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    rw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell, ofGlobularDouble_map,
      GlobularDouble.evaluation_map₂]
    exact eq_of_heq (Cell.cast_heq _ _ _ _ _)

variable (D) in
/-- Inserting `D.HorizontalBicategory` into its globular double presentation and then
projecting along `ofGlobularDouble` recovers the identity strict 2-functor. -/
theorem inclusion_comp_ofGlobularDouble_mapHorizontalBicategory :
    (GlobularDouble.inclusion D.HorizontalBicategory).comp
        D.ofGlobularDouble.mapHorizontalBicategory =
      StrictPseudofunctor.id D.HorizontalBicategory := by
  rw [ofGlobularDouble_mapHorizontalBicategory, GlobularDouble.inclusion_comp_evaluation]

end StrictDoubleCategory

namespace StrictDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- The canonical inclusion `ofGlobularDouble` is natural in all strict double functors. -/
theorem ofGlobularDouble_naturality (F : StrictDoubleFunctor D₁ D₂) :
    F.mapHorizontalBicategory.globularDoubleFunctor.comp D₂.ofGlobularDouble =
      D₁.ofGlobularDouble.comp F := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l with
    | cons _ f => exact f.elim
    | nil => exact heq_of_eq (F.vMap_id a.obj).symm
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    dsimp only [comp_map]
    -- Unfold the empty-path boundary maps of `globularDoubleFunctor` across the cell equality.
    erw [StrictDoubleCategory.ofGlobularDouble_map, StrictPseudofunctor.globularDoubleFunctor_map,
      mapHorizontalBicategory_map₂_cell]
    exact Cell.cast_heq _ _ _ _ _

end StrictDoubleFunctor

namespace StrictDoubleCategory.GlobularDouble

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- For the globular double presentation of a strict bicategory `B`, `ofGlobularDouble`
agrees with the double functor induced by `evaluation B`. -/
@[simp]
theorem ofGlobularDouble_doubleCategory :
    (doubleCategory B).ofGlobularDouble = (evaluation B).globularDoubleFunctor := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l with
    | nil => rfl
    | cons _ f => exact f.elim
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    apply heq_of_eq
    apply (cellEquiv B _ _).injective
    -- Bridge the `doubleCategory` cell equivalence with `(evaluation B).globularDoubleFunctor`.
    erw [ofGlobularDouble_map]
    exact (StrictPseudofunctor.globularDoubleFunctor_map (evaluation B) α).symm

/-- Including `B` into `doubleCategory B` as a double functor followed by
`ofGlobularDouble` is the identity on `doubleCategory B`. -/
theorem inclusion_globularDoubleFunctor_comp_ofGlobularDouble :
    (inclusion B).globularDoubleFunctor.comp (doubleCategory B).ofGlobularDouble =
      StrictDoubleFunctor.id (doubleCategory B) := by
  rw [ofGlobularDouble_doubleCategory, ← StrictPseudofunctor.comp_globularDoubleFunctor,
    inclusion_comp_evaluation, StrictPseudofunctor.id_globularDoubleFunctor]

end StrictDoubleCategory.GlobularDouble

end OfGlobularDouble

section Coreflection

namespace StrictDoubleCategory.GlobularDouble

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {O : Type u'} {H : Category.{h} O} {V : Category.{v'} O}
  {D : StrictDoubleCategory.{s} O H V}

/-- Strict double functors out of `GlobularDouble.doubleCategory B` correspond bijectively to
strict 2-functors out of `B` into `D.HorizontalBicategory`. -/
noncomputable def functorEquiv :
    StrictDoubleFunctor (doubleCategory B) D ≃ StrictPseudofunctor B D.HorizontalBicategory where
  toFun F := (inclusion B).comp F.mapHorizontalBicategory
  invFun G := G.globularDoubleFunctor.comp D.ofGlobularDouble
  left_inv F := by
    dsimp only
    calc (((inclusion B).comp F.mapHorizontalBicategory).globularDoubleFunctor.comp
          D.ofGlobularDouble)
        = ((inclusion B).globularDoubleFunctor.comp
            F.mapHorizontalBicategory.globularDoubleFunctor).comp D.ofGlobularDouble := by
          rw [StrictPseudofunctor.comp_globularDoubleFunctor]
      _ = (inclusion B).globularDoubleFunctor.comp
            (F.mapHorizontalBicategory.globularDoubleFunctor.comp D.ofGlobularDouble) :=
          StrictDoubleFunctor.comp_assoc _ _ _
      _ = (inclusion B).globularDoubleFunctor.comp
            ((doubleCategory B).ofGlobularDouble.comp F) := by
          rw [F.ofGlobularDouble_naturality]
      _ = ((inclusion B).globularDoubleFunctor.comp
            (doubleCategory B).ofGlobularDouble).comp F := by
          rw [StrictDoubleFunctor.comp_assoc]
      _ = F := by
          rw [inclusion_globularDoubleFunctor_comp_ofGlobularDouble, StrictDoubleFunctor.id_comp]
  right_inv G := by
    dsimp only
    calc (inclusion B).comp
          (G.globularDoubleFunctor.comp D.ofGlobularDouble).mapHorizontalBicategory
        = (inclusion B).comp (G.globularDoubleFunctor.mapHorizontalBicategory.comp
            D.ofGlobularDouble.mapHorizontalBicategory) := by
          rw [StrictDoubleFunctor.comp_mapHorizontalBicategory]
      _ = ((inclusion B).comp G.globularDoubleFunctor.mapHorizontalBicategory).comp
            D.ofGlobularDouble.mapHorizontalBicategory :=
          (StrictPseudofunctor.comp_assoc _ _ _).symm
      _ = (G.comp (inclusion D.HorizontalBicategory)).comp
            D.ofGlobularDouble.mapHorizontalBicategory := by
          rw [G.globularDoubleFunctor_inclusion_naturality]
      _ = G.comp ((inclusion D.HorizontalBicategory).comp
            D.ofGlobularDouble.mapHorizontalBicategory) :=
          StrictPseudofunctor.comp_assoc _ _ _
      _ = G := by
          rw [D.inclusion_comp_ofGlobularDouble_mapHorizontalBicategory,
            StrictPseudofunctor.comp_id]

@[simp]
theorem functorEquiv_apply (F : StrictDoubleFunctor (doubleCategory B) D) :
    functorEquiv F = (inclusion B).comp F.mapHorizontalBicategory := (rfl)

@[simp]
theorem functorEquiv_symm_apply (G : StrictPseudofunctor B D.HorizontalBicategory) :
    functorEquiv.symm G = G.globularDoubleFunctor.comp D.ofGlobularDouble := (rfl)

/-- `functorEquiv` is natural under precomposition by a strict 2-functor. -/
theorem functorEquiv_comp_left {B' : Type u''} [Bicategory.{w', v''} B'] [Bicategory.Strict B']
    (K : StrictPseudofunctor B' B) (F : StrictDoubleFunctor (doubleCategory B) D) :
    functorEquiv (K.globularDoubleFunctor.comp F) = K.comp (functorEquiv F) := by
  rw [functorEquiv_apply, StrictDoubleFunctor.comp_mapHorizontalBicategory,
    ← StrictPseudofunctor.comp_assoc, K.globularDoubleFunctor_inclusion_naturality,
    StrictPseudofunctor.comp_assoc, ← functorEquiv_apply]

/-- The inverse of `functorEquiv` is natural under precomposition by a strict 2-functor. -/
theorem functorEquiv_symm_comp_left {B' : Type u''} [Bicategory.{w', v''} B']
    [Bicategory.Strict B'] (K : StrictPseudofunctor B' B)
    (G : StrictPseudofunctor B D.HorizontalBicategory) :
    functorEquiv.symm (K.comp G) = K.globularDoubleFunctor.comp (functorEquiv.symm G) := by
  rw [functorEquiv_symm_apply, StrictPseudofunctor.comp_globularDoubleFunctor,
    StrictDoubleFunctor.comp_assoc, ← functorEquiv_symm_apply]

/-- `functorEquiv` is natural under postcomposition by a strict double functor. -/
theorem functorEquiv_comp_right {O' : Type u''} {H' : Category.{h₁} O'} {V' : Category.{v''} O'}
    {D' : StrictDoubleCategory.{s₁} O' H' V'}
    (F : StrictDoubleFunctor (doubleCategory B) D) (L : StrictDoubleFunctor D D') :
    functorEquiv (F.comp L) = (functorEquiv F).comp L.mapHorizontalBicategory := by
  rw [functorEquiv_apply, StrictDoubleFunctor.comp_mapHorizontalBicategory,
    ← StrictPseudofunctor.comp_assoc, ← functorEquiv_apply]

/-- The inverse of `functorEquiv` is natural under postcomposition by a strict double
functor. -/
theorem functorEquiv_symm_comp_right {O' : Type u''} {H' : Category.{h₁} O'}
    {V' : Category.{v''} O'} {D' : StrictDoubleCategory.{s₁} O' H' V'}
    (G : StrictPseudofunctor B D.HorizontalBicategory) (L : StrictDoubleFunctor D D') :
    functorEquiv.symm (G.comp L.mapHorizontalBicategory) = (functorEquiv.symm G).comp L := by
  rw [functorEquiv_symm_apply, StrictPseudofunctor.comp_globularDoubleFunctor,
    StrictDoubleFunctor.comp_assoc, L.ofGlobularDouble_naturality,
    ← StrictDoubleFunctor.comp_assoc, ← functorEquiv_symm_apply]

variable {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]

/-- Passing to globular double presentations is a bijection between strict 2-functors `B ⥤ᵖ C`
and strict double functors `doubleCategory B → doubleCategory C`. -/
noncomputable def strictPseudofunctorEquiv :
    StrictPseudofunctor B C ≃ StrictDoubleFunctor (doubleCategory B) (doubleCategory C) where
  toFun F := F.globularDoubleFunctor
  invFun F := (functorEquiv F).comp (evaluation C)
  left_inv F := by
    dsimp only
    rw [functorEquiv_apply, StrictPseudofunctor.comp_assoc,
      F.globularDoubleFunctor_evaluation_naturality, ← StrictPseudofunctor.comp_assoc,
      inclusion_comp_evaluation, StrictPseudofunctor.id_comp]
  right_inv F := by
    dsimp only
    calc ((functorEquiv F).comp (evaluation C)).globularDoubleFunctor
        = (functorEquiv F).globularDoubleFunctor.comp (evaluation C).globularDoubleFunctor :=
          StrictPseudofunctor.comp_globularDoubleFunctor _ _
      _ = (functorEquiv F).globularDoubleFunctor.comp (doubleCategory C).ofGlobularDouble := by
          rw [ofGlobularDouble_doubleCategory]
      _ = F := functorEquiv.left_inv F

@[simp]
theorem strictPseudofunctorEquiv_apply (F : StrictPseudofunctor B C) :
    strictPseudofunctorEquiv F = F.globularDoubleFunctor := (rfl)

/-- Explicit formula for the inverse of `strictPseudofunctorEquiv`. Kept non-`simp` so the
identity and composition `simp` rules remain in normal form. -/
theorem strictPseudofunctorEquiv_symm_apply
    (F : StrictDoubleFunctor (doubleCategory B) (doubleCategory C)) :
    strictPseudofunctorEquiv.symm F = (functorEquiv F).comp (evaluation C) := (rfl)

@[simp]
theorem strictPseudofunctorEquiv_symm_id :
    strictPseudofunctorEquiv.symm (StrictDoubleFunctor.id (doubleCategory B)) =
      StrictPseudofunctor.id B := by
  rw [← StrictPseudofunctor.id_globularDoubleFunctor]
  exact strictPseudofunctorEquiv.left_inv (StrictPseudofunctor.id B)

@[simp]
theorem strictPseudofunctorEquiv_symm_comp {E : Type u''} [Bicategory.{w'', v''} E]
    [Bicategory.Strict E] (F : StrictDoubleFunctor (doubleCategory B) (doubleCategory C))
    (G : StrictDoubleFunctor (doubleCategory C) (doubleCategory E)) :
    strictPseudofunctorEquiv.symm (F.comp G) =
      (strictPseudofunctorEquiv.symm F).comp (strictPseudofunctorEquiv.symm G) := by
  apply strictPseudofunctorEquiv.injective
  rw [Equiv.apply_symm_apply, strictPseudofunctorEquiv_apply,
    StrictPseudofunctor.comp_globularDoubleFunctor, ← strictPseudofunctorEquiv_apply,
    ← strictPseudofunctorEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end StrictDoubleCategory.GlobularDouble

end Coreflection

section EmptyVertical

namespace StrictDoubleCategory

variable {O : Type u} {H : Category.{h} O} {V : Quiver.{v} O}
  [hV : ∀ a b : O, IsEmpty (@Quiver.Hom O V a b)]
  (D : StrictDoubleCategory.{s} O H (pathCategory O V))

/-- Project an empty-vertical strict double category into the globular double presentation of
its horizontal bicategory. Because all vertical paths are empty, every cell is horizontal
globular. -/
@[expose]
noncomputable def toGlobularDouble :
    StrictDoubleFunctor D (GlobularDouble.doubleCategory D.HorizontalBicategory) where
  obj a := ⟨a⟩
  hMap p := ⟨p⟩
  hMap_id _ := rfl
  hMap_comp _ _ := rfl
  vMap {a _} l := by
    cases l with
    | nil =>
      exact @Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩
    | cons _ f => exact ((hV _ _).false f).elim
  vMap_id _ := rfl
  vMap_comp l r := by
    cases l with
    | nil => cases r with
      | nil => rfl
      | cons _ f => exact ((hV _ _).false f).elim
    | cons _ f => exact ((hV _ _).false f).elim
  map {a b c d p q l r} α := by
    cases l with
    | cons _ f => exact ((hV _ _).false f).elim
    | nil =>
      cases r with
      | cons _ f => exact ((hV _ _).false f).elim
      | nil =>
        exact (GlobularDouble.cellEquiv D.HorizontalBicategory
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩
  map_hId {a _} l := by
    cases l with
    | cons _ f => exact ((hV _ _).false f).elim
    | nil =>
      apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
      apply HorizontalGlobular.hom_ext
      -- Empty-path boundaries make the horizontal-identity boundary transports reflexive.
      erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_hId]
      simp only [eqToHom_refl, Category.comp_id, Equiv.apply_symm_apply]
      exact D.hId_id a
  map_vId p := by
    dsimp only [edgeId, Quiver.pathCategory_id]
    apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
    apply HorizontalGlobular.hom_ext
    -- Empty-path boundaries make the cast on the target vertical identity reflexive.
    erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_vId]
    simp only [eqToHom_refl, Category.comp_id, Equiv.apply_symm_apply]
    rfl
  map_hComp {_ _ _ _ _ _ p q r t l m n} α β := by
    cases l with
    | cons _ f => exact ((hV _ _).false f).elim
    | nil => cases m with
      | cons _ f => exact ((hV _ _).false f).elim
      | nil => cases n with
        | cons _ f => exact ((hV _ _).false f).elim
        | nil =>
          apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
          apply HorizontalGlobular.hom_ext
          -- Empty-path boundaries make the horizontal-composition boundary transports reflexive.
          erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_hComp]
          simp [HorizontalBicategory.hComp_cell]
  map_vComp {_ _ _ _ _ _ p q r l m n t} α β := by
    cases l with
    | cons _ f => exact ((hV _ _).false f).elim
    | nil => cases m with
      | cons _ f => exact ((hV _ _).false f).elim
      | nil => cases n with
        | cons _ f => exact ((hV _ _).false f).elim
        | nil => cases t with
          | cons _ f => exact ((hV _ _).false f).elim
          | nil =>
            dsimp only [edgeComp, Quiver.pathCategory_comp, Quiver.Path.comp_nil]
            apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
            apply HorizontalGlobular.hom_ext
            -- Empty-path boundaries make the vertical-composition boundary transports reflexive.
            erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_vComp]
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Equiv.apply_symm_apply]
            rfl

variable {D}

@[simp]
theorem toGlobularDouble_obj (a : O) : D.toGlobularDouble.obj a = ⟨a⟩ := (rfl)

@[simp]
theorem toGlobularDouble_hMap {a b : O} (p : Edge H a b) :
    D.toGlobularDouble.hMap p = ⟨p⟩ := (rfl)

@[simp]
theorem toGlobularDouble_vMap_nil (a : O) :
    D.toGlobularDouble.vMap (@Quiver.Path.nil O V a) =
      @Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩ := (rfl)

@[simp]
theorem toGlobularDouble_map {a b : O} {p q : Edge H a b}
    (α : D.Cell p q (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)) :
    D.toGlobularDouble.map α =
      (GlobularDouble.cellEquiv D.HorizontalBicategory
        (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩ := (rfl)

variable (D)

/-- Projecting an empty-vertical strict double category to its globular double presentation
and including back is the identity strict double functor. -/
@[simp]
theorem toGlobularDouble_comp_ofGlobularDouble :
    D.toGlobularDouble.comp D.ofGlobularDouble = StrictDoubleFunctor.id D := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l with
    | nil => rfl
    | cons _ f => exact ((hV _ _).false f).elim
  · intro a b c d p q l r α
    cases l with
    | cons _ f => exact ((hV _ _).false f).elim
    | nil => cases r with
      | cons _ f => exact ((hV _ _).false f).elim
      | nil =>
        apply heq_of_eq
        dsimp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
        -- Unfold the empty-path boundary maps of `toGlobularDouble`.
        erw [toGlobularDouble_map, ofGlobularDouble_map, Equiv.apply_symm_apply]

/-- Including the globular double presentation of `D.HorizontalBicategory` into an
empty-vertical `D` and projecting back is the identity strict double functor. -/
@[simp]
theorem ofGlobularDouble_comp_toGlobularDouble :
    D.ofGlobularDouble.comp D.toGlobularDouble =
      StrictDoubleFunctor.id (GlobularDouble.doubleCategory D.HorizontalBicategory) := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b l
    cases l with
    | nil => rfl
    | cons _ f => exact f.elim
  · intro a b c d p q l r α
    cases l <;> cases r <;> try contradiction
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    apply heq_of_eq
    apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
    dsimp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
    -- Unfold the empty-path boundary maps across `ofGlobularDouble` and `toGlobularDouble`.
    erw [ofGlobularDouble_map, toGlobularDouble_map, Equiv.apply_symm_apply]
    rfl

/-- Every empty-vertical strict double category is strictly double isomorphic to the globular
double presentation of its horizontal strict bicategory. -/
@[expose]
noncomputable def globularDoubleIso :
    StrictDoubleIso D (GlobularDouble.doubleCategory D.HorizontalBicategory) where
  hom := D.toGlobularDouble
  inv := D.ofGlobularDouble
  hom_inv_id := D.toGlobularDouble_comp_ofGlobularDouble
  inv_hom_id := D.ofGlobularDouble_comp_toGlobularDouble

@[simp]
theorem globularDoubleIso_hom : D.globularDoubleIso.hom = D.toGlobularDouble := (rfl)

@[simp]
theorem globularDoubleIso_inv : D.globularDoubleIso.inv = D.ofGlobularDouble := (rfl)

/-- Evaluating the horizontal bicategory after `toGlobularDouble` recovers
`GlobularDouble.inclusion` on `D.HorizontalBicategory`. -/
@[simp]
theorem toGlobularDouble_mapHorizontalBicategory :
    D.toGlobularDouble.mapHorizontalBicategory =
      GlobularDouble.inclusion D.HorizontalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b p q α
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    apply heq_of_eq
    apply HorizontalGlobular.hom_ext
    apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
    -- Unfold the empty-path boundary maps of `toGlobularDouble`.
    erw [StrictDoubleFunctor.mapHorizontalBicategory_map₂_cell, toGlobularDouble_map,
      Cell.cast_rfl, Equiv.apply_symm_apply]

end StrictDoubleCategory

namespace StrictDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  [∀ a b : O₁, IsEmpty (@Quiver.Hom O₁ V₁ a b)]
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ (pathCategory O₁ V₁)}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  [∀ a b : O₂, IsEmpty (@Quiver.Hom O₂ V₂ a b)]
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ (pathCategory O₂ V₂)}

/-- The projection `toGlobularDouble` is natural in strict double functors between
empty-vertical strict double categories. -/
theorem toGlobularDouble_naturality (F : StrictDoubleFunctor D₁ D₂) :
    F.comp D₂.toGlobularDouble =
      D₁.toGlobularDouble.comp F.mapHorizontalBicategory.globularDoubleFunctor := by
  calc F.comp D₂.toGlobularDouble
      = ((StrictDoubleFunctor.id D₁).comp F).comp D₂.toGlobularDouble := rfl
    _ = ((D₁.toGlobularDouble.comp D₁.ofGlobularDouble).comp F).comp D₂.toGlobularDouble := by
        rw [D₁.toGlobularDouble_comp_ofGlobularDouble]
    _ = D₁.toGlobularDouble.comp ((D₁.ofGlobularDouble.comp F).comp D₂.toGlobularDouble) := by
        simp only [comp_assoc]
    _ = D₁.toGlobularDouble.comp
          ((F.mapHorizontalBicategory.globularDoubleFunctor.comp D₂.ofGlobularDouble).comp
            D₂.toGlobularDouble) := by
        rw [F.ofGlobularDouble_naturality]
    _ = D₁.toGlobularDouble.comp
          (F.mapHorizontalBicategory.globularDoubleFunctor.comp
            (D₂.ofGlobularDouble.comp D₂.toGlobularDouble)) := by
        simp only [comp_assoc]
    _ = D₁.toGlobularDouble.comp F.mapHorizontalBicategory.globularDoubleFunctor := by
        rw [D₂.ofGlobularDouble_comp_toGlobularDouble, comp_id]

end StrictDoubleFunctor

namespace StrictDoubleCategory

namespace GlobularDouble

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- For the globular double presentation of a strict bicategory `B`, `toGlobularDouble`
agrees with the double functor induced by `inclusion B`. -/
@[simp]
theorem toGlobularDouble_doubleCategory :
    (doubleCategory B).toGlobularDouble = (inclusion B).globularDoubleFunctor := by
  calc (doubleCategory B).toGlobularDouble
      = (StrictDoubleFunctor.id (doubleCategory B)).comp (doubleCategory B).toGlobularDouble := rfl
    _ = ((inclusion B).globularDoubleFunctor.comp (doubleCategory B).ofGlobularDouble).comp
          (doubleCategory B).toGlobularDouble := by
        rw [inclusion_globularDoubleFunctor_comp_ofGlobularDouble]
    _ = (inclusion B).globularDoubleFunctor.comp
          ((doubleCategory B).ofGlobularDouble.comp (doubleCategory B).toGlobularDouble) :=
        StrictDoubleFunctor.comp_assoc _ _ _
    _ = (inclusion B).globularDoubleFunctor := by
        rw [ofGlobularDouble_comp_toGlobularDouble, StrictDoubleFunctor.comp_id]

end GlobularDouble

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  [∀ a b : O₁, IsEmpty (@Quiver.Hom O₁ V₁ a b)]
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ (pathCategory O₁ V₁)}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- Strict double functors out of an empty-vertical strict double category `D₁` into any
strict double category `D₂` correspond bijectively to strict 2-functors from
`D₁.HorizontalBicategory` to `D₂.HorizontalBicategory`. -/
noncomputable def emptyVerticalFunctorEquiv :
    StrictDoubleFunctor D₁ D₂ ≃
      StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory where
  toFun F := F.mapHorizontalBicategory
  invFun G := (D₁.toGlobularDouble.comp G.globularDoubleFunctor).comp D₂.ofGlobularDouble
  left_inv F := by
    dsimp only
    rw [StrictDoubleFunctor.comp_assoc, F.ofGlobularDouble_naturality,
      ← StrictDoubleFunctor.comp_assoc, D₁.toGlobularDouble_comp_ofGlobularDouble,
      StrictDoubleFunctor.id_comp]
  right_inv G := by
    dsimp only
    rw [StrictDoubleFunctor.comp_mapHorizontalBicategory,
      StrictDoubleFunctor.comp_mapHorizontalBicategory,
      D₁.toGlobularDouble_mapHorizontalBicategory, D₂.ofGlobularDouble_mapHorizontalBicategory,
      StrictPseudofunctor.comp_assoc, G.globularDoubleFunctor_evaluation_naturality,
      ← StrictPseudofunctor.comp_assoc, GlobularDouble.inclusion_comp_evaluation,
      StrictPseudofunctor.id_comp]

@[simp]
theorem emptyVerticalFunctorEquiv_apply (F : StrictDoubleFunctor D₁ D₂) :
    emptyVerticalFunctorEquiv F = F.mapHorizontalBicategory := (rfl)

/-- Explicit formula for the inverse of `emptyVerticalFunctorEquiv`. Kept non-`simp` so the
identity and composition `simp` rules remain in normal form. -/
theorem emptyVerticalFunctorEquiv_symm_apply
    (G : StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory) :
    emptyVerticalFunctorEquiv.symm G =
      (D₁.toGlobularDouble.comp G.globularDoubleFunctor).comp D₂.ofGlobularDouble := (rfl)

@[simp]
theorem emptyVerticalFunctorEquiv_symm_id :
    emptyVerticalFunctorEquiv.symm (StrictPseudofunctor.id D₁.HorizontalBicategory) =
      StrictDoubleFunctor.id D₁ := by
  rw [← StrictDoubleFunctor.id_mapHorizontalBicategory]
  exact emptyVerticalFunctorEquiv.left_inv (StrictDoubleFunctor.id D₁)

@[simp]
theorem emptyVerticalFunctorEquiv_symm_comp
    {O₂' : Type u₂} {H₂' : Category.{h₂} O₂'} {V₂' : Quiver.{v₂} O₂'}
    [∀ a b : O₂', IsEmpty (@Quiver.Hom O₂' V₂' a b)]
    {D₂' : StrictDoubleCategory.{s₂} O₂' H₂' (pathCategory O₂' V₂')}
    {O₃ : Type u₃} {H₃ : Category.{h₃} O₃} {V₃ : Category.{v₃} O₃}
    {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}
    (G₁ : StrictPseudofunctor D₁.HorizontalBicategory D₂'.HorizontalBicategory)
    (G₂ : StrictPseudofunctor D₂'.HorizontalBicategory D₃.HorizontalBicategory) :
    emptyVerticalFunctorEquiv.symm (G₁.comp G₂) =
      (emptyVerticalFunctorEquiv.symm G₁).comp (emptyVerticalFunctorEquiv.symm G₂) := by
  apply emptyVerticalFunctorEquiv.injective
  rw [Equiv.apply_symm_apply, emptyVerticalFunctorEquiv_apply,
    StrictDoubleFunctor.comp_mapHorizontalBicategory, ← emptyVerticalFunctorEquiv_apply,
    ← emptyVerticalFunctorEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end StrictDoubleCategory

end EmptyVertical

end TauCeti
