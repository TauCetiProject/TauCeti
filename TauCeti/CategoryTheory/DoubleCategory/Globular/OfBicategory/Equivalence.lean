/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.OfBicategory.Comparison

/-!
# Equivalence between discrete-vertical double categories and strict 2-categories

For any strict double category `D`, the globular double presentation of its horizontal
strict bicategory embeds into `D` via `TauCeti.StrictDoubleCategory.ofGlobularDouble`,
naturally in strict double functors. This exhibits `GlobularDouble.doubleCategory` as a
fully faithful left adjoint to the horizontal strict 2-category construction
`StrictDoubleCategory.HorizontalBicategory`, with counit `ofGlobularDouble`: strict double
functors from `GlobularDouble.doubleCategory B` to `D` correspond bijectively to strict
2-functors from `B` to `D.HorizontalBicategory`, naturally in both arguments. In particular,
`StrictPseudofunctor.globularDoubleFunctor` is a bijection on strict 2-functors.

When the vertical category of `D` is discrete (`CategoryTheory.IsDiscrete O`), `D` has no
nontrivial vertical morphisms, so `TauCeti.StrictDoubleCategory.toGlobularDouble` provides a
strict two-sided inverse to `ofGlobularDouble`, yielding a strict double isomorphism
`TauCeti.StrictDoubleCategory.globularDoubleIso` between `D` and
`GlobularDouble.doubleCategory D.HorizontalBicategory`. This applies both to empty-vertical
path categories (such as implicit 2-categories) and to `StrictDoubleCategory.terminal`.
Consequently, strict double functors out of a discrete-vertical strict double category `D₁`
into any strict double category `D₂` correspond bijectively to strict 2-functors from
`D₁.HorizontalBicategory` to `D₂.HorizontalBicategory`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1 and 3.1.
* T. M. Fiore, S. Paoli, and D. A. Pronk, *Model structures on the category of small double
  categories*, Algebraic & Geometric Topology **8** (2008), 1855–1959; Proposition 2.5.
-/

public section

universe s s₁ s₂ s₃ u u₁ u₂ u₃ h h₁ h₂ h₃ v v₁ v₂ v₃ w w' w'' v' v'' u' u''

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
open scoped Bicategory

section Adjunction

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
          rw [ofGlobularDouble_doubleCategory, ← StrictPseudofunctor.comp_globularDoubleFunctor,
            inclusion_comp_evaluation, StrictPseudofunctor.id_globularDoubleFunctor,
            StrictDoubleFunctor.id_comp]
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
          rw [D.ofGlobularDouble_mapHorizontalBicategory, inclusion_comp_evaluation,
            StrictPseudofunctor.comp_id]

@[simp]
theorem functorEquiv_apply (F : StrictDoubleFunctor (doubleCategory B) D) :
    functorEquiv F = (inclusion B).comp F.mapHorizontalBicategory := (rfl)

@[simp]
theorem functorEquiv_symm_apply (G : StrictPseudofunctor B D.HorizontalBicategory) :
    functorEquiv.symm G = G.globularDoubleFunctor.comp D.ofGlobularDouble := (rfl)

@[simp↓]
theorem functorEquiv_symm_apply_apply (F : StrictDoubleFunctor (doubleCategory B) D) :
    functorEquiv.symm (functorEquiv F) = F :=
  functorEquiv.symm_apply_apply F

@[simp↓]
theorem functorEquiv_apply_symm_apply (G : StrictPseudofunctor B D.HorizontalBicategory) :
    functorEquiv (functorEquiv.symm G) = G :=
  functorEquiv.apply_symm_apply G

/-- `functorEquiv` is natural under precomposition by a strict 2-functor. -/
theorem functorEquiv_comp_left {B' : Type u''} [Bicategory.{w', v''} B'] [Bicategory.Strict B']
    (K : StrictPseudofunctor B' B) (F : StrictDoubleFunctor (doubleCategory B) D) :
    functorEquiv (K.globularDoubleFunctor.comp F) = K.comp (functorEquiv F) := by
  simp only [functorEquiv_apply, StrictDoubleFunctor.comp_mapHorizontalBicategory,
    ← StrictPseudofunctor.comp_assoc]
  rw [K.globularDoubleFunctor_inclusion_naturality]

/-- The inverse of `functorEquiv` is natural under precomposition by a strict 2-functor. -/
theorem functorEquiv_symm_comp_left {B' : Type u''} [Bicategory.{w', v''} B']
    [Bicategory.Strict B'] (K : StrictPseudofunctor B' B)
    (G : StrictPseudofunctor B D.HorizontalBicategory) :
    functorEquiv.symm (K.comp G) = K.globularDoubleFunctor.comp (functorEquiv.symm G) := by
  simp only [functorEquiv_symm_apply, StrictPseudofunctor.comp_globularDoubleFunctor,
    StrictDoubleFunctor.comp_assoc]

/-- `functorEquiv` is natural under postcomposition by a strict double functor. -/
theorem functorEquiv_comp_right {O' : Type u''} {H' : Category.{h₁} O'} {V' : Category.{v''} O'}
    {D' : StrictDoubleCategory.{s₁} O' H' V'}
    (F : StrictDoubleFunctor (doubleCategory B) D) (L : StrictDoubleFunctor D D') :
    functorEquiv (F.comp L) = (functorEquiv F).comp L.mapHorizontalBicategory := by
  simp only [functorEquiv_apply, StrictDoubleFunctor.comp_mapHorizontalBicategory,
    ← StrictPseudofunctor.comp_assoc]

/-- The inverse of `functorEquiv` is natural under postcomposition by a strict double
functor. -/
theorem functorEquiv_symm_comp_right {O' : Type u''} {H' : Category.{h₁} O'}
    {V' : Category.{v''} O'} {D' : StrictDoubleCategory.{s₁} O' H' V'}
    (G : StrictPseudofunctor B D.HorizontalBicategory) (L : StrictDoubleFunctor D D') :
    functorEquiv.symm (G.comp L.mapHorizontalBicategory) = (functorEquiv.symm G).comp L := by
  simp only [functorEquiv_symm_apply, StrictPseudofunctor.comp_globularDoubleFunctor,
    StrictDoubleFunctor.comp_assoc]
  rw [L.ofGlobularDouble_naturality]

variable {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]

/-- Passing to globular double presentations is a bijection between strict 2-functors
`StrictPseudofunctor B C` and strict double functors `doubleCategory B → doubleCategory C`. -/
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

/-- Applying the inverse of `strictPseudofunctorEquiv` to `F.globularDoubleFunctor` recovers
`F`, simplifying `strictPseudofunctorEquiv.symm (strictPseudofunctorEquiv F)` after the
forward application expands. -/
@[simp]
theorem strictPseudofunctorEquiv_symm_globularDoubleFunctor (F : StrictPseudofunctor B C) :
    strictPseudofunctorEquiv.symm F.globularDoubleFunctor = F :=
  strictPseudofunctorEquiv.left_inv F

@[simp]
theorem strictPseudofunctorEquiv_symm_id :
    strictPseudofunctorEquiv.symm (StrictDoubleFunctor.id (doubleCategory B)) =
      StrictPseudofunctor.id B := by
  rw [← StrictPseudofunctor.id_globularDoubleFunctor]
  exact strictPseudofunctorEquiv_symm_globularDoubleFunctor (StrictPseudofunctor.id B)

@[simp]
theorem strictPseudofunctorEquiv_symm_comp {E : Type u''} [Bicategory.{w'', v''} E]
    [Bicategory.Strict E] (F : StrictDoubleFunctor (doubleCategory B) (doubleCategory C))
    (G : StrictDoubleFunctor (doubleCategory C) (doubleCategory E)) :
    strictPseudofunctorEquiv.symm (F.comp G) =
      (strictPseudofunctorEquiv.symm F).comp (strictPseudofunctorEquiv.symm G) := by
  apply strictPseudofunctorEquiv.injective
  rw [Equiv.apply_symm_apply, strictPseudofunctorEquiv_apply,
    StrictPseudofunctor.comp_globularDoubleFunctor]
  exact (congrArg₂ StrictDoubleFunctor.comp
    (strictPseudofunctorEquiv.apply_symm_apply F)
    (strictPseudofunctorEquiv.apply_symm_apply G)).symm

end StrictDoubleCategory.GlobularDouble

end Adjunction

section DiscreteVertical

namespace StrictDoubleCategory

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  [@CategoryTheory.IsDiscrete O V] (D : StrictDoubleCategory.{s} O H V)

omit [CategoryTheory.IsDiscrete O] in
private theorem toGlobularDouble_hId_aux (a : O) :
    ((GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk (edgeId H a)) (HorizontalGlobular.mk (edgeId H a))).symm
        ⟨D.hId (edgeId V a)⟩) =
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).hId
        (@Quiver.Path.nil D.HorizontalBicategory
          (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩)).cast
          rfl rfl rfl rfl := by
  apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
  apply HorizontalGlobular.hom_ext
  erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_hId]
  simp only [eqToHom_refl, Category.comp_id, Equiv.apply_symm_apply]
  exact D.hId_id a

omit [CategoryTheory.IsDiscrete O] in
private theorem toGlobularDouble_vId_aux {a b : O} (p : Edge H a b) :
    ((GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk p)).symm ⟨D.vId p⟩) =
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).vId
        (HorizontalGlobular.mk p)).cast rfl rfl rfl rfl := by
  apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
  apply HorizontalGlobular.hom_ext
  erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_vId]
  simp only [eqToHom_refl, Category.comp_id, Equiv.apply_symm_apply]
  rfl

omit [CategoryTheory.IsDiscrete O] in
private theorem toGlobularDouble_hComp_aux {a b c : O}
    {p r : Edge H a b} {q t : Edge H b c}
    (α : D.Cell p r (edgeId V a) (edgeId V b))
    (β : D.Cell q t (edgeId V b) (edgeId V c)) :
    ((GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk (edgeComp H p q)) (HorizontalGlobular.mk (edgeComp H r t))).symm
        ⟨D.hComp α β⟩) =
      ((GlobularDouble.doubleCategory D.HorizontalBicategory).hComp
        ((GlobularDouble.cellEquiv D.HorizontalBicategory
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk r)).symm ⟨α⟩)
        ((GlobularDouble.cellEquiv D.HorizontalBicategory
          (HorizontalGlobular.mk q) (HorizontalGlobular.mk t)).symm ⟨β⟩)).cast
        rfl rfl rfl rfl := by
  apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
  apply HorizontalGlobular.hom_ext
  erw [GlobularDouble.cellEquiv_cast, GlobularDouble.cellEquiv_hComp]
  simp [HorizontalBicategory.hComp_cell]

omit [CategoryTheory.IsDiscrete O] in
private theorem toGlobularDouble_vComp_heq {a b : O} {p q r : Edge H a b}
    (α : D.Cell p q (edgeId V a) (edgeId V b))
    (β : D.Cell q r (edgeId V a) (edgeId V b))
    {l₀ : Edge (pathCategory D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory)) ⟨a⟩ ⟨a⟩}
    {r₀ : Edge (pathCategory D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory)) ⟨b⟩ ⟨b⟩}
    (hl₀ : l₀ = @Quiver.Path.nil D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩)
    (hr₀ : r₀ = @Quiver.Path.nil D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨b⟩)
    (α' : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q) l₀ r₀)
    (β' : (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell
      (HorizontalGlobular.mk q) (HorizontalGlobular.mk r) l₀ r₀)
    (hα : α' ≍ (GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩)
    (hβ : β' ≍ (GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk q) (HorizontalGlobular.mk r)).symm ⟨β⟩) :
    (GlobularDouble.doubleCategory D.HorizontalBicategory).vComp α' β' ≍
      (GlobularDouble.doubleCategory D.HorizontalBicategory).vComp
        ((GlobularDouble.cellEquiv D.HorizontalBicategory
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩)
        ((GlobularDouble.cellEquiv D.HorizontalBicategory
          (HorizontalGlobular.mk q) (HorizontalGlobular.mk r)).symm ⟨β⟩) := by
  subst hl₀ hr₀
  rw [eq_of_heq hα, eq_of_heq hβ]

omit [CategoryTheory.IsDiscrete O] in
private theorem toGlobularDouble_vComp_aux {a b : O} {p q r : Edge H a b}
    (α : D.Cell p q (edgeId V a) (edgeId V b))
    (β : D.Cell q r (edgeId V a) (edgeId V b))
    {l₁ : Edge V a a} {r₁ : Edge V b b} (hl : l₁ = edgeId V a) (hr : r₁ = edgeId V b)
    (vMap : ∀ {x y : O}, Edge V x y →
      Edge (pathCategory D.HorizontalBicategory (GlobularDouble.emptyQuiver D.HorizontalBicategory))
        ⟨x⟩ ⟨y⟩)
    (map : ∀ {x y z w : O} {p' : Edge H x y} {q' : Edge H z w}
      {l' : Edge V x z} {r' : Edge V y w},
      D.Cell p' q' l' r' →
        (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell
          (HorizontalGlobular.mk p') (HorizontalGlobular.mk q') (vMap l') (vMap r'))
    (hv_id : ∀ x : O, vMap (edgeId V x) = @Quiver.Path.nil D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨x⟩)
    (hm_id : ∀ {x y : O} {p' q' : Edge H x y} (δ : D.Cell p' q' (edgeId V x) (edgeId V y)),
      map δ ≍ (GlobularDouble.cellEquiv D.HorizontalBicategory
        (HorizontalGlobular.mk p') (HorizontalGlobular.mk q')).symm ⟨δ⟩)
    (γ : D.Cell p r l₁ r₁)
    (hγ : γ.cast rfl rfl hl hr = (D.vComp α β).cast rfl rfl
      (Category.id_comp (self := V) (edgeId V a))
      (Category.id_comp (self := V) (edgeId V b))) :
    map γ = ((GlobularDouble.doubleCategory D.HorizontalBicategory).vComp
      (map α) (map β)).cast rfl rfl
      (@Subsingleton.elim _ (Quiver.subsingleton_path_of_isEmpty _ _ _) _ _)
      (@Subsingleton.elim _ (Quiver.subsingleton_path_of_isEmpty _ _ _) _ _) := by
  subst hl hr
  rw [Cell.cast_rfl] at hγ
  subst hγ
  apply eq_of_heq
  refine (hm_id _).trans (.trans ?_ (Cell.cast_heq _ _ _ _ _).symm)
  refine .trans (heq_of_eq ?_)
    (toGlobularDouble_vComp_heq D α β (hv_id a) (hv_id b) _ _ (hm_id α) (hm_id β)).symm
  apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
  apply HorizontalGlobular.hom_ext
  erw [Equiv.apply_symm_apply, GlobularDouble.cellEquiv_vComp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, HorizontalGlobular.comp_cell]

/-- Project a discrete-vertical strict double category into the globular double presentation
of its horizontal bicategory. Because all vertical morphisms reduce to identities, every cell
is horizontal globular. -/
@[expose]
noncomputable def toGlobularDouble :
    StrictDoubleFunctor D (GlobularDouble.doubleCategory D.HorizontalBicategory) :=
  let vM {a b : O} (l : Edge V a b) :
      Edge (pathCategory D.HorizontalBicategory (GlobularDouble.emptyQuiver D.HorizontalBicategory))
        ⟨a⟩ ⟨b⟩ := by
    induction l using @IsDiscrete.homRec _ V _ with | id a =>
    exact @Quiver.Path.nil D.HorizontalBicategory
      (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩
  let m {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
      (α : D.Cell p q l r) :
      (GlobularDouble.doubleCategory D.HorizontalBicategory).Cell ⟨p⟩ ⟨q⟩ (vM l) (vM r) := by
    induction l using @IsDiscrete.homRec _ V _ with | id a =>
    induction r using @IsDiscrete.homRec _ V _ with | id b =>
    exact (GlobularDouble.cellEquiv D.HorizontalBicategory
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩
  { obj a := ⟨a⟩
    hMap p := ⟨p⟩
    hMap_id _ := rfl
    hMap_comp _ _ := rfl
    vMap := vM
    vMap_id _ := rfl
    vMap_comp _ _ := @Subsingleton.elim _ (Quiver.subsingleton_path_of_isEmpty _ _ _) _ _
    map := m
    map_hId {a _} l := by
      induction l using @IsDiscrete.homRec _ V _ with | id a =>
      exact toGlobularDouble_hId_aux D a
    map_vId p := by exact toGlobularDouble_vId_aux D p
    map_hComp {_ _ _ _ _ _ p q r t l m' n} α β := by
      induction l using @IsDiscrete.homRec _ V _ with | id _ =>
      induction m' using @IsDiscrete.homRec _ V _ with | id _ =>
      induction n using @IsDiscrete.homRec _ V _ with | id _ =>
      exact toGlobularDouble_hComp_aux D α β
    map_vComp {_ _ _ _ _ _ p q r l m' n t} α β := by
      induction l using @IsDiscrete.homRec _ V _ with | id _ =>
      induction m' using @IsDiscrete.homRec _ V _ with | id _ =>
      induction n using @IsDiscrete.homRec _ V _ with | id a =>
      induction t using @IsDiscrete.homRec _ V _ with | id b =>
      exact toGlobularDouble_vComp_aux D α β
        (Category.id_comp (self := V) (edgeId V a))
        (Category.id_comp (self := V) (edgeId V b))
        vM m (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (D.vComp α β) rfl }

variable {D}

@[simp]
theorem toGlobularDouble_obj (a : O) : D.toGlobularDouble.obj a = ⟨a⟩ := (rfl)

@[simp]
theorem toGlobularDouble_hMap {a b : O} (p : Edge H a b) :
    D.toGlobularDouble.hMap p = ⟨p⟩ := (rfl)

/-- Explicit formula for `toGlobularDouble.vMap` on identity vertical edges. Kept non-`simp`
because `StrictDoubleFunctor.vMap_id` and `Quiver.pathCategory_id` already simplify it. -/
theorem toGlobularDouble_vMap_id (a : O) :
    D.toGlobularDouble.vMap (edgeId V a) =
      @Quiver.Path.nil D.HorizontalBicategory
        (GlobularDouble.emptyQuiver D.HorizontalBicategory) ⟨a⟩ := (rfl)

@[simp]
theorem toGlobularDouble_map {a b : O} {p q : Edge H a b}
    (α : D.Cell p q (edgeId V a) (edgeId V b)) :
    D.toGlobularDouble.map α =
      (GlobularDouble.cellEquiv D.HorizontalBicategory
        (HorizontalGlobular.mk p) (HorizontalGlobular.mk q)).symm ⟨α⟩ := (rfl)

variable (D)

/-- Projecting a discrete-vertical strict double category to its globular double presentation
and including back is the identity strict double functor. -/
@[simp]
theorem toGlobularDouble_comp_ofGlobularDouble :
    D.toGlobularDouble.comp D.ofGlobularDouble = StrictDoubleFunctor.id D := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b _
    exact heq_of_eq (Subsingleton.elim _ _)
  · intro a b c d p q l r α
    induction l using @IsDiscrete.homRec _ V _ with | id _ =>
    induction r using @IsDiscrete.homRec _ V _ with | id _ =>
    apply heq_of_eq
    dsimp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
    -- Unfold the identity-boundary maps of `toGlobularDouble`.
    erw [toGlobularDouble_map, ofGlobularDouble_map, Equiv.apply_symm_apply]

/-- Including the globular double presentation of `D.HorizontalBicategory` into a
discrete-vertical `D` and projecting back is the identity strict double functor. -/
@[simp]
theorem ofGlobularDouble_comp_toGlobularDouble :
    D.ofGlobularDouble.comp D.toGlobularDouble =
      StrictDoubleFunctor.id (GlobularDouble.doubleCategory D.HorizontalBicategory) := by
  apply StrictDoubleFunctor.hext
  · intro a; rfl
  · intro a b p; rfl
  · intro a b _
    exact heq_of_eq (@Subsingleton.elim _ (Quiver.subsingleton_path_of_isEmpty _ _ _) _ _)
  · intro a b c d p q l r α
    induction l using @IsDiscrete.homRec _
        (pathCategory D.HorizontalBicategory (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    induction r using @IsDiscrete.homRec _
        (pathCategory D.HorizontalBicategory (GlobularDouble.emptyQuiver _)) _ with | id _ =>
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    apply heq_of_eq
    apply (GlobularDouble.cellEquiv D.HorizontalBicategory _ _).injective
    dsimp only [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map]
    -- Unfold the identity-boundary maps across `ofGlobularDouble` and `toGlobularDouble`.
    erw [ofGlobularDouble_map, toGlobularDouble_map, Equiv.apply_symm_apply]
    rfl

/-- Every discrete-vertical strict double category is strictly double isomorphic to the
globular double presentation of its horizontal strict bicategory. -/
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
  have h := congrArg StrictDoubleFunctor.mapHorizontalBicategory
    D.toGlobularDouble_comp_ofGlobularDouble
  rw [StrictDoubleFunctor.comp_mapHorizontalBicategory,
    StrictDoubleFunctor.id_mapHorizontalBicategory,
    D.ofGlobularDouble_mapHorizontalBicategory] at h
  have h' := congrArg (·.comp (GlobularDouble.inclusion D.HorizontalBicategory)) h
  simpa only [StrictPseudofunctor.comp_assoc, GlobularDouble.evaluation_comp_inclusion,
    StrictPseudofunctor.comp_id, StrictPseudofunctor.id_comp] using h'

end StrictDoubleCategory

namespace StrictDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  [@CategoryTheory.IsDiscrete O₁ V₁] {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  [@CategoryTheory.IsDiscrete O₂ V₂] {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- The projection `toGlobularDouble` is natural in strict double functors between
discrete-vertical strict double categories. -/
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
    _ = (((inclusion B).globularDoubleFunctor.comp (doubleCategory B).ofGlobularDouble)).comp
          (doubleCategory B).toGlobularDouble := by
        rw [ofGlobularDouble_doubleCategory, ← StrictPseudofunctor.comp_globularDoubleFunctor,
          inclusion_comp_evaluation, StrictPseudofunctor.id_globularDoubleFunctor]
    _ = (inclusion B).globularDoubleFunctor.comp
          ((doubleCategory B).ofGlobularDouble.comp (doubleCategory B).toGlobularDouble) :=
        StrictDoubleFunctor.comp_assoc _ _ _
    _ = (inclusion B).globularDoubleFunctor := by
        rw [ofGlobularDouble_comp_toGlobularDouble, StrictDoubleFunctor.comp_id]

end GlobularDouble

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  [@CategoryTheory.IsDiscrete O₁ V₁] {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

/-- Strict double functors out of a discrete-vertical strict double category `D₁` into any
strict double category `D₂` correspond bijectively to strict 2-functors from
`D₁.HorizontalBicategory` to `D₂.HorizontalBicategory`. -/
noncomputable def discreteVerticalFunctorEquiv :
    StrictDoubleFunctor D₁ D₂ ≃
      StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory where
  toFun F := F.mapHorizontalBicategory
  invFun G := (D₁.toGlobularDouble.comp G.globularDoubleFunctor).comp D₂.ofGlobularDouble
  left_inv F := by
    dsimp only
    have h : F.mapHorizontalBicategory =
        GlobularDouble.functorEquiv (D₁.ofGlobularDouble.comp F) := by
      rw [GlobularDouble.functorEquiv_apply, StrictDoubleFunctor.comp_mapHorizontalBicategory,
        D₁.ofGlobularDouble_mapHorizontalBicategory, ← StrictPseudofunctor.comp_assoc,
        GlobularDouble.inclusion_comp_evaluation, StrictPseudofunctor.id_comp]
    rw [StrictDoubleFunctor.comp_assoc, h, ← GlobularDouble.functorEquiv_symm_apply,
      GlobularDouble.functorEquiv.symm_apply_apply (D₁.ofGlobularDouble.comp F),
      ← StrictDoubleFunctor.comp_assoc, D₁.toGlobularDouble_comp_ofGlobularDouble,
      StrictDoubleFunctor.id_comp]
  right_inv G := by
    dsimp only
    rw [StrictDoubleFunctor.comp_assoc, StrictDoubleFunctor.comp_mapHorizontalBicategory,
      D₁.toGlobularDouble_mapHorizontalBicategory]
    exact GlobularDouble.functorEquiv.right_inv G

@[simp]
theorem discreteVerticalFunctorEquiv_apply (F : StrictDoubleFunctor D₁ D₂) :
    discreteVerticalFunctorEquiv F = F.mapHorizontalBicategory := (rfl)

/-- Explicit formula for the inverse of `discreteVerticalFunctorEquiv`. Kept non-`simp` so the
identity and composition `simp` rules remain in normal form. -/
theorem discreteVerticalFunctorEquiv_symm_apply
    (G : StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory) :
    discreteVerticalFunctorEquiv.symm G =
      (D₁.toGlobularDouble.comp G.globularDoubleFunctor).comp D₂.ofGlobularDouble := (rfl)

/-- Applying the inverse of `discreteVerticalFunctorEquiv` to `F.mapHorizontalBicategory`
recovers `F`, simplifying `discreteVerticalFunctorEquiv.symm (discreteVerticalFunctorEquiv F)`
after the forward application expands. -/
@[simp]
theorem discreteVerticalFunctorEquiv_symm_mapHorizontalBicategory
    (F : StrictDoubleFunctor D₁ D₂) :
    discreteVerticalFunctorEquiv.symm F.mapHorizontalBicategory = F :=
  discreteVerticalFunctorEquiv.left_inv F

@[simp]
theorem discreteVerticalFunctorEquiv_symm_id :
    discreteVerticalFunctorEquiv.symm (StrictPseudofunctor.id D₁.HorizontalBicategory) =
      StrictDoubleFunctor.id D₁ := by
  rw [← StrictDoubleFunctor.id_mapHorizontalBicategory]
  exact discreteVerticalFunctorEquiv_symm_mapHorizontalBicategory (StrictDoubleFunctor.id D₁)

/-- The inverse of `discreteVerticalFunctorEquiv` commutes with postcomposition by any strict
double functor. -/
@[simp]
theorem discreteVerticalFunctorEquiv_symm_comp_right
    {O₃ : Type u₃} {H₃ : Category.{h₃} O₃} {V₃ : Category.{v₃} O₃}
    {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}
    (G : StrictPseudofunctor D₁.HorizontalBicategory D₂.HorizontalBicategory)
    (L : StrictDoubleFunctor D₂ D₃) :
    discreteVerticalFunctorEquiv.symm (G.comp L.mapHorizontalBicategory) =
      (discreteVerticalFunctorEquiv.symm G).comp L := by
  apply discreteVerticalFunctorEquiv.injective
  rw [Equiv.apply_symm_apply, discreteVerticalFunctorEquiv_apply,
    StrictDoubleFunctor.comp_mapHorizontalBicategory]
  exact (congrArg (·.comp L.mapHorizontalBicategory)
    (discreteVerticalFunctorEquiv.apply_symm_apply G)).symm

@[simp]
theorem discreteVerticalFunctorEquiv_symm_comp
    {O₂' : Type u₂} {H₂' : Category.{h₂} O₂'} {V₂' : Category.{v₂} O₂'}
    [@CategoryTheory.IsDiscrete O₂' V₂'] {D₂' : StrictDoubleCategory.{s₂} O₂' H₂' V₂'}
    {O₃ : Type u₃} {H₃ : Category.{h₃} O₃} {V₃ : Category.{v₃} O₃}
    {D₃ : StrictDoubleCategory.{s₃} O₃ H₃ V₃}
    (G₁ : StrictPseudofunctor D₁.HorizontalBicategory D₂'.HorizontalBicategory)
    (G₂ : StrictPseudofunctor D₂'.HorizontalBicategory D₃.HorizontalBicategory) :
    discreteVerticalFunctorEquiv.symm (G₁.comp G₂) =
      (discreteVerticalFunctorEquiv.symm G₁).comp (discreteVerticalFunctorEquiv.symm G₂) := by
  have h := discreteVerticalFunctorEquiv_symm_comp_right G₁ (discreteVerticalFunctorEquiv.symm G₂)
  rwa [← discreteVerticalFunctorEquiv_apply, Equiv.apply_symm_apply] at h

end StrictDoubleCategory

end DiscreteVertical

end TauCeti
