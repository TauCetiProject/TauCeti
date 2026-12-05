/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import TauCeti.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Vanishing and relation loci of morphisms on free abelian functors

For a set-valued functor `W : C ⥤ Type w`, an abelian-group-valued functor
`G : C ⥤ AddCommGrpCat.{w}`, and a morphism `φ : W ⋙ AddCommGrpCat.free ⟶ G`, the
*vanishing locus* `TauCeti.vanishingLocus φ` is the subfunctor of `W` consisting of the points
`x ∈ W.obj A` at which `(φ.app A).hom [x] = 0`, defined as the equalizer of the transposes of `φ`
and `0` under the whiskered free–forgetful adjunction `AddCommGrpCat.adj.whiskerRight C`. It is
characterized by the maximality property `S ≤ vanishingLocus φ ↔ ℤ[S.ι] ≫ φ = 0`.

Specializing to `φ = ∑ i ∈ s, c i • ℤ[f i]` for a finite family of morphisms `f : ι → (W ⟶ Y)` and
integer coefficients `c : ι → ℤ` gives the *relation locus* `TauCeti.relationLocus s c f`.

## Main definitions and results

* `TauCeti.vanishingLocus`: the subfunctor of `W` where `(φ.app A).hom [x] = 0`, defined as a
  `CategoryTheory.Subfunctor.equalizer`, with `@[simp]` lemmas `mem_vanishingLocus_iff`,
  `vanishingLocus_zero`, `preimage_vanishingLocus`, `whiskerRight_vanishingLocus_ι_comp`, and
  characterizations `le_vanishingLocus_iff` and `vanishingLocus_eq_top_iff`.
* `TauCeti.relationLocus`: specialization `vanishingLocus (∑ i ∈ s, c i • ℤ[f i])`, with
  `relationLocus_def`, `le_relationLocus_iff`, and `@[simp]` lemmas `mem_relationLocus_iff`,
  `whiskerRight_relationLocus_ι_comp`, `relationLocus_empty`, and `preimage_relationLocus`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
(`New.Variety.relationLocus` and `New.Variety.relationLocus_sum_eq_zero`).
-/

public section

open CategoryTheory

universe w v u u'

namespace TauCeti

variable {C : Type u} [Category.{v} C] {W : C ⥤ Type w}

/-- For a morphism `φ : W ⋙ AddCommGrpCat.free ⟶ G` into an abelian-group-valued functor
`G : C ⥤ AddCommGrpCat.{w}`, the subfunctor of `W` consisting of the points `x ∈ W.obj A` at which
`φ.app A (AddCommGrpCat.freeMk x) = 0`. -/
def vanishingLocus {G : C ⥤ AddCommGrpCat.{w}} (φ : W ⋙ AddCommGrpCat.free ⟶ G) : Subfunctor W :=
  Subfunctor.equalizer
    ((⊤ : Subfunctor W).ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G φ)
    ((⊤ : Subfunctor W).ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G 0)

@[simp]
lemma mem_vanishingLocus_iff {G : C ⥤ AddCommGrpCat.{w}} (φ : W ⋙ AddCommGrpCat.free ⟶ G)
    {A : C} (x : W.obj A) :
    x ∈ (vanishingLocus φ).obj A ↔ φ.app A (AddCommGrpCat.freeMk x) = 0 := by
  rw [vanishingLocus,
    Subfunctor.mem_equalizer_iff _ _ (⟨x, trivial⟩ : (⊤ : Subfunctor W).toFunctor.obj A)]
  simp only [NatTrans.comp_app, types_comp_apply, Subfunctor.ι_app,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
    AddCommGrpCat.adj_whiskerRight_homEquiv_app_apply, NatTrans.app_zero,
    AddCommGrpCat.zero_apply]

/-- A subfunctor `S ≤ W` is contained in `vanishingLocus φ` if and only if
`φ` vanishes after precomposing with `ℤ[S.ι]`. -/
theorem le_vanishingLocus_iff {G : C ⥤ AddCommGrpCat.{w}} (S : Subfunctor W)
    (φ : W ⋙ AddCommGrpCat.free ⟶ G) :
    S ≤ vanishingLocus φ ↔ Functor.whiskerRight S.ι AddCommGrpCat.free ≫ φ = 0 := by
  calc S ≤ vanishingLocus φ
    _ ↔ Subfunctor.range (Subfunctor.homOfLe (le_top : S ≤ ⊤) ≫ (⊤ : Subfunctor W).ι) ≤
        vanishingLocus φ := by rw [Subfunctor.homOfLe_ι, Subfunctor.range_ι]
    _ ↔ Subfunctor.homOfLe (le_top : S ≤ ⊤) ≫
          ((⊤ : Subfunctor W).ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G φ) =
        Subfunctor.homOfLe (le_top : S ≤ ⊤) ≫
          ((⊤ : Subfunctor W).ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G 0) :=
        Subfunctor.range_le_equalizer_iff _ _ _
    _ ↔ S.ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G φ =
        S.ι ≫ (AddCommGrpCat.adj.whiskerRight C).homEquiv W G 0 := by
        simp only [← Category.assoc, Subfunctor.homOfLe_ι]
    _ ↔ Functor.whiskerRight S.ι AddCommGrpCat.free ≫ φ = 0 := by
        simp only [← (AddCommGrpCat.adj.whiskerRight C).homEquiv_naturality_left,
          ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _).injective.eq_iff,
          Limits.comp_zero, Functor.whiskeringRight_obj_map]

/-- The morphism `φ` vanishes on `ℤ[vanishingLocus φ]`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_vanishingLocus_ι_comp {G : C ⥤ AddCommGrpCat.{w}}
    (φ : W ⋙ AddCommGrpCat.free ⟶ G) :
    Functor.whiskerRight (vanishingLocus φ).ι AddCommGrpCat.free ≫ φ = 0 :=
  (le_vanishingLocus_iff (vanishingLocus φ) φ).mp le_rfl

/-- `vanishingLocus φ = ⊤` if and only if `φ = 0`. -/
theorem vanishingLocus_eq_top_iff {G : C ⥤ AddCommGrpCat.{w}} (φ : W ⋙ AddCommGrpCat.free ⟶ G) :
    vanishingLocus φ = ⊤ ↔ φ = 0 := by
  rw [vanishingLocus, Subfunctor.equalizer_eq_iff, cancel_epi (⊤ : Subfunctor W).ι,
    ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _).injective.eq_iff]

@[simp]
lemma vanishingLocus_zero {G : C ⥤ AddCommGrpCat.{w}} :
    vanishingLocus (0 : W ⋙ AddCommGrpCat.free ⟶ G) = ⊤ :=
  (vanishingLocus_eq_top_iff 0).mpr rfl

@[simp]
lemma preimage_vanishingLocus {W' : C ⥤ Type w} {G : C ⥤ AddCommGrpCat.{w}}
    (φ : W ⋙ AddCommGrpCat.free ⟶ G) (g : W' ⟶ W) :
    (vanishingLocus φ).preimage g =
      vanishingLocus (Functor.whiskerRight g AddCommGrpCat.free ≫ φ) := by
  ext A x
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_vanishingLocus_iff,
    NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.whiskerRight_free_app_hom_of]

variable {Y : C ⥤ Type w} {ι : Type u'}

/-- For a finite set `s : Finset ι`, integer coefficients `c : ι → ℤ`, and morphisms
`f : ι → (W ⟶ Y)`, the subfunctor of `W` consisting of the points `x ∈ W.obj A` at which
`∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0` in `AddCommGrpCat.free.obj (Y.obj A)`. -/
def relationLocus (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) : Subfunctor W :=
  vanishingLocus (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free)

/-- Definitional restatement of `relationLocus` as a `vanishingLocus`. -/
lemma relationLocus_def (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    relationLocus s c f =
      vanishingLocus (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free) := by
  rfl

/-- A subfunctor `S ≤ W` is contained in `relationLocus s c f` if and only if
`∑ i ∈ s, c i • ℤ[f i]` vanishes after precomposing with `ℤ[S.ι]`. -/
theorem le_relationLocus_iff (S : Subfunctor W) (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    S ≤ relationLocus s c f ↔
      Functor.whiskerRight S.ι AddCommGrpCat.free ≫
        ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 :=
  le_vanishingLocus_iff S _

/-- The linear combination `∑ i ∈ s, c i • ℤ[f i]` vanishes on `ℤ[relationLocus s c f]`. -/
@[simp]
theorem whiskerRight_relationLocus_ι_comp (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 :=
  whiskerRight_vanishingLocus_ι_comp _

/-- The linear combination `∑ i ∈ s, c i • ℤ[f i]` vanishes on `ℤ[relationLocus s c f]`
after postcomposition. -/
@[simp]
theorem whiskerRight_relationLocus_ι_comp_assoc (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    {Z : C ⥤ AddCommGrpCat.{w}} (h : Y ⋙ AddCommGrpCat.free ⟶ Z) :
    Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free ≫
      (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free) ≫ h = 0 := by
  rw [← Category.assoc, whiskerRight_relationLocus_ι_comp, Limits.zero_comp]

@[simp]
lemma mem_relationLocus_iff (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) {A : C} (x : W.obj A) :
    x ∈ (relationLocus s c f).obj A ↔
      ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0 := by
  rw [relationLocus_def, mem_vanishingLocus_iff, NatTrans.app_sum]
  have hsum : (∑ i ∈ s, (c i • Functor.whiskerRight (f i) AddCommGrpCat.free).app A)
      (AddCommGrpCat.freeMk x) =
      ∑ i ∈ s, (c i • Functor.whiskerRight (f i) AddCommGrpCat.free).app A
        (AddCommGrpCat.freeMk x) := by
    have h := congrArg (fun g : _ →+ _ ↦ g (AddCommGrpCat.freeMk x))
      (map_sum AddCommGrpCat.homAddEquiv
        (fun i ↦ (c i • Functor.whiskerRight (f i) AddCommGrpCat.free).app A) s)
    exact
      h.trans (map_sum (AddMonoidHom.eval (AddCommGrpCat.freeMk x)) _ s)
  rw [hsum]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [NatTrans.app_zsmul]
  have hz : (c i • (Functor.whiskerRight (f i) AddCommGrpCat.free).app A)
      (AddCommGrpCat.freeMk x) =
      c i • (Functor.whiskerRight (f i) AddCommGrpCat.free).app A (AddCommGrpCat.freeMk x) := by
    have h := congrArg (fun g : _ →+ _ ↦ g (AddCommGrpCat.freeMk x))
      (AddCommGrpCat.hom_zsmul (c i) ((Functor.whiskerRight (f i) AddCommGrpCat.free).app A))
    exact h.trans (AddMonoidHom.zsmul_apply _ _ _)
  rw [hz, AddCommGrpCat.whiskerRight_free_app_hom_of]

@[simp]
lemma relationLocus_empty (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    relationLocus (∅ : Finset ι) c f = ⊤ := by
  rw [relationLocus_def, Finset.sum_empty, vanishingLocus_zero]

@[simp]
lemma preimage_relationLocus {W' : C ⥤ Type w} (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    (g : W' ⟶ W) :
    (relationLocus s c f).preimage g = relationLocus s c (fun i ↦ g ≫ f i) := by
  rw [relationLocus_def, preimage_vanishingLocus, Preadditive.comp_sum, relationLocus_def]
  simp only [Preadditive.comp_zsmul, ← Functor.whiskerRight_comp]

end TauCeti
