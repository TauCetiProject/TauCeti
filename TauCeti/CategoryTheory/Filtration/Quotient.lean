/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.Decreasing
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Steps and quotients of a filtered object as functors

A filtered object `X` with steps `F_i` has the steps themselves, the quotients `X / F_i` and, for a
decreasing filtration, the graded pieces `gr^p = F^p / F^{p+1}`. This file makes the steps and the
quotients functors of the filtered object and relates them by short exact sequences of functors,
natural in the filtered object:
`0 ⟶ F_i ⟶ X ⟶ X / F_i ⟶ 0` and `0 ⟶ gr^p ⟶ X / F^{p+1} ⟶ X / F^p ⟶ 0`.

## Main definitions

* `CategoryTheory.FilteredObject.stepFunctor`: the step `F_i`, with the natural inclusions
  `CategoryTheory.FilteredObject.stepFunctorι` and `CategoryTheory.FilteredObject.stepFunctorMap`.
* `CategoryTheory.FilteredObject.quotientDiagramFunctor`: the system of all quotients `X / F_i`,
  with the natural projection `CategoryTheory.FilteredObject.quotientDiagramFunctorπ` from `X`.
* `CategoryTheory.FilteredObject.stepShortComplex` and
  `CategoryTheory.FilteredObject.quotientShortComplex`: the two sequences of functors.

## Main results

* `CategoryTheory.FilteredObject.shortExact_stepShortComplex` and
  `CategoryTheory.FilteredObject.shortExact_quotientShortComplex`: they are short exact in an
  abelian category.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.FilteredObject

section Steps

variable (C : Type*) [Category* C] {I : Type*} [Category* I]

/-- The functor sending a filtered object to its step `F_i`. -/
@[expose, simps]
def stepFunctor (i : I) : FilteredObject C I ⥤ C where
  obj F := F.filtration.obj i
  map φ := φ.natTrans.app i

/-- The inclusions `F_i ⟶ X`, as a natural transformation. -/
@[expose, simps]
def stepFunctorι (i : I) : stepFunctor C i ⟶ forget where
  app F := F.stepι i
  naturality _ _ φ := φ.natTrans_app_stepι i

/-- The maps `F_i ⟶ F_j` induced by a morphism `i ⟶ j`, as a natural transformation. -/
@[expose, simps]
def stepFunctorMap {i j : I} (f : i ⟶ j) : stepFunctor C i ⟶ stepFunctor C j where
  app F := F.stepMap f
  naturality _ _ φ := (φ.stepMap_natTrans_app f).symm

variable {C} in
@[reassoc (attr := simp)]
lemma stepFunctorMap_ι {i j : I} (f : i ⟶ j) :
    stepFunctorMap C f ≫ stepFunctorι C j = stepFunctorι C i := by
  ext F
  exact F.stepMap_stepι f

section Cokernel

variable {C} [HasZeroMorphisms C] [HasCokernels C]

/-- Maps of cokernels compose. The hypotheses allow the composites to be given in another form. -/
private lemma cokernel_map_comp {X Y X₁ Y₁ X₂ Y₂ : C} {f : X ⟶ Y} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {a : X ⟶ X₁} {b : Y ⟶ Y₁} {a' : X₁ ⟶ X₂} {b' : Y₁ ⟶ Y₂} {d : X ⟶ X₂} {e : Y ⟶ Y₂}
    (w : a ≫ f₁ = f ≫ b) (w' : a' ≫ f₂ = f₁ ≫ b') (w'' : d ≫ f₂ = f ≫ e) (h : b ≫ b' = e) :
    cokernel.map f f₁ a b w ≫ cokernel.map f₁ f₂ a' b' w' = cokernel.map f f₂ d e w'' := by
  ext
  simp [reassoc_of% h]

/-- For composable `a` and `b`, the maps `coker a ⟶ coker (a ≫ b) ⟶ coker b` compose to zero. -/
private lemma cokernel_map_comp_eq_zero {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {d : X ⟶ Z}
    (h : a ≫ b = d) : cokernel.map a d (𝟙 X) b (by simp [h]) ≫
      cokernel.map d b a (𝟙 Z) (by simp [h]) = 0 := by
  ext
  simp

end Cokernel

variable (I) in
/-- The system of quotients `X / F_i`, as a functor of the filtered object: on objects it is
`CategoryTheory.FilteredObject.quotientDiagram`. -/
@[expose, simps]
def quotientDiagramFunctor [HasZeroMorphisms C] [HasCokernels C] :
    FilteredObject C I ⥤ I ⥤ C where
  obj F := F.quotientDiagram
  map φ :=
    { app i := cokernel.map _ _ (φ.natTrans.app i) φ.hom (φ.natTrans_app_stepι i)
      naturality i j f := (cancel_epi (cokernel.π _)).1 (by simp [quotientDiagram]) }
  map_id F := by
    ext i
    exact cokernel.map_id (F.stepι i) (𝟙 _) (by simp)
  map_comp φ ψ := by
    ext i
    exact (cokernel_map_comp (φ.natTrans_app_stepι i) (ψ.natTrans_app_stepι i)
      ((φ ≫ ψ).natTrans_app_stepι i) rfl).symm

variable (I) in
/-- The projections `X ⟶ X / F_i`, as a natural transformation. At a filtered object it is the
cone `FilteredObject.quotientCone`. -/
@[expose, simps]
def quotientDiagramFunctorπ [HasZeroMorphisms C] [HasCokernels C] :
    forget ⋙ Functor.const I ⟶ quotientDiagramFunctor C I where
  app F := F.quotientCone.π
  naturality _ _ _ := by
    ext i
    exact (cokernel.π_desc _ _ _).symm

end Steps

section Sequence

variable (C : Type*) [Category* C] [Abelian C]

/-- The short complex `gr^p ⟶ X / F^{p+1} ⟶ X / F^p`, natural in the decreasingly filtered object,
whose maps are induced by the inclusion `F^p ⟶ X` and by the identity of `X`. -/
@[expose, simps]
def quotientShortComplex (p : ℤ) : ShortComplex (FilteredObject C ℤᵒᵖ ⥤ C) where
  X₁ := gr p
  X₂ := quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj (op (p + 1))
  X₃ := quotientDiagramFunctor C ℤᵒᵖ ⋙ (evaluation _ C).obj (op p)
  f :=
    { app F := cokernel.map (F.stepMap (homOfLE (Int.le_add_one le_rfl)).op) (F.stepι (op (p + 1)))
        (𝟙 _) (F.stepι (op p)) (by simp)
      naturality F G φ := by
        have h : φ.natTrans.app (op (p + 1)) ≫ G.stepι (op (p + 1)) =
            F.stepMap (homOfLE (Int.le_add_one le_rfl)).op ≫ F.stepι (op p) ≫ φ.hom := by simp
        -- both composites are the map of cokernels given by `F^p ⟶ F.X ⟶ G.X`
        exact (cokernel_map_comp (φ.stepMap_natTrans_app _).symm (by simp) h (by simp)).trans
          (cokernel_map_comp (by simp) (φ.natTrans_app_stepι _) (by simp) rfl).symm }
  g := Functor.whiskerLeft _ ((evaluation _ C).map (homOfLE (Int.le_add_one le_rfl)).op)
  zero := by
    ext F
    exact cokernel_map_comp_eq_zero (F.stepMap_stepι (homOfLE (Int.le_add_one (le_refl p))).op)

variable {C}

/-- `TauCeti.cokernelCompSequence_shortExact`, with the composite replaced by an equal morphism. -/
private lemma shortExact_cokernel_map {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} [Mono b] {d : X ⟶ Z}
    (h : a ≫ b = d) :
    (ShortComplex.mk _ _ (cokernel_map_comp_eq_zero h)).ShortExact := by
  subst h
  exact TauCeti.cokernelCompSequence_shortExact a b

variable (C) in
/-- The short complex `0 ⟶ gr^p ⟶ X / F^{p+1} ⟶ X / F^p ⟶ 0` is short exact. -/
theorem shortExact_quotientShortComplex (p : ℤ) : (quotientShortComplex C p).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun F ↦
    shortExact_cokernel_map (F.stepMap_stepι (homOfLE (Int.le_add_one (le_refl p))).op)

variable (C) in
/-- The short complex `F_i ⟶ X ⟶ X / F_i`, natural in the filtered object. -/
@[expose, simps]
def stepShortComplex {I : Type*} [Category* I] (i : I) :
    ShortComplex (FilteredObject C I ⥤ C) where
  X₁ := stepFunctor C i
  X₂ := forget
  X₃ := quotientDiagramFunctor C I ⋙ (evaluation _ C).obj i
  f := stepFunctorι C i
  g := Functor.whiskerRight (quotientDiagramFunctorπ C I) ((evaluation _ C).obj i)
  zero := by
    ext F
    exact cokernel.condition _

variable (C) in
/-- The short complex `0 ⟶ F_i ⟶ X ⟶ X / F_i ⟶ 0` is short exact. -/
theorem shortExact_stepShortComplex {I : Type*} [Category* I] (i : I) :
    (stepShortComplex C i).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun F ↦
    { exact := ShortComplex.exact_cokernel (F.stepι i)
      mono_f := inferInstanceAs (Mono (F.stepι i))
      epi_g := inferInstanceAs (Epi (cokernel.π (F.stepι i))) }

end Sequence

end CategoryTheory.FilteredObject
