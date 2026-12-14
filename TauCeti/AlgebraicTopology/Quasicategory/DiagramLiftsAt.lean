/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core

/-!
# Families of diagrams with a specified lift at one vertex

Fix a functor `F : X ⟶ Y` and a vertex `k` of a simplicial set `K`.
The space of diagrams `K ⟶ Y` with a specified lift of their value at `k` to `X`
is the pullback of `X.core ⟶ Y.core` along evaluation on the core of `Fun(K, Y)`.
A diagram in `X` determines such data by forgetting the lifts away from `k`.

For the walking arrow, this compares a fully lifted arrow to an arrow whose
source alone has a specified lift. The cores encode natural equivalences of
families, allowing arbitrary arrows within each diagram.

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.7 and 2.2.5.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits
  HomotopicalAlgebra Opposite Simplicial

universe u

namespace SSet

open modelCategoryQuillen

variable {K X Y P : SSet.{u}}

/-- Diagrams in `Y` with a prescribed lift along `F` of their value at `k`, with natural
equivalences between diagrams compatible with the lift. -/
noncomputable def diagramLiftsAt (F : X ⟶ Y) (k : K _⦋0⦌) : SSet.{u} :=
  pullback (core.map F) (core.map (evalAt k Y))

namespace diagramLiftsAt

variable (F : X ⟶ Y) (k : K _⦋0⦌)

/-- The chosen lift of the value at `k`. -/
noncomputable def value : diagramLiftsAt F k ⟶ X.core :=
  pullback.fst (core.map F) (core.map (evalAt k Y))

/-- The diagram in the target. -/
noncomputable def diagram : diagramLiftsAt F k ⟶ ((ihom K).obj Y).core :=
  pullback.snd (core.map F) (core.map (evalAt k Y))

/-- The projections exhibit the space of lifts as a pullback of cores. -/
lemma isPullback : IsPullback (value F k) (diagram F k) (core.map F)
    (core.map (evalAt k Y)) :=
  IsPullback.of_hasPullback _ _

/-- The space of lifts projects by a Kan fibration to the space of lifted values. -/
instance fibration_value [Fibration (core.map (evalAt k Y))] : Fibration (value F k) := by
  have : (fibrations SSet.{u}).IsStableUnderBaseChange := by
    rw [modelCategoryQuillen.fibrations_eq]
    infer_instance
  exact inferInstanceAs (Fibration (pullback.fst (core.map F) (core.map (evalAt k Y))))

instance kanComplex [KanComplex (X.core : SSet)] [Fibration (value F k)] :
    KanComplex (diagramLiftsAt F k) :=
  isFibrant_of_fibration (value F k)

/-- The specified value lies over the evaluation of the diagram. -/
@[reassoc]
lemma condition : value F k ≫ core.map F = diagram F k ≫ core.map (evalAt k Y) :=
  pullback.condition

/-- Forget the lifts of a diagram away from the specified vertex. -/
noncomputable def forget : (((ihom K).obj X).core : SSet) ⟶ diagramLiftsAt F k :=
  pullback.lift (core.map (evalAt k X)) (core.map ((ihom K).map F))
    (by rw [← core.map_comp, ← core.map_comp, ihom_map_evalAt])

@[reassoc (attr := simp)]
lemma forget_value : forget F k ≫ value F k = core.map (evalAt k X) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma forget_diagram : forget F k ≫ diagram F k = core.map ((ihom K).map F) :=
  pullback.lift_snd _ _ _

/-- A family parametrized by `P`: a diagram in `Y` varying by natural equivalences,
a family of lifts in `X` varying by equivalences, and compatibility at `k`. -/
@[ext]
structure Family (P : SSet.{u}) where
  /-- The chosen lift of the evaluation at `k`. -/
  value : P ⟶ X
  /-- The family of diagrams. -/
  diagram : K ⊗ P ⟶ Y
  value_mem : Subcomplex.range value ≤ X.core
  diagram_mem : Subcomplex.range (curry diagram) ≤ ((ihom K).obj Y).core
  compatibility : value ≫ F = lift (const k) (𝟙 P) ≫ diagram

/-- For Kan parameters the equivalence conditions hold automatically. -/
noncomputable def Family.ofKan [KanComplex P] (x : P ⟶ X) (D : K ⊗ P ⟶ Y)
    (h : x ≫ F = lift (const k) (𝟙 P) ≫ D) : Family F k P :=
  ⟨x, D, range_le_core_of_kanComplex _, range_le_core_of_kanComplex _, h⟩

@[simp]
lemma Family.ofKan_value [KanComplex P] (x : P ⟶ X) (D : K ⊗ P ⟶ Y)
    (h : x ≫ F = lift (const k) (𝟙 P) ≫ D) :
    (Family.ofKan F k x D h).value = x := by
  unfold Family.ofKan
  rfl

@[simp]
lemma Family.ofKan_diagram [KanComplex P] (x : P ⟶ X) (D : K ⊗ P ⟶ Y)
    (h : x ≫ F = lift (const k) (𝟙 P) ≫ D) :
    (Family.ofKan F k x D h).diagram = D := by
  unfold Family.ofKan
  rfl

/-- Giving a map into the pullback is equivalent to giving a family, including
the compatibility with the chosen lifts over every simplex of `P`. -/
noncomputable def homEquiv (P : SSet.{u}) : (P ⟶ diagramLiftsAt F k) ≃ Family F k P where
  toFun f :=
    { value := (f ≫ value F k) ≫ X.core.ι
      diagram := uncurry ((f ≫ diagram F k) ≫ ((ihom K).obj Y).core.ι)
      value_mem := by simpa using Subfunctor.range_comp_le (f ≫ value F k) X.core.ι
      diagram_mem := by
        rw [curry_uncurry]
        simpa using Subfunctor.range_comp_le (f ≫ diagram F k) ((ihom K).obj Y).core.ι
      compatibility := by
        rw [← curry_evalAt, curry_uncurry]
        simpa only [Category.assoc, core.map_ι] using f ≫= condition_assoc F k Y.core.ι }
  invFun a := (isPullback F k).lift
    (Subcomplex.lift a.value a.value_mem)
    (Subcomplex.lift (curry a.diagram) a.diagram_mem) (by
      rw [← cancel_mono Y.core.ι, Category.assoc, Category.assoc, core.map_ι, core.map_ι,
        Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc, curry_evalAt, a.compatibility])
  left_inv f := by
    refine (isPullback F k).hom_ext ?_ ?_
    · rw [IsPullback.lift_fst, ← cancel_mono X.core.ι, Subcomplex.lift_ι]
    · rw [IsPullback.lift_snd, ← cancel_mono ((ihom K).obj Y).core.ι, Subcomplex.lift_ι,
        curry_uncurry]
  right_inv a := by
    refine Family.ext ?_ ?_
    · simp only [IsPullback.lift_fst, Subcomplex.lift_ι]
    · simp only [IsPullback.lift_snd, Subcomplex.lift_ι, uncurry_curry]

@[simp]
lemma homEquiv_apply_value (P : SSet.{u}) (f : P ⟶ diagramLiftsAt F k) :
    (homEquiv F k P f).value = (f ≫ value F k) ≫ X.core.ι := by
  unfold homEquiv
  rfl

@[simp]
lemma homEquiv_apply_diagram (P : SSet.{u}) (f : P ⟶ diagramLiftsAt F k) :
    (homEquiv F k P f).diagram =
      uncurry ((f ≫ diagram F k) ≫ ((ihom K).obj Y).core.ι) := by
  unfold homEquiv
  rfl

@[reassoc (attr := simp)]
lemma homEquiv_symm_value (a : Family F k P) :
    (homEquiv F k P).symm a ≫ value F k = Subcomplex.lift a.value a.value_mem :=
  (isPullback F k).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma homEquiv_symm_diagram (a : Family F k P) :
    (homEquiv F k P).symm a ≫ diagram F k =
      Subcomplex.lift (curry a.diagram) a.diagram_mem :=
  (isPullback F k).lift_snd _ _ _

/-- Reindexing a family pulls back its chosen lift in the parameter variable. -/
lemma homEquiv_comp_value {P' : SSet.{u}} (g : P' ⟶ P) (f : P ⟶ diagramLiftsAt F k) :
    (homEquiv F k P' (g ≫ f)).value = g ≫ (homEquiv F k P f).value := by
  simp only [homEquiv_apply_value, Category.assoc]

/-- Reindexing a family pulls back its diagram in the parameter variable. -/
lemma homEquiv_comp_diagram {P' : SSet.{u}} (g : P' ⟶ P) (f : P ⟶ diagramLiftsAt F k) :
    (homEquiv F k P' (g ≫ f)).diagram = K ◁ g ≫ (homEquiv F k P f).diagram := by
  simp only [homEquiv_apply_diagram, Category.assoc, uncurry_natural_left]

/-- On forgetting lifts, the chosen value of a family is still its original evaluation. -/
lemma homEquiv_forget_value (f : P ⟶ ((ihom K).obj X).core) :
    (homEquiv F k P (f ≫ forget F k)).value =
      lift (const k) (𝟙 P) ≫ uncurry (f ≫ ((ihom K).obj X).core.ι) := by
  rw [← curry_evalAt, curry_uncurry]
  simp [Category.assoc]

/-- The diagram underlying a forgotten family is postcomposition with `F`. -/
lemma homEquiv_forget_diagram (f : P ⟶ ((ihom K).obj X).core) :
    (homEquiv F k P (f ≫ forget F k)).diagram =
      uncurry (f ≫ ((ihom K).obj X).core.ι) ≫ F := by
  rw [← uncurry_natural_right]
  simp [Category.assoc]

variable {X' Y' : SSet.{u}} {F} {F' : X' ⟶ Y'}

/-- Transport the diagram and its lifted value along a commuting square. -/
noncomputable def map (a : X ⟶ X') (b : Y ⟶ Y') (h : F ≫ b = a ≫ F') :
    diagramLiftsAt F k ⟶ diagramLiftsAt F' k :=
  pullback.lift (value F k ≫ core.map a) (diagram F k ≫ core.map ((ihom K).map b)) (by
    rw [Category.assoc, Category.assoc, ← core.map_comp, ← core.map_comp, ← h, ihom_map_evalAt,
      core.map_comp, core.map_comp, ← Category.assoc, condition, Category.assoc])

@[reassoc (attr := simp)]
lemma map_value (a : X ⟶ X') (b : Y ⟶ Y') (h : F ≫ b = a ≫ F') :
    map k a b h ≫ value F' k = value F k ≫ core.map a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma map_diagram (a : X ⟶ X') (b : Y ⟶ Y') (h : F ≫ b = a ≫ F') :
    map k a b h ≫ diagram F' k = diagram F k ≫ core.map ((ihom K).map b) :=
  pullback.lift_snd _ _ _

/-- Two families agree if their chosen lifts and their underlying diagrams agree. -/
@[ext]
lemma hom_ext {f g : P ⟶ diagramLiftsAt F k} (h : f ≫ value F k = g ≫ value F k)
    (h' : f ≫ diagram F k = g ≫ diagram F k) : f = g :=
  pullback.hom_ext h h'

/-- The comparison that forgets lifts commutes with transport of families. -/
@[reassoc]
lemma forget_map (a : X ⟶ X') (b : Y ⟶ Y') (h : F ≫ b = a ≫ F') :
    forget F k ≫ map k a b h = core.map ((ihom K).map a) ≫ forget F' k := by
  apply hom_ext
  · simp only [Category.assoc, map_value, forget_value_assoc, forget_value,
      ← core.map_comp, ihom_map_evalAt]
  · simp only [Category.assoc, map_diagram, forget_diagram_assoc, forget_diagram,
      ← core.map_comp, ← Functor.map_comp, h]

@[simp]
lemma map_id :
    map (F := F) (F' := F) k (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  apply hom_ext <;> simp [core.map_id]

@[reassoc]
lemma map_comp {X'' Y'' : SSet.{u}} {F'' : X'' ⟶ Y''} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : F ≫ b = a ≫ F') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (h' : F' ≫ b' = a' ≫ F'') :
    map k a b h ≫ map k a' b' h' =
      map k (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) := by
  apply hom_ext <;> simp [core.map_comp]

end diagramLiftsAt

end SSet
