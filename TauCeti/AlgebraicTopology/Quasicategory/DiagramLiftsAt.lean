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

/-- Evaluation at a vertex is restriction along a point, followed by the identification
of the point functor category with the target. -/
lemma evalAt_eq_pre (k : K _⦋0⦌) (Y : SSet.{u}) :
    evalAt k Y = (pre (const k : Δ[0] ⟶ K)).app Y ≫ (sHomObj₀Iso Y).hom := by
  ext n s
  rw [evalAt_eq]
  exact (sHomObj₀Iso_hom_app Y n (((pre (const k : Δ[0] ⟶ K)).app Y).app n s)).symm

/-- Evaluation of diagrams in a quasicategory at any vertex is a categorical fibration. -/
instance categoricalFibration_evalAt (k : K _⦋0⦌) (Y : SSet.{u}) [Quasicategory Y] :
    CategoricalFibration (evalAt k Y) := by
  rw [evalAt_eq_pre]
  have : Mono (const k : Δ[0] ⟶ K) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h := CategoricalFibration.of_isIso (sHomObj₀Iso Y).hom
  exact @CategoricalFibration.comp _ _ _ ((pre (const k : Δ[0] ⟶ K)).app Y)
    (sHomObj₀Iso Y).hom (categoricalFibration_pre_app _ _) h

/-- Evaluation is natural in the target. -/
@[reassoc]
lemma ihom_map_evalAt (k : K _⦋0⦌) (F : X ⟶ Y) :
    (ihom K).map F ≫ evalAt k Y = evalAt k X ≫ F := by
  erw [evalAt_eq, evalAt_eq, Category.assoc, ← (ihom.ev K).naturality F]
  change _ = _ ≫ K ◁ (ihom K).map F ≫ _
  simp only [comp_lift_assoc, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- Diagrams in `Y` with a prescribed lift along `F` of their value at `k`, with natural
equivalences between diagrams compatible with the lift. -/
@[expose]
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
@[expose, simps]
noncomputable def Family.ofKan [KanComplex P] (x : P ⟶ X) (D : K ⊗ P ⟶ Y)
    (h : x ≫ F = lift (const k) (𝟙 P) ≫ D) : Family F k P :=
  ⟨x, D, range_le_core_of_kanComplex _, range_le_core_of_kanComplex _, h⟩

/-- Giving a map into the pullback is equivalent to giving a family, including
the compatibility with the chosen lifts over every simplex of `P`. -/
@[expose, simps apply_value apply_diagram]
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
  invFun a := pullback.lift (f := core.map F) (g := core.map (evalAt k Y))
    (Subcomplex.lift a.value a.value_mem)
    (Subcomplex.lift (curry a.diagram) a.diagram_mem) (by
      rw [← cancel_mono Y.core.ι, Category.assoc, Category.assoc, core.map_ι, core.map_ι,
        Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc, curry_evalAt, a.compatibility])
  left_inv f := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, ← cancel_mono X.core.ι, Subcomplex.lift_ι]
      rfl
    · rw [pullback.lift_snd, ← cancel_mono ((ihom K).obj Y).core.ι, Subcomplex.lift_ι,
        curry_uncurry]
      rfl
  right_inv a := by
    refine Family.ext ?_ ?_
    · dsimp only [value]
      erw [pullback.lift_fst, Subcomplex.lift_ι]
    · dsimp only [diagram]
      erw [pullback.lift_snd, Subcomplex.lift_ι, uncurry_curry]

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

/-- Landing in the diagram core can be tested after evaluation at every object.
For the walking arrow, this tests the two sides of each naturality square. -/
lemma range_curry_le_core_iff [Quasicategory Y] (D : K ⊗ P ⟶ Y) :
    Subcomplex.range (curry D) ≤ ((ihom K).obj Y).core ↔
      ∀ i : K _⦋0⦌, Subcomplex.range (lift (const i) (𝟙 P) ≫ D) ≤ Y.core := by
  simp only [← curry_evalAt, range_le_core_iff,
    Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  rw [forall_comm]
  exact forall_congr' fun i ↦ forall_congr' fun x ↦
    Edge.isEquivalence_iff_of_edge_eq rfl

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
