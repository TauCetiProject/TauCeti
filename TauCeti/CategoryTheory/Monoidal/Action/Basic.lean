/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Discrete
import TauCeti.CategoryTheory.Monoidal.Action.Pairing

/-!
# Action functors of a monoidal left action

For a left action of a monoidal category `C` on a category `D`, this file records how the
action functors `actionLeft D c : D ⥤ D` compose and invert. It also contains an extensionality
lemma for actions.

* `ext_toMonoidalLeftActionStruct`: two actions with the same action on objects and on morphisms are
  equal if their associativity and unit isomorphisms agree.
* `actionLeftTensorIso` identifies the action functor of `c ⊗ c'` with the composite
  `actionLeft D c' ⋙ actionLeft D c`, with components the associator `αₗ c c'`. In particular
  a left action of a monoid `M` (that is, of `Discrete M`) satisfies `T (h * g) ≅ T g ⋙ T h`.
* `actionLeftEquivOfIso` shows that the action functor of an object with a tensor inverse is an
  equivalence; `actionLeftEquivalence` specializes this to `Discrete G` for a group `G`, where
  the inverse of the action functor of `g` is the action functor of `g⁻¹`.
* `actionHomLeft_eq_eqToHom`: when `C` is discrete, the action of a morphism of `C` is an
  `eqToHom`.
* `faithful_actionLeft_of_epi`: if the functors `actionRight C d` preserve epimorphisms, an
  object of `C` mapping epimorphically onto the unit acts by a faithful functor.
* `not_isZero_tensorUnit_actionObj`: the tensor unit acts nontrivially on every nonzero object.
-/

public section

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

/-- Two actions `a` and `b` that agree on objects and on morphisms are equal if their associativity
and unit isomorphisms agree. The hypothesis `h` says that `b` has the data of `a`, apart from these
isomorphisms `α` and `l`. If this is so by definition, it is proved by `rfl`. -/
theorem ext_toMonoidalLeftActionStruct {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] {a : MonoidalLeftAction C D}
    {α : ∀ (c c' : C) (d : D), (c ⊗ c') ⊙ₗ d ≅ c ⊙ₗ c' ⊙ₗ d} {l : ∀ d : D, 𝟙_ C ⊙ₗ d ≅ d}
    (hα : ∀ c c' d, (αₗ c c' d).hom = (α c c' d).hom) (hl : ∀ d, (λₗ[C] d).hom = (l d).hom)
    {b : MonoidalLeftAction C D} (h : b.toMonoidalLeftActionStruct =
      { a.toMonoidalLeftActionStruct with actionAssocIso := α, actionUnitIso := l }) : a = b := by
  obtain rfl : a.actionAssocIso = α := by ext c c' d; exact hα c c' d
  obtain rfl : a.actionUnitIso = l := by ext d; exact hl d
  cases a
  cases b
  cases h
  rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] (D : Type*) [Category* D]
  [MonoidalLeftAction C D]

/-- The action functor of a tensor product is the composite of the action functors, in the
order `c ⊗ c' ↦ actionLeft D c' ⋙ actionLeft D c`; its components are `αₗ c c' d`. -/
def actionLeftTensorIso (c c' : C) :
    actionLeft D (c ⊗ c') ≅ actionLeft D c' ⋙ actionLeft D c :=
  ((actionAssocNatIso C D).app c).app c'

-- The body of `actionLeftTensorIso` is not exposed, so their projection lemmas are proved
-- with `by rfl`: a term-mode `rfl` proof would be checked as an exported definitional lemma.
@[simp]
lemma actionLeftTensorIso_hom_app (c c' : C) (d : D) :
    (actionLeftTensorIso D c c').hom.app d = (αₗ c c' d).hom := by
  rfl

@[simp]
lemma actionLeftTensorIso_inv_app (c c' : C) (d : D) :
    (actionLeftTensorIso D c c').inv.app d = (αₗ c c' d).inv := by
  rfl

/-- If `c' ⊗ c ≅ 𝟙_ C` and `c ⊗ c' ≅ 𝟙_ C`, then the action functor of `c` is an equivalence
whose inverse is the action functor of `c'`. -/
-- Expose the functors for the dependent types of transported modules in ModTransport.
@[expose]
def actionLeftEquivOfIso {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C) (e' : c ⊗ c' ≅ 𝟙_ C) : D ≌ D :=
  .mk (actionLeft D c) (actionLeft D c')
    ((actionUnitNatIso C D).symm ≪≫ (curriedAction C D).mapIso e.symm ≪≫
      actionLeftTensorIso D c' c)
    ((actionLeftTensorIso D c c').symm ≪≫ (curriedAction C D).mapIso e' ≪≫
      actionUnitNatIso C D)

@[simp]
lemma actionLeftEquivOfIso_functor {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C) (e' : c ⊗ c' ≅ 𝟙_ C) :
    (actionLeftEquivOfIso D e e').functor = actionLeft D c := by
  rfl

@[simp]
lemma actionLeftEquivOfIso_inverse {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C) (e' : c ⊗ c' ≅ 𝟙_ C) :
    (actionLeftEquivOfIso D e e').inverse = actionLeft D c' := by
  rfl

/-- The adjusted unit at `d` for tensor inverse isomorphisms `e` and `e'`, with the two
correction factors from `Equivalence.adjointifyη`. -/
@[simp]
lemma actionLeftEquivOfIso_unitIso_hom_app {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C)
    (e' : c ⊗ c' ≅ 𝟙_ C) (d : D) :
    (actionLeftEquivOfIso D e e').unitIso.hom.app d =
      (λₗ d).inv ≫ e.inv ⊵ₗ d ≫ (αₗ c' c d).hom ≫
        c' ⊴ₗ ((λₗ (c ⊙ₗ d)).inv ≫ e'.inv ⊵ₗ (c ⊙ₗ d) ≫ (αₗ c c' (c ⊙ₗ d)).hom) ≫
        c' ⊴ₗ c ⊴ₗ ((αₗ c' c d).inv ≫ e.hom ⊵ₗ d ≫ (λₗ d).hom) := by
  dsimp [actionLeftEquivOfIso, Equivalence.mk, Equivalence.adjointifyη, Trans.trans]
  simp only [Category.comp_id, Category.assoc]
  -- The remaining projections are those of curriedAction, actionLeft and actionLeftTensorIso.
  rfl

/-- The inverse unit at `d` for tensor inverse isomorphisms `e` and `e'`. -/
@[simp]
lemma actionLeftEquivOfIso_unitIso_inv_app {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C)
    (e' : c ⊗ c' ≅ 𝟙_ C) (d : D) :
    (actionLeftEquivOfIso D e e').unitIso.inv.app d =
      c' ⊴ₗ c ⊴ₗ ((λₗ d).inv ≫ e.inv ⊵ₗ d ≫ (αₗ c' c d).hom) ≫
        c' ⊴ₗ ((αₗ c c' (c ⊙ₗ d)).inv ≫ e'.hom ⊵ₗ (c ⊙ₗ d) ≫ (λₗ (c ⊙ₗ d)).hom) ≫
        (αₗ c' c d).inv ≫ e.hom ⊵ₗ d ≫ (λₗ d).hom := by
  dsimp [actionLeftEquivOfIso, Equivalence.mk, Equivalence.adjointifyη, Trans.trans]
  simp only [Category.id_comp, Category.assoc]
  -- The remaining projections are those of curriedAction, actionLeft and actionLeftTensorIso.
  rfl

/-- The counit at `d` for tensor inverse isomorphisms `e` and `e'`. -/
@[simp]
lemma actionLeftEquivOfIso_counitIso_hom_app {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C)
    (e' : c ⊗ c' ≅ 𝟙_ C) (d : D) :
    (actionLeftEquivOfIso D e e').counitIso.hom.app d =
      (αₗ c c' d).inv ≫ e'.hom ⊵ₗ d ≫ (λₗ d).hom := by
  rfl

/-- The inverse counit at `d` for tensor inverse isomorphisms `e` and `e'`. -/
@[simp]
lemma actionLeftEquivOfIso_counitIso_inv_app {c c' : C} (e : c' ⊗ c ≅ 𝟙_ C)
    (e' : c ⊗ c' ≅ 𝟙_ C) (d : D) :
    (actionLeftEquivOfIso D e e').counitIso.inv.app d =
      (λₗ d).inv ≫ e'.inv ⊵ₗ d ≫ (αₗ c c' d).hom := by
  dsimp [actionLeftEquivOfIso, Equivalence.mk, Trans.trans]
  simp only [Category.assoc]
  -- The remaining components of the composite are the defining action maps.
  rfl

/-- For a left action of a group `G`, the action functor of `g` is an equivalence whose inverse
is the action functor of `g⁻¹`. -/
-- ModTransport needs both functors to reduce to the corresponding actions.
@[expose]
def actionLeftEquivalence {G : Type*} [Group G] [MonoidalLeftAction (Discrete G) D] (g : G) :
    D ≌ D :=
  actionLeftEquivOfIso D (c := Discrete.mk g) (c' := Discrete.mk g⁻¹)
    (Discrete.eqToIso (inv_mul_cancel g)) (Discrete.eqToIso (mul_inv_cancel g))

@[simp]
lemma actionLeftEquivalence_functor {G : Type*} [Group G]
    [MonoidalLeftAction (Discrete G) D] (g : G) :
    (actionLeftEquivalence D g).functor = actionLeft D (Discrete.mk g) := by
  rfl

@[simp]
lemma actionLeftEquivalence_inverse {G : Type*} [Group G]
    [MonoidalLeftAction (Discrete G) D] (g : G) :
    (actionLeftEquivalence D g).inverse = actionLeft D (Discrete.mk g⁻¹) := by
  rfl

section Group

variable {G : Type*} [Group G] [MonoidalLeftAction (Discrete G) D]

/-- The counit at `d` of the action of `g`. -/
@[simp]
lemma actionLeftEquivalence_counitIso_hom_app (g : G) (d : D) :
    (actionLeftEquivalence D g).counitIso.hom.app d =
      (αₗ (Discrete.mk g) (Discrete.mk g⁻¹) d).inv ≫
        (Discrete.eqToIso (mul_inv_cancel g)).hom ⊵ₗ d ≫ (λₗ d).hom :=
  actionLeftEquivOfIso_counitIso_hom_app D (Discrete.eqToIso (inv_mul_cancel g))
    (Discrete.eqToIso (mul_inv_cancel g)) d

/-- The unit at `d` of the action of `g`. -/
@[simp]
lemma actionLeftEquivalence_unitIso_hom_app (g : G) (d : D) :
    (actionLeftEquivalence D g).unitIso.hom.app d =
      (λₗ d).inv ≫
        (Discrete.eqToIso (inv_mul_cancel g)).inv ⊵ₗ d ≫
        (αₗ (Discrete.mk g⁻¹) (Discrete.mk g) d).hom := by
  let E := actionLeftEquivalence D g
  apply E.functor.map_injective
  apply (cancel_mono (E.counitIso.hom.app (E.functor.obj d))).mp
  refine (E.functor_unitIso_comp d).trans ?_
  -- In a discrete group the two cancellation morphisms give an exact pairing.
  let : ExactPairing (Discrete.mk g⁻¹) (Discrete.mk g) := {
    coevaluation' := (Discrete.eqToIso (inv_mul_cancel g)).inv
    evaluation' := (Discrete.eqToIso (mul_inv_cancel g)).hom
    coevaluation_evaluation' := Subsingleton.elim _ _
    evaluation_coevaluation' := Subsingleton.elim _ _ }
  -- The pairing unit and counit use exactly the two group cancellation maps.
  have triangle := actionPairing_left_triangle (Discrete.mk g⁻¹) (Discrete.mk g) d
  rw [actionPairingUnit_def, actionPairingCounit_def] at triangle
  dsimp only [E]
  rw [actionLeftEquivalence_counitIso_hom_app]
  exact triangle.symm

/-- The inverse unit at `d` of the action of `g`. -/
@[simp]
lemma actionLeftEquivalence_unitIso_inv_app (g : G) (d : D) :
    (actionLeftEquivalence D g).unitIso.inv.app d =
      (αₗ (Discrete.mk g⁻¹) (Discrete.mk g) d).inv ≫
        (Discrete.eqToIso (inv_mul_cancel g)).hom ⊵ₗ d ≫ (λₗ d).hom := by
  -- Work on the concrete action objects first, since the equivalence functors
  -- agree with these objects definitionally but are not reducible for rewriting.
  let f : Discrete.mk g⁻¹ ⊙ₗ (Discrete.mk g ⊙ₗ d) ⟶ d :=
    (αₗ (Discrete.mk g⁻¹) (Discrete.mk g) d).inv ≫
      (Discrete.eqToIso (inv_mul_cancel g)).hom ⊵ₗ d ≫ (λₗ d).hom
  have h : ((λₗ d).inv ≫ (Discrete.eqToIso (inv_mul_cancel g)).inv ⊵ₗ d ≫
      (αₗ (Discrete.mk g⁻¹) (Discrete.mk g) d).hom) ≫ f = 𝟙 d := by
    simp only [f, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_actionHomLeft_assoc,
      Iso.inv_hom_id]
  have hw : (actionLeftEquivalence D g).unitIso.hom.app d ≫ f = 𝟙 d :=
    (congrArg (fun u => u ≫ f) (actionLeftEquivalence_unitIso_hom_app D g d)).trans h
  exact Iso.inv_ext (f := (actionLeftEquivalence D g).unitIso.app d) hw

/-- The inverse counit at `d` of the action of `g`. -/
@[simp]
lemma actionLeftEquivalence_counitIso_inv_app (g : G) (d : D) :
    (actionLeftEquivalence D g).counitIso.inv.app d =
      (λₗ d).inv ≫
        (Discrete.eqToIso (mul_inv_cancel g)).inv ⊵ₗ d ≫
        (αₗ (Discrete.mk g) (Discrete.mk g⁻¹) d).hom :=
  actionLeftEquivOfIso_counitIso_inv_app D (Discrete.eqToIso (inv_mul_cancel g))
    (Discrete.eqToIso (mul_inv_cancel g)) d

end Group

/-- For a left action of a group `G`, every action functor is an equivalence. -/
instance isEquivalence_actionLeft_of_group {G : Type*} [Group G]
    [MonoidalLeftAction (Discrete G) D] (c : Discrete G) : (actionLeft D c).IsEquivalence :=
  (actionLeftEquivalence D c.as).isEquivalence_functor

variable {D}

/-- When the acting monoidal category is discrete, the action of a morphism on an object is an
`eqToHom`. -/
lemma actionHomLeft_eq_eqToHom [IsDiscrete C] {c c' : C} (f : c ⟶ c') (d : D) :
    f ⊵ₗ d = eqToHom (by rw [obj_ext_of_isDiscrete f]) := by
  obtain rfl := obj_ext_of_isDiscrete f
  rw [Subsingleton.elim f (𝟙 c)]
  simp

/-- If `π : P ⟶ 𝟙_ C` is an epimorphism and every functor `actionRight C d` preserves epimorphisms,
then the action functor of `P` is faithful: a morphism `f : a ⟶ b` is determined by `P ⊴ₗ f`. -/
theorem faithful_actionLeft_of_epi {P : C} (π : P ⟶ 𝟙_ C) [Epi π]
    [∀ d : D, (actionRight C d).PreservesEpimorphisms] : (actionLeft D P).Faithful where
  map_injective {a b} f g h := by
    have : Epi (π ⊵ₗ a) := (actionRight C a).map_epi π
    -- Both sides of `(π ⊵ₗ a ≫ (λₗ a).hom) ≫ f = P ⊴ₗ f ≫ π ⊵ₗ b ≫ (λₗ b).hom` determine `f`.
    rw [← cancel_epi ((π ⊵ₗ a) ≫ (λₗ a).hom), Category.assoc, Category.assoc,
      actionUnitIso_hom_naturality, actionUnitIso_hom_naturality, ← action_exchange_assoc,
      ← action_exchange_assoc]
    exact h =≫ _

/-- The tensor unit acts nontrivially on every nonzero object. -/
theorem not_isZero_tensorUnit_actionObj {d : D} (hd : ¬ Limits.IsZero d) :
    ¬ Limits.IsZero ((𝟙_ C) ⊙ₗ d) :=
  fun h ↦ hd (h.of_iso (λₗ d).symm)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
