/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

/-!
# Additive actions compatible with a scalar action

Let `C` be a cartesian monoidal category, `R` a monoid object of `C`, `E` an additive monoid
object and `X` an object, where `R` acts on `E` and on `X` and `E` acts on `X`. The morphisms
`T ⟶ R`, `T ⟶ E` and `T ⟶ X` (the `T`-valued points) then act on each other (Mathlib's
`CategoryTheory.Hom.mulAction` and `CategoryTheory.Hom.addAction`). The action of `E` on `X`
*distributes over the action of `R`* (`TauCeti.CategoryTheory.SMulVAddDistribClass`) if
`c • (e +ᵥ x) = c • e +ᵥ c • x` for all points `c`, `e` and `x` with values in every object `T`.
This is the categorical analogue of Mathlib's `SMulDistribClass`, with the middle action
additive.

Equivalently, the action morphism `E ⊗ X ⟶ X` is equivariant for the diagonal action of `R` on
`E ⊗ X` (`TauCeti.CategoryTheory.smulVAddDistribClass_iff`). For schemes over a base `S`, that is
`C = Over S`, with `R = 𝔸¹_S` acting by contraction on a vector bundle `E` and on a cone `X`, an
action of `E` on `X` with this property is an action by a morphism of cones `E ×_S X ⟶ X`; such
cones with an action of a vector bundle are the building blocks of the cone stacks of
Behrend–Fantechi.

Distributive actions are stable under the two constructions used to produce them:
* restriction of the acting object along an `R`-linear additive morphism `f : E' ⟶ E`, so that
  `E'` acts through `f` (`TauCeti.CategoryTheory.SMulVAddDistribClass.scalarRestriction`);
* passage to an invariant subobject: if `i : X' ⟶ X` is a monomorphism whose image is stable
  under the action of `E`, then `E` acts on `X'` (`TauCeti.CategoryTheory.AddModObj.ofMono`), and
  if `i` is `R`-equivariant the induced action distributes over the action of `R` whenever the
  action on `X` does (`TauCeti.CategoryTheory.SMulVAddDistribClass.of_mono`).
The action of `E` on itself by addition distributes over the action of `R` exactly when `R` acts
on `E` by additive maps (`TauCeti.CategoryTheory.smulVAddDistribClass_regular_iff`). For a
distributive action, the orbit morphism `e ↦ e +ᵥ x` of a global point `x` fixed by `R` is
`R`-equivariant (`TauCeti.CategoryTheory.SMulVAddDistribClass.isModHom_vadd`); for a cone this
is the morphism of cones from the vector bundle to the cone given by the orbit of the vertex.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open scoped MonObj AddMonObj

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Defs

variable (R E X : C) [MonObj R] [AddMonObj E] [ModObj R E] [ModObj R X] [AddModObj E X]

/-- The action of the additive monoid object `E` on `X` *distributes over the action of the
monoid object `R`* on `E` and on `X` if `c • (e +ᵥ x) = c • e +ᵥ c • x` for all points `c`, `e`
and `x` of `R`, `E` and `X` with values in every object `T`. Equivalently, the action morphism
`E ⊗ X ⟶ X` is `R`-equivariant for the diagonal action of `R` on `E ⊗ X`
(`smulVAddDistribClass_iff`). -/
class SMulVAddDistribClass : Prop where
  /-- The action of `R` distributes over the action of `E`. -/
  smul_vadd_distrib {T : C} (c : T ⟶ R) (e : T ⟶ E) (x : T ⟶ X) :
    c • (e +ᵥ x) = c • e +ᵥ c • x

export SMulVAddDistribClass (smul_vadd_distrib)

/-- **Distributivity as equivariance of the action morphism.** The action of `E` on `X`
distributes over the action of `R` if and only if the action morphism `E ⊗ X ⟶ X` intertwines
the diagonal action `(c, (e, x)) ↦ (c • e, c • x)` of `R` on `E ⊗ X` with the action on `X`. -/
theorem smulVAddDistribClass_iff :
    SMulVAddDistribClass R E X ↔
      R ◁ AddModObj.vadd (M := E) (X := X) ≫ ModObj.smul (M := R) (X := X) =
        lift (R ◁ fst E X ≫ ModObj.smul (M := R) (X := E))
          (R ◁ snd E X ≫ ModObj.smul (M := R) (X := X)) ≫ AddModObj.vadd (M := E) (X := X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun c e x ↦ ?_⟩⟩
  · -- evaluate on the universal point: the whiskered morphisms are points of the products
    have e₁ : R ◁ AddModObj.vadd (M := E) (X := X) =
        lift (fst _ _) (snd _ _ ≫ AddModObj.vadd (M := E) (X := X)) := by
      ext <;> simp
    have e₂ : R ◁ fst E X = lift (fst _ _) (snd _ _ ≫ fst _ _) := by ext <;> simp
    have e₃ : R ◁ snd E X = lift (fst _ _) (snd _ _ ≫ snd _ _) := by ext <;> simp
    have := h.smul_vadd_distrib (fst R (E ⊗ X)) (snd R (E ⊗ X) ≫ fst E X)
      (snd R (E ⊗ X) ≫ snd E X)
    simp only [Hom.smul_def, Hom.vadd_def, lift_comp_fst_snd] at this
    rw [e₁, e₂, e₃]
    exact this
  · have := lift c (lift e x) ≫= h
    simpa [Hom.smul_def, Hom.vadd_def, lift_whiskerLeft_assoc, comp_lift_assoc] using this

variable {R E X}

/-- **Orbits of fixed points.** If the action of `E` on `X` distributes over the action of `R`
and the global point `x` of `X` is fixed by `R`, then the orbit morphism `E ⟶ X`, `e ↦ e +ᵥ x`,
is `R`-equivariant. -/
theorem SMulVAddDistribClass.isModHom_vadd [SMulVAddDistribClass R E X] (x : 𝟙_ C ⟶ X)
    (hx : ∀ ⦃T : C⦄ (c : T ⟶ R), c • (toUnit T ≫ x) = toUnit T ≫ x) :
    IsModHom R (𝟙 E +ᵥ (toUnit E ≫ x)) := by
  -- on points, `c • e ↦ c • e +ᵥ x = c • e +ᵥ c • x = c • (e +ᵥ x)`
  have key {T : C} (e : T ⟶ E) : e ≫ (𝟙 E +ᵥ (toUnit E ≫ x)) = e +ᵥ (toUnit T ≫ x) := by
    simp [Hom.vadd_def, comp_lift_assoc]
  refine (TauCeti.isModHom_iff_map_smul _).2 fun T c e ↦ ?_
  rw [key, key, smul_vadd_distrib, hx]

end Defs

section Regular

variable (R E : C) [MonObj R] [AddMonObj E] [ModObj R E]

attribute [local instance] AddModObj.regular in
/-- **Translation on a module.** The action of an additive monoid object `E` on itself by
addition distributes over an action of `R` on `E` exactly when `R` acts by additive maps:
`c • (e + e') = c • e + c • e'` for all points. -/
theorem smulVAddDistribClass_regular_iff :
    SMulVAddDistribClass R E E ↔
      ∀ ⦃T : C⦄ (c : T ⟶ R) (e e' : T ⟶ E), c • (e + e') = c • e + c • e' :=
  ⟨fun h _ c e e' ↦ h.smul_vadd_distrib c e e', fun h ↦ ⟨fun c e e' ↦ h c e e'⟩⟩

end Regular

section Restriction

variable {R E E' X : C} [MonObj R] [AddMonObj E] [AddMonObj E'] [ModObj R E] [ModObj R E']
  [ModObj R X] [AddModObj E X]

/-- A point of `E'` acts through `f : E' ⟶ E` when `E'` acts on `X` by restriction along `f`. -/
theorem vadd_scalarRestriction (f : E' ⟶ E) [IsAddMonHom f] {T : C} (e : T ⟶ E') (x : T ⟶ X) :
    letI := AddMod.scalarRestriction f X
    e +ᵥ x = (e ≫ f) +ᵥ x := by
  simp [Hom.vadd_def, AddMod.scalarRestriction_vadd, lift_whiskerRight_assoc]

/-- **Restriction along a linear morphism.** If the action of `E` on `X` distributes over the
action of `R`, so does the action of `E'` on `X` through an additive, `R`-equivariant morphism
`f : E' ⟶ E`. -/
theorem SMulVAddDistribClass.scalarRestriction [SMulVAddDistribClass R E X] (f : E' ⟶ E)
    [IsAddMonHom f] [IsModHom R f] :
    letI := AddMod.scalarRestriction f X
    SMulVAddDistribClass R E' X :=
  letI := AddMod.scalarRestriction f X
  ⟨fun c e x ↦ by
    rw [vadd_scalarRestriction, vadd_scalarRestriction, smul_vadd_distrib, IsModHom.map_smul]⟩

end Restriction

section Subobject

variable {E X X' : C} [AddMonObj E] [AddModObj E X]

/-- **The action on an invariant subobject.** Let `i : X' ⟶ X` be a monomorphism and
`v : E ⊗ X' ⟶ X'` a lift of the action on `X` along `i`, so that the image of `i` is invariant
under `E`. Then `v` is an action of `E` on `X'`, for which `i` is equivariant
(`TauCeti.CategoryTheory.AddModObj.isAddModHom_ofMono`). -/
@[instance_reducible]
def AddModObj.ofMono (i : X' ⟶ X) [Mono i] (v : E ⊗ X' ⟶ X')
    (hv : v ≫ i = E ◁ i ≫ AddModObj.vadd (M := E) (X := X)) : AddModObj E X' where
  vadd := v
  zero_vadd := by
    have h := AddModObj.zero_vadd (M := E) X
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso] at h ⊢
    rw [← cancel_mono i, Category.assoc, hv, ← whisker_exchange_assoc, h,
      leftUnitor_naturality]
  add_vadd := by
    have h := AddModObj.add_vadd (M := E) X
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionAssocIso, selfLeftAction_actionHomRight] at h ⊢
    rw [← cancel_mono i]
    simp only [Category.assoc, hv]
    rw [← whisker_exchange_assoc, h, ← whiskerLeft_comp_assoc, hv, whiskerLeft_comp_assoc,
      associator_naturality_right_assoc]

/-- The action on an invariant subobject is computed by its defining lift. -/
theorem AddModObj.vadd_ofMono (i : X' ⟶ X) [Mono i] (v : E ⊗ X' ⟶ X')
    (hv : v ≫ i = E ◁ i ≫ AddModObj.vadd (M := E) (X := X)) :
    letI := AddModObj.ofMono i v hv
    AddModObj.vadd (M := E) (X := X') = v :=
  (rfl)

/-- The inclusion of an invariant subobject is equivariant for the induced action. -/
theorem AddModObj.isAddModHom_ofMono (i : X' ⟶ X) [Mono i] (v : E ⊗ X' ⟶ X')
    (hv : v ≫ i = E ◁ i ≫ AddModObj.vadd (M := E) (X := X)) :
    letI := AddModObj.ofMono i v hv
    IsAddModHom E i :=
  letI := AddModObj.ofMono i v hv
  ⟨hv⟩

variable {R : C} [MonObj R] [ModObj R E] [ModObj R X] [ModObj R X'] [AddModObj E X']

/-- **Invariant subobjects.** If the action of `E` on `X` distributes over the action of `R`, and
`i : X' ⟶ X` is a monomorphism that is equivariant for the actions of both `R` and `E`, then the
action of `E` on `X'` distributes over the action of `R`. -/
theorem SMulVAddDistribClass.of_mono [SMulVAddDistribClass R E X] (i : X' ⟶ X) [Mono i]
    [IsModHom R i] [IsAddModHom E i] : SMulVAddDistribClass R E X' :=
  ⟨fun c e x ↦ by
    rw [← cancel_mono i, IsModHom.map_smul, IsAddModHom.map_vadd, IsAddModHom.map_vadd,
      IsModHom.map_smul, smul_vadd_distrib]⟩

end Subobject

end TauCeti.CategoryTheory
