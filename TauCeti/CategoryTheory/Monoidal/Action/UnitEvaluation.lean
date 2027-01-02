/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Linear functors out of the regular module category

Let a monoidal category `C` act on the left on a category `D`, and on itself by the tensor
product. A left-linear functor `F : C ⥤ D` is determined by its value at the tensor unit: the
lineator at the unit gives isomorphisms `c ⊙ₗ F 𝟙 ≅ F (c ⊗ 𝟙) ≅ F c`, which are natural in `c`
and in `F` and are left-linear. No linearity over a ring is assumed. The classification of module
functors out of the regular module category and the description of bimodule endofunctors by the
Drinfeld centre both use this isomorphism. Symmetrically, a right-linear functor `F : C ⥤ D` for
a right action of `C` on `D` has the isomorphisms `F 𝟙 ⊙ᵣ c ≅ F (𝟙 ⊗ c) ≅ F c`.

## Main definitions

* `CategoryTheory.Functor.LeftLinear.μₗUnitIso F c : c ⊙ₗ F.obj (𝟙_ C) ≅ F.obj c`.
* `CategoryTheory.Functor.LeftLinear.μₗUnitNatIso F : actionRight C (F.obj (𝟙_ C)) ≅ F`.
* `CategoryTheory.Functor.RightLinear.μᵣUnitIso F c : F.obj (𝟙_ C) ⊙ᵣ c ≅ F.obj c`, the same
  isomorphism for a right-linear functor `F : C ⥤ D` and a right action of `C` on `D`.

## Main results

* `CategoryTheory.Functor.LeftLinear.μₗUnitIso_tensor_hom`: the isomorphism at `c ⊗ c'` is
  computed by the lineators of `F`.
* `CategoryTheory.Functor.LeftLinear.isLeftLinear_μₗUnitNatIso_hom`: the natural isomorphism is
  left-linear.
* `CategoryTheory.Functor.LeftLinear.μₗUnitNatIso_hom_naturality`: it is natural in `F`.
* `CategoryTheory.Functor.RightLinear.μᵣUnitIso_tensor_hom` and
  `CategoryTheory.Functor.RightLinear.actionHomLeft_app_comp_μᵣUnitIso_hom`: the right-sided
  tensor formula and naturality in transformations commuting with the right lineators.
* `CategoryTheory.Functor.LeftLinear.isLeftLinear_curriedAction_flip_map`: a morphism `m ⟶ m'`
  induces a left-linear transformation from `c ↦ c ⊙ₗ m` to `c ↦ c ⊙ₗ m'`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12.
-/

public section

namespace CategoryTheory.Functor.LeftLinear

open MonoidalCategory MonoidalLeftAction LaxLeftLinear OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]

section

variable (F : C ⥤ D) [F.LeftLinear C]

/-- The lineator at the unit, `c ⊙ₗ F 𝟙 ≅ F (c ⊗ 𝟙) ≅ F c`. -/
def μₗUnitIso (c : C) : c ⊙ₗ F.obj (𝟙_ C) ≅ F.obj c :=
  μₗIso F c (𝟙_ C) ≪≫ F.mapIso (ρ_ c)

/-- The forward map of `μₗUnitIso` is the lineator followed by the right unitor. -/
theorem μₗUnitIso_hom (c : C) :
    (μₗUnitIso F c).hom = μₗ F c (𝟙_ C) ≫ F.map (ρ_ c).hom := (rfl)

/-- The inverse of `μₗUnitIso` is the inverse right unitor followed by the oplax lineator. -/
theorem μₗUnitIso_inv (c : C) :
    (μₗUnitIso F c).inv = F.map (ρ_ c).inv ≫ δₗ F c (𝟙_ C) := (rfl)

/-- At the unit, `μₗUnitIso` is the unitor of the action. -/
@[simp]
theorem μₗUnitIso_unit_hom : (μₗUnitIso F (𝟙_ C)).hom = (λₗ (F.obj (𝟙_ C))).hom := by
  rw [μₗUnitIso_hom, ← unitors_equal]
  exact (μₗ_unitality F (𝟙_ C)).symm

/-- At the unit, the inverse of `μₗUnitIso` is the inverse unitor of the action. -/
@[simp]
theorem μₗUnitIso_unit_inv : (μₗUnitIso F (𝟙_ C)).inv = (λₗ (F.obj (𝟙_ C))).inv :=
  Iso.inv_eq_inv _ _ |>.2 (μₗUnitIso_unit_hom F)

/-- The isomorphisms `μₗUnitIso` are natural in the acting object. -/
@[reassoc (attr := simp)]
theorem μₗUnitIso_hom_naturality {c c' : C} (f : c ⟶ c') :
    f ⊵ₗ F.obj (𝟙_ C) ≫ (μₗUnitIso F c').hom = (μₗUnitIso F c).hom ≫ F.map f := by
  have h : F.map (f ⊵ₗ 𝟙_ C) ≫ F.map (ρ_ c').hom = F.map (ρ_ c).hom ≫ F.map f :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (rightUnitor_naturality f)).trans (F.map_comp _ _))
  rw [μₗUnitIso_hom, μₗUnitIso_hom, μₗ_naturality_left_assoc, h, Category.assoc]

/-- The inverses of the isomorphisms `μₗUnitIso` are natural in the acting object. -/
@[reassoc (attr := simp)]
theorem μₗUnitIso_inv_naturality {c c' : C} (f : c ⟶ c') :
    F.map f ≫ (μₗUnitIso F c').inv = (μₗUnitIso F c).inv ≫ f ⊵ₗ F.obj (𝟙_ C) := by
  rw [Iso.comp_inv_eq, Category.assoc, μₗUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- `μₗUnitIso` at a tensor product is computed by the lineators. -/
@[reassoc]
theorem μₗUnitIso_tensor_hom (c c' : C) :
    (μₗUnitIso F (c ⊗ c')).hom =
      (αₗ c c' (F.obj (𝟙_ C))).hom ≫ c ⊴ₗ (μₗUnitIso F c').hom ≫ μₗ F c c' := by
  have h : F.map (ρ_ (c ⊗ c')).hom =
      F.map (αₗ c c' (𝟙_ C)).hom ≫ F.map (c ⊴ₗ (ρ_ c').hom) :=
    (congrArg F.map (rightUnitor_tensor_hom c c')).trans (F.map_comp _ _)
  have h' : c ⊴ₗ F.map (ρ_ c').hom ≫ μₗ F c c' =
      μₗ F c (c' ⊙ₗ 𝟙_ C) ≫ F.map (c ⊴ₗ (ρ_ c').hom) :=
    μₗ_naturality_right F c (ρ_ c').hom
  rw [μₗUnitIso_hom, μₗUnitIso_hom, h, μₗ_associativity_assoc, ← h', actionHomRight_comp,
    Category.assoc]

variable {F} in
/-- The isomorphisms `μₗUnitIso` are natural in the left-linear functor. -/
@[reassoc (attr := simp)]
theorem actionHomRight_app_comp_μₗUnitIso_hom {G : C ⥤ D} [G.LeftLinear C] (τ : F ⟶ G)
    [NatTrans.IsLeftLinear τ C] (c : C) :
    c ⊴ₗ τ.app (𝟙_ C) ≫ (μₗUnitIso G c).hom = (μₗUnitIso F c).hom ≫ τ.app c := by
  rw [μₗUnitIso_hom, μₗUnitIso_hom, ← NatTrans.IsLeftLinear.μₗ_comp_app_assoc τ c (𝟙_ C),
    Category.assoc]
  exact congrArg (μₗ F c (𝟙_ C) ≫ ·) (τ.naturality (ρ_ c).hom).symm

variable {F} in
/-- The inverses of the isomorphisms `μₗUnitIso` are natural in the left-linear functor. -/
@[reassoc (attr := simp)]
theorem app_comp_μₗUnitIso_inv {G : C ⥤ D} [G.LeftLinear C] (τ : F ⟶ G)
    [NatTrans.IsLeftLinear τ C] (c : C) :
    τ.app c ≫ (μₗUnitIso G c).inv = (μₗUnitIso F c).inv ≫ c ⊴ₗ τ.app (𝟙_ C) := by
  rw [Iso.comp_inv_eq, Category.assoc, actionHomRight_app_comp_μₗUnitIso_hom,
    Iso.inv_hom_id_assoc]

/-- A left-linear functor out of the regular module category is the action on its value at the
unit, `c ↦ c ⊙ₗ F 𝟙`, through the lineators at the unit. -/
def μₗUnitNatIso : actionRight C (F.obj (𝟙_ C)) ≅ F :=
  NatIso.ofComponents (μₗUnitIso F) fun f ↦ μₗUnitIso_hom_naturality F f

/-- The components of `μₗUnitNatIso` are those of `μₗUnitIso`. -/
@[simp]
theorem μₗUnitNatIso_hom_app (c : C) :
    (μₗUnitNatIso F).hom.app c = (μₗUnitIso F c).hom := (rfl)

/-- The inverse components of `μₗUnitNatIso` are those of `μₗUnitIso`. -/
@[simp]
theorem μₗUnitNatIso_inv_app (c : C) :
    (μₗUnitNatIso F).inv.app c = (μₗUnitIso F c).inv := (rfl)

/-- The identification of `F` with the action on `F 𝟙` is left-linear, for the lineators
`MonoidalLeftAction.actionRightLeftLinear` of `c ↦ c ⊙ₗ F 𝟙`. -/
theorem isLeftLinear_μₗUnitNatIso_hom :
    letI := actionRightLeftLinear (C := C) (F.obj (𝟙_ C))
    NatTrans.IsLeftLinear (μₗUnitNatIso F).hom C := by
  let := actionRightLeftLinear (C := C) (F.obj (𝟙_ C))
  refine ⟨fun c c' ↦ ?_⟩
  rw [actionRightLeftLinear_μₗ, μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
  exact (Iso.inv_comp_eq _).2 (μₗUnitIso_tensor_hom F c c')

end

/-- For the functor `c ↦ c ⊙ₗ m` with the lineators `MonoidalLeftAction.actionRightLeftLinear`,
`μₗUnitIso` is the action of `c` on the unitor `𝟙 ⊙ₗ m ≅ m`. -/
@[simp]
theorem μₗUnitIso_actionRight_hom (m : D) (c : C) :
    letI := actionRightLeftLinear (C := C) m
    (μₗUnitIso (actionRight C m) c).hom = c ⊴ₗ (λₗ m).hom := by
  rw [μₗUnitIso_hom, actionRightLeftLinear_μₗ]
  -- By definition, the functor `actionRight C m` sends a morphism `f` to `f ⊵ₗ m`.
  change (αₗ c (𝟙_ C) m).inv ≫ (ρ_ c).hom ⊵ₗ m = c ⊴ₗ (λₗ m).hom
  simp

/-- For the functor `c ↦ c ⊙ₗ m` with the lineators `MonoidalLeftAction.actionRightLeftLinear`,
the inverse of `μₗUnitIso` is the action of `c` on the inverse unitor `m ≅ 𝟙 ⊙ₗ m`. -/
@[simp]
theorem μₗUnitIso_actionRight_inv (m : D) (c : C) :
    letI := actionRightLeftLinear (C := C) m
    (μₗUnitIso (actionRight C m) c).inv = c ⊴ₗ (λₗ m).inv := by
  let := actionRightLeftLinear (C := C) m
  refine Iso.inv_ext ?_
  rw [μₗUnitIso_actionRight_hom]
  exact actionHomRight_hom_inv c (λₗ m)

/-- For a morphism `f : m ⟶ m'`, the natural transformation `c ⊴ₗ f` from `c ↦ c ⊙ₗ m` to
`c ↦ c ⊙ₗ m'` is left-linear, for the lineators `MonoidalLeftAction.actionRightLeftLinear`. -/
theorem isLeftLinear_curriedAction_flip_map {m m' : D} (f : m ⟶ m') :
    letI := actionRightLeftLinear (C := C) m
    letI := actionRightLeftLinear (C := C) m'
    NatTrans.IsLeftLinear ((curriedAction C D).flip.map f) C := by
  let := actionRightLeftLinear (C := C) m
  let := actionRightLeftLinear (C := C) m'
  refine ⟨fun c d ↦ ?_⟩
  rw [actionRightLeftLinear_μₗ, actionRightLeftLinear_μₗ]
  -- By definition, `(curriedAction C D).flip.map f` has the component `c ⊴ₗ f` at `c`.
  change (αₗ c d m).inv ≫ (c ⊗ d) ⊴ₗ f = c ⊴ₗ d ⊴ₗ f ≫ (αₗ c d m').inv
  simp

/-- The identification of `F` with the action on `F 𝟙` is natural in `F`. -/
@[reassoc]
theorem μₗUnitNatIso_hom_naturality {F G : C ⥤ D} [F.LeftLinear C] [G.LeftLinear C] (τ : F ⟶ G)
    [NatTrans.IsLeftLinear τ C] :
    (curriedAction C D).flip.map (τ.app (𝟙_ C)) ≫ (μₗUnitNatIso G).hom =
      (μₗUnitNatIso F).hom ≫ τ := by
  ext c
  rw [NatTrans.comp_app, NatTrans.comp_app, μₗUnitNatIso_hom_app, μₗUnitNatIso_hom_app]
  exact actionHomRight_app_comp_μₗUnitIso_hom τ c

/-! ### The action of `C` on itself

For the tensor product action of `C` on itself, `simp` rewrites `f ⊵ₗ X` to `f ▷ X` and `X ⊴ₗ f`
to `X ◁ f`. The two naturality lemmas whose left sides contain these morphisms are restated in this
form. -/

section SelfAction

variable {F G : C ⥤ C} [F.LeftLinear C] [G.LeftLinear C]

variable (F) in
/-- `μₗUnitIso_hom_naturality` for the action of `C` on itself, restated with `▷`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_comp_μₗUnitIso_hom {c c' : C} (f : c ⟶ c') :
    f ▷ F.obj (𝟙_ C) ≫ (μₗUnitIso F c').hom = (μₗUnitIso F c).hom ≫ F.map f :=
  μₗUnitIso_hom_naturality F f

/-- `actionHomRight_app_comp_μₗUnitIso_hom` for the action of `C` on itself, restated with `◁`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_app_comp_μₗUnitIso_hom (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] (c : C) :
    c ◁ τ.app (𝟙_ C) ≫ (μₗUnitIso G c).hom = (μₗUnitIso F c).hom ≫ τ.app c :=
  actionHomRight_app_comp_μₗUnitIso_hom τ c

end SelfAction

end CategoryTheory.Functor.LeftLinear

namespace CategoryTheory.Functor.RightLinear

open MonoidalCategory MonoidalRightAction LaxRightLinear OplaxRightLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalRightAction C D]

section

variable (F : C ⥤ D) [F.RightLinear C]

/-- The right lineator at the unit, `F 𝟙 ⊙ᵣ c ≅ F (𝟙 ⊗ c) ≅ F c`. -/
def μᵣUnitIso (c : C) : F.obj (𝟙_ C) ⊙ᵣ c ≅ F.obj c :=
  μᵣIso F (𝟙_ C) c ≪≫ F.mapIso (λ_ c)

/-- The forward map of `μᵣUnitIso` is the lineator followed by the left unitor. -/
theorem μᵣUnitIso_hom (c : C) :
    (μᵣUnitIso F c).hom = μᵣ F (𝟙_ C) c ≫ F.map (λ_ c).hom := (rfl)

/-- The inverse of `μᵣUnitIso` is the inverse left unitor followed by the oplax lineator. -/
theorem μᵣUnitIso_inv (c : C) :
    (μᵣUnitIso F c).inv = F.map (λ_ c).inv ≫ δᵣ F (𝟙_ C) c := (rfl)

/-- At the unit, `μᵣUnitIso` is the unitor of the action. -/
@[simp]
theorem μᵣUnitIso_unit_hom : (μᵣUnitIso F (𝟙_ C)).hom = (ρᵣ (F.obj (𝟙_ C))).hom := by
  rw [μᵣUnitIso_hom, unitors_equal]
  exact (μᵣ_unitality F (𝟙_ C)).symm

/-- At the unit, the inverse of `μᵣUnitIso` is the inverse unitor of the action. -/
@[simp]
theorem μᵣUnitIso_unit_inv : (μᵣUnitIso F (𝟙_ C)).inv = (ρᵣ (F.obj (𝟙_ C))).inv :=
  Iso.inv_eq_inv _ _ |>.2 (μᵣUnitIso_unit_hom F)

/-- The isomorphisms `μᵣUnitIso` are natural in the acting object. -/
@[reassoc (attr := simp)]
theorem μᵣUnitIso_hom_naturality {c c' : C} (f : c ⟶ c') :
    F.obj (𝟙_ C) ⊴ᵣ f ≫ (μᵣUnitIso F c').hom = (μᵣUnitIso F c).hom ≫ F.map f := by
  have h : F.map (𝟙_ C ⊴ᵣ f) ≫ F.map (λ_ c').hom = F.map (λ_ c).hom ≫ F.map f :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (leftUnitor_naturality f)).trans (F.map_comp _ _))
  rw [μᵣUnitIso_hom, μᵣUnitIso_hom, μᵣ_naturality_right_assoc, h, Category.assoc]

/-- The inverses of the isomorphisms `μᵣUnitIso` are natural in the acting object. -/
@[reassoc (attr := simp)]
theorem μᵣUnitIso_inv_naturality {c c' : C} (f : c ⟶ c') :
    F.map f ≫ (μᵣUnitIso F c').inv = (μᵣUnitIso F c).inv ≫ F.obj (𝟙_ C) ⊴ᵣ f := by
  rw [Iso.comp_inv_eq, Category.assoc, μᵣUnitIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- `μᵣUnitIso` at a tensor product is computed by the lineators. -/
@[reassoc]
theorem μᵣUnitIso_tensor_hom (c c' : C) :
    (μᵣUnitIso F (c ⊗ c')).hom =
      (αᵣ (F.obj (𝟙_ C)) c c').hom ≫ (μᵣUnitIso F c).hom ⊵ᵣ c' ≫ μᵣ F c c' := by
  rw [μᵣUnitIso_hom, μᵣUnitIso_hom]
  dsimp only [selfRightAction_actionObj]
  rw [leftUnitor_tensor_hom, Functor.map_comp, ← selfRightAction_actionAssocIso_hom,
    μᵣ_associativity_assoc, comp_actionHomLeft, Category.assoc, μᵣ_naturality_left]
  simp only [selfRightAction_actionObj, selfRightAction_actionHomLeft]

variable {F} in
/-- The isomorphisms `μᵣUnitIso` are natural in transformations commuting with the right
lineators. -/
@[reassoc]
theorem actionHomLeft_app_comp_μᵣUnitIso_hom {G : C ⥤ D} [G.RightLinear C] (τ : F ⟶ G)
    (h : ∀ m d : C, μᵣ F m d ≫ τ.app (m ⊗ d) = τ.app m ⊵ᵣ d ≫ μᵣ G m d) (c : C) :
    τ.app (𝟙_ C) ⊵ᵣ c ≫ (μᵣUnitIso G c).hom = (μᵣUnitIso F c).hom ≫ τ.app c := by
  rw [μᵣUnitIso_hom, μᵣUnitIso_hom, ← reassoc_of% (h (𝟙_ C) c), Category.assoc]
  exact congrArg (μᵣ F (𝟙_ C) c ≫ ·) (τ.naturality (λ_ c).hom).symm

end

end CategoryTheory.Functor.RightLinear

namespace CategoryTheory.Functor.RightLinear

open MonoidalCategory

/-! ### The action of `C` on itself

For the tensor product action of `C` on itself, `simp` rewrites `X ⊴ᵣ f` to `X ◁ f`. The
naturality lemma whose left side contains this morphism is restated in this form. -/

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- `μᵣUnitIso_hom_naturality` for the action of `C` on itself, restated with `◁`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_comp_μᵣUnitIso_hom (F : C ⥤ C) [F.RightLinear C] {c c' : C} (f : c ⟶ c') :
    F.obj (𝟙_ C) ◁ f ≫ (μᵣUnitIso F c').hom = (μᵣUnitIso F c).hom ≫ F.map f :=
  μᵣUnitIso_hom_naturality F f

end CategoryTheory.Functor.RightLinear
