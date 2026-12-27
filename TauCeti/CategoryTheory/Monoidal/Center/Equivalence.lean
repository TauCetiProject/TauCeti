/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Functoriality
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Transporting the Drinfeld centre along a monoidal equivalence

Let `e : C ≌ D` be an equivalence with strong monoidal forward functor. Its tensorators carry a
half-braiding on `X` to a half-braiding relative to `e.functor` on `e.functor.obj X`
(`CategoryTheory.HalfBraiding.map`), monoidally (`CategoryTheory.Functor.RelativeCenter.ofCenter`).
This file turns a half-braiding `b` relative to `e.functor` on `Y : D` into a half-braiding
on `Y`, with components `Y ⊗ V ≅ Y ⊗ e.functor.obj (e.inverse.obj V) ≅ ... ≅ V ⊗ Y` obtained by
conjugating `b` at `e.inverse.obj V` with the counit of `e`
(`CategoryTheory.Functor.RelativeHalfBraiding.toHalfBraiding`), and assembles a monoidal functor
`CategoryTheory.Functor.RelativeCenter.toCenterOfEquivalence e` from the centre of `e.functor` to
the Drinfeld centre of `D`.

The composite `CategoryTheory.Equivalence.mapCenterFunctor e : Center C ⥤ Center D` is a braided
monoidal functor and an equivalence of categories: it is faithful and full because `e.functor` is,
and every object `Z` of `Center D` is isomorphic to the image of `e.inverse.obj Z.1` with the
half-braiding pulled back from `Z` along the counit (`CategoryTheory.HalfBraiding.ofIso` and
`CategoryTheory.HalfBraiding.comap`). The resulting equivalence is
`CategoryTheory.Equivalence.mapCenter e`.

## Main declarations

* `CategoryTheory.Functor.RelativeHalfBraiding.toHalfBraiding`: a half-braiding relative to
  `e.functor` as a half-braiding;
* `CategoryTheory.Functor.RelativeCenter.toCenterOfEquivalence`: the monoidal functor
  `Z(e.functor) ⥤ Center D`;
* `CategoryTheory.Equivalence.mapCenterFunctor`: the braided monoidal functor `Center C ⥤ Center D`,
  with `CategoryTheory.Equivalence.mapCenterFunctor_obj_snd_β_hom` and
  `CategoryTheory.Equivalence.mapCenterFunctor_obj_snd_β_inv` computing its half-braidings;
* `CategoryTheory.Equivalence.mapCenterFunctorCompForgetIso`: the monoidal comparison of
  `mapCenterFunctor e ⋙ forget D` with `forget C ⋙ e.functor`, with identity components;
* `CategoryTheory.Equivalence.mapCenter`: the equivalence `Center C ≌ Center D`;
* `CategoryTheory.Equivalence.mapCenterFunctorReflIso` and
  `CategoryTheory.Equivalence.mapCenterFunctorTransIso`: transport respects identity and
  composition, up to isomorphisms with identity components;
  both rest on `CategoryTheory.HalfBraiding.β_hom_eq_of_essSurj`;
* `CategoryTheory.Equivalence.mapCenterFunctorIsoOfIso`: monoidally isomorphic equivalences give
  isomorphic transports;
* `CategoryTheory.Equivalence.mapCenterFunctorTransIso_assoc`,
  `CategoryTheory.Equivalence.mapCenterFunctorTransIso_refl_left` and
  `CategoryTheory.Equivalence.mapCenterFunctorTransIso_refl_right`: the comparisons satisfy the
  associativity and unit coherence laws, against the functor associator and unitors;
* `CategoryTheory.Equivalence.mapCenterFunctor_mapRightDualIso_hom_f`: for rigid `C` and `D`, the
  comparison `(mapCenterFunctor e).obj Xᘁ ≅ ((mapCenterFunctor e).obj X)ᘁ` of the monoidal functor
  `mapCenterFunctor e` with right duals is computed by that of `e.functor`;
* `CategoryTheory.Equivalence.ofBraidedCompMapCenterFunctorIso`: for a braided equivalence,
  the transport of the lift `Center.ofBraided` is the lift of the target.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 7.13.1 and Proposition 8.5.1. Their half-braiding convention is inverse to
  Mathlib's, so their braiding (8.15) corresponds to the reverse of Mathlib's braiding.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Center Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor.RelativeHalfBraiding

section
variable {D : Type*} [Category D] [MonoidalCategory D]
private theorem aux_exchange {Y V W A B : D} (a : V ⟶ A) (a' : W ⟶ B) (c : A ⟶ V) (c' : B ⟶ W)
    (β₁ : Y ⊗ A ⟶ A ⊗ Y) (β₂ : Y ⊗ B ⟶ B ⊗ Y) :
    Y ◁ a ▷ W ≫ Y ◁ A ◁ a' ≫ (α_ Y A B).inv ≫ β₁ ▷ B ≫ (α_ A Y B).hom ≫ A ◁ β₂ ≫
        (α_ A B Y).inv ≫ c ▷ B ▷ Y ≫ (V ◁ c') ▷ Y =
      (α_ Y V W).inv ≫ (Y ◁ a) ▷ W ≫ β₁ ▷ W ≫ c ▷ Y ▷ W ≫ (α_ V Y W).hom ≫ V ◁ Y ◁ a' ≫
        V ◁ β₂ ≫ V ◁ c' ▷ Y ≫ (α_ V W Y).inv := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← associator_naturality_left_assoc,
    ← associator_inv_naturality_middle]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private theorem aux_tensor {X Y A V : D} (ε : A ≅ V) (bX : X ⊗ A ⟶ A ⊗ X) (bY : Y ⊗ A ⟶ A ⊗ Y) :
    (X ⊗ Y) ◁ ε.inv ≫ (α_ X Y A).hom ≫ X ◁ bY ≫ (α_ X A Y).inv ≫ bX ▷ Y ≫ (α_ A X Y).hom ≫
        ε.hom ▷ (X ⊗ Y) =
      (α_ X Y V).hom ≫ X ◁ (Y ◁ ε.inv ≫ bY ≫ ε.hom ▷ Y) ≫ (α_ X V Y).inv ≫
        (X ◁ ε.inv ≫ bX ≫ ε.hom ▷ X) ▷ Y ≫ (α_ V X Y).hom := by
  rw [associator_naturality_right_assoc, ← associator_naturality_left]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (X ◁ ε.hom),
    MonoidalCategory.whiskerLeft_hom_inv_assoc, comp_whiskerRight_assoc]

end

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal]
variable {Y : D} (b : e.functor.RelativeHalfBraiding Y)

/-- The components of `toHalfBraiding`: `Y ◁ ε⁻¹`, then `b` at `e.inverse.obj V`, then `ε ▷ Y`,
for the counit `ε` of `e`. -/
private def toHalfBraidingβ (V : D) : Y ⊗ V ≅ V ⊗ Y :=
  whiskerLeftIso Y (e.counitIso.app V).symm ≪≫ b.β (e.inverse.obj V) ≪≫
    whiskerRightIso (e.counitIso.app V) Y

/-- Naturality of the components of `toHalfBraiding`. -/
private theorem toHalfBraidingβ_naturality {V W : D} (f : V ⟶ W) :
    Y ◁ f ≫ (toHalfBraidingβ e b W).hom = (toHalfBraidingβ e b V).hom ≫ f ▷ Y := by
  simp only [toHalfBraidingβ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    whiskerRightIso_hom, Iso.app_hom, Category.assoc]
  have h1 : f ≫ e.counitIso.inv.app W = e.counitIso.inv.app V ≫ e.functor.map (e.inverse.map f) :=
    (e.counitIso.inv.naturality f)
  have h2 : e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app W = e.counitIso.hom.app V ≫ f :=
    e.counitIso.hom.naturality f
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1, MonoidalCategory.whiskerLeft_comp_assoc,
    b.naturality_assoc, ← comp_whiskerRight, h2, comp_whiskerRight]

/-- Monoidality of the components of `toHalfBraiding`. -/
private theorem toHalfBraidingβ_monoidal (V W : D) :
    (toHalfBraidingβ e b (V ⊗ W)).hom = (α_ _ _ _).inv ≫ (toHalfBraidingβ e b V).hom ▷ W ≫
      (α_ _ _ _).hom ≫ V ◁ (toHalfBraidingβ e b W).hom ≫ (α_ _ _ _).inv := by
  let := e.inverseMonoidal
  simp only [toHalfBraidingβ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    whiskerRightIso_hom, Iso.app_hom]
  have hε := NatTrans.IsMonoidal.tensor (τ := e.counitIso.inv) V W
  simp only [Functor.LaxMonoidal.id_μ, Functor.LaxMonoidal.comp_μ, Category.id_comp] at hε
  rw [hε, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, b.naturality_assoc, b.monoidal_assoc]
  have hc : e.functor.map (μ e.inverse V W) ≫ e.counitIso.hom.app (V ⊗ W) =
      δ e.functor _ _ ≫ (e.counitIso.hom.app V ⊗ₘ e.counitIso.hom.app W) :=
    e.functor_map_μ_inverse_comp_counit_app_tensor V W
  rw [← comp_whiskerRight, ← comp_whiskerRight, hc, Functor.Monoidal.μ_δ_assoc]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  exact aux_exchange _ _ _ _ _ _

/-- The half-braiding on `Y` induced by a half-braiding relative to `e.functor`. -/
def toHalfBraiding : HalfBraiding Y where
  β := toHalfBraidingβ e b
  monoidal := toHalfBraidingβ_monoidal e b
  naturality := toHalfBraidingβ_naturality e b

/-- The forward component is the relative half-braiding conjugated by the counit. -/
@[simp]
lemma toHalfBraiding_β_hom (V : D) :
    ((b.toHalfBraiding e).β V).hom =
      Y ◁ e.counitIso.inv.app V ≫ (b.β (e.inverse.obj V)).hom ≫ e.counitIso.hom.app V ▷ Y := by
  simp [toHalfBraiding, toHalfBraidingβ]

/-- The inverse component is the inverse relative half-braiding conjugated by the counit. -/
@[simp]
lemma toHalfBraiding_β_inv (V : D) :
    ((b.toHalfBraiding e).β V).inv =
      e.counitIso.inv.app V ▷ Y ≫ (b.β (e.inverse.obj V)).inv ≫ Y ◁ e.counitIso.hom.app V := by
  simp [toHalfBraiding, toHalfBraidingβ]

/-- `toHalfBraiding` of a tensor product of relative half-braidings is the tensor product of the
half-braidings. -/
theorem toHalfBraiding_tensor_β_hom {X : D} (bX : e.functor.RelativeHalfBraiding X) (V : D) :
    (((bX.tensor b).toHalfBraiding e).β V).hom =
      (α_ X Y V).hom ≫ X ◁ ((b.toHalfBraiding e).β V).hom ≫ (α_ X V Y).inv ≫
        ((bX.toHalfBraiding e).β V).hom ▷ Y ≫ (α_ V X Y).hom := by
  simp only [toHalfBraiding, toHalfBraidingβ, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, tensor_β_hom, Category.assoc]
  exact aux_tensor (e.counitIso.app V) _ _

/-- `toHalfBraiding` of the unit relative half-braiding is given by the unitors. -/
theorem toHalfBraiding_tensorUnit_β_hom (V : D) :
    (((tensorUnit e.functor).toHalfBraiding e).β V).hom = (λ_ V).hom ≫ (ρ_ V).inv := by
  simp only [toHalfBraiding, toHalfBraidingβ, tensorUnit_β_hom, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Category.assoc, Functor.comp_obj,
    Functor.id_obj]
  rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id_app]
  simp

end CategoryTheory.Functor.RelativeHalfBraiding

namespace CategoryTheory.HalfBraiding

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal]

/-- At an object in the image of `e.functor`, the transported half-braiding is the image of the
original one, conjugated by the tensorators. -/
theorem toHalfBraiding_map_β_hom_functor_obj {A : C} (b : HalfBraiding A) (Y : C) :
    (((b.map e.functor).toHalfBraiding e).β (e.functor.obj Y)).hom =
      μ e.functor A Y ≫ e.functor.map (b.β Y).hom ≫ δ e.functor Y A := by
  simp only [Functor.RelativeHalfBraiding.toHalfBraiding_β_hom, HalfBraiding.map_β_hom,
    Category.assoc]
  rw [e.counitInv_app_functor]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [μ_natural_right_assoc, ← e.functor.map_comp_assoc, b.naturality,
    e.functor.map_comp_assoc, ← δ_natural_left_assoc, ← comp_whiskerRight, e.functor_unit_comp,
    id_whiskerRight, Category.comp_id]

/-- Transporting `comap e.functor c` back along `e` recovers `c`. -/
theorem toHalfBraiding_map_comap_β_hom {A : C} (c : HalfBraiding (e.functor.obj A)) (V : D) :
    ((((comap e.functor c).map e.functor).toHalfBraiding e).β V).hom = (c.β V).hom := by
  rw [Functor.RelativeHalfBraiding.toHalfBraiding_β_hom, HalfBraiding.map_β_hom,
    HalfBraiding.map_comap_β_hom]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← c.naturality, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  simp

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Functor.RelativeCenter

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal]

/-- The functor from the centre of `e.functor` to the Drinfeld centre of `D`. -/
@[expose]
def toCenterOfEquivalence : e.functor.RelativeCenter ⥤ Center D where
  obj X := ⟨X.obj, X.halfBraiding.toHalfBraiding e⟩
  map f := ⟨f.f, fun V ↦ by
    simp only [RelativeHalfBraiding.toHalfBraiding_β_hom, Category.assoc]
    rw [← whisker_exchange_assoc]
    simp only [Functor.comp_obj]
    rw [f.comm_assoc, whisker_exchange]
    dsimp only [Functor.id_obj]⟩

-- See the `Center.id_*` helper comment for the unfolding behind the `exact` terms below.
instance : (toCenterOfEquivalence e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Center.mkIso (Iso.refl _) fun V ↦
          Center.id_whiskerRight_comp_eq (RelativeHalfBraiding.toHalfBraiding_tensorUnit_β_hom e V)
      μIso X Y := Center.mkIso (Iso.refl _) fun V ↦
        Center.id_whiskerRight_comp_eq
          (RelativeHalfBraiding.toHalfBraiding_tensor_β_hom e Y.halfBraiding X.halfBraiding V)
      μIso_hom_natural_left _ _ := by
        ext
        -- The CoreMonoidal mkIso tensorator reduces to an identity after projection.
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right _ _ := by
        ext
        -- The CoreMonoidal mkIso tensorator reduces to an identity after projection.
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by ext; exact Center.id_associativity X.obj Y.obj Z.obj
      left_unitality X := by ext; exact Center.id_left_unitality X.obj
      right_unitality X := by ext; exact Center.id_right_unitality X.obj }

/-- The functor retains the underlying object. -/
@[simp]
lemma toCenterOfEquivalence_obj_fst (X : e.functor.RelativeCenter) :
    ((toCenterOfEquivalence e).obj X).1 = X.obj := (rfl)

/-- The functor extends the relative half-braiding. -/
@[simp]
lemma toCenterOfEquivalence_obj_snd (X : e.functor.RelativeCenter) :
    ((toCenterOfEquivalence e).obj X).2 = X.halfBraiding.toHalfBraiding e := (rfl)

/-- The functor retains the underlying morphism. -/
@[simp]
lemma toCenterOfEquivalence_map_f {X Y : e.functor.RelativeCenter} (f : X ⟶ Y) :
    ((toCenterOfEquivalence e).map f).f = f.f := (rfl)

/-- The unit comparison has identity underlying morphism. -/
@[simp]
lemma toCenterOfEquivalence_ε_f :
    (ε (toCenterOfEquivalence e)).f = 𝟙 (𝟙_ D) := (rfl)

/-- The inverse unit comparison has identity underlying morphism. -/
@[simp]
lemma toCenterOfEquivalence_η_f :
    (η (toCenterOfEquivalence e)).f = 𝟙 (𝟙_ D) := (rfl)

/-- The tensor comparison has identity underlying morphism. -/
@[simp]
lemma toCenterOfEquivalence_μ_f (X Y : e.functor.RelativeCenter) :
    (μ (toCenterOfEquivalence e) X Y).f = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

/-- The inverse tensor comparison has identity underlying morphism. -/
@[simp]
lemma toCenterOfEquivalence_δ_f (X Y : e.functor.RelativeCenter) :
    (δ (toCenterOfEquivalence e) X Y).f = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

end CategoryTheory.Functor.RelativeCenter

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal]

/-- The transport of the Drinfeld centre along a monoidal equivalence `e : C ≌ D`. -/
@[expose]
def mapCenterFunctor : Center C ⥤ Center D :=
  Functor.RelativeCenter.ofCenter e.functor ⋙ Functor.RelativeCenter.toCenterOfEquivalence e

variable {e}

/-- The underlying object of `(mapCenterFunctor e).obj X`. -/
@[simp]
lemma mapCenterFunctor_obj_fst (X : Center C) :
    ((mapCenterFunctor e).obj X).1 = e.functor.obj X.1 := (rfl)

/-- The underlying morphism of `(mapCenterFunctor e).map f`. -/
@[simp]
lemma mapCenterFunctor_map_f {X Y : Center C} (f : X ⟶ Y) :
    ((mapCenterFunctor e).map f).f = e.functor.map f.f :=
  rfl

/-- The transported half-braiding at `V` conjugates `e.functor.map (X.2.β (e.inverse.obj V))` by
the tensorators of `e.functor` and the counit of `e`. -/
lemma mapCenterFunctor_obj_snd_β_hom (X : Center C) (V : D) :
    (((mapCenterFunctor e).obj X).2.β V).hom =
      e.functor.obj X.1 ◁ e.counitIso.inv.app V ≫ μ e.functor X.1 (e.inverse.obj V) ≫
        e.functor.map (X.2.β (e.inverse.obj V)).hom ≫ δ e.functor (e.inverse.obj V) X.1 ≫
          e.counitIso.hom.app V ▷ e.functor.obj X.1 := by
  simp only [mapCenterFunctor, Functor.comp_obj,
    Functor.RelativeCenter.toCenterOfEquivalence_obj_snd,
    Functor.RelativeHalfBraiding.toHalfBraiding_β_hom, Functor.RelativeCenter.ofCenter_obj_obj,
    Functor.RelativeCenter.ofCenter_obj_halfBraiding, HalfBraiding.map_β_hom, Category.assoc,
    Functor.id_obj]
  -- The counit is written with the identity functor on its codomain.
  rfl

/-- The inverse transported half-braiding at `V` conjugates
`e.functor.map (X.2.β (e.inverse.obj V)).inv` by the tensorators of `e.functor` and the counit
of `e`. -/
lemma mapCenterFunctor_obj_snd_β_inv (X : Center C) (V : D) :
    (((mapCenterFunctor e).obj X).2.β V).inv =
      e.counitIso.inv.app V ▷ e.functor.obj X.1 ≫ μ e.functor (e.inverse.obj V) X.1 ≫
        e.functor.map (X.2.β (e.inverse.obj V)).inv ≫ δ e.functor X.1 (e.inverse.obj V) ≫
          e.functor.obj X.1 ◁ e.counitIso.hom.app V := by
  simp only [mapCenterFunctor, Functor.comp_obj,
    Functor.RelativeCenter.toCenterOfEquivalence_obj_snd,
    Functor.RelativeHalfBraiding.toHalfBraiding_β_inv, Functor.RelativeCenter.ofCenter_obj_obj,
    Functor.RelativeCenter.ofCenter_obj_halfBraiding, HalfBraiding.map_β_inv, Category.assoc,
    Functor.id_obj]
  -- The counit is written with the identity functor on its codomain.
  rfl

variable (e)

instance : (mapCenterFunctor e).Monoidal :=
  inferInstanceAs (Functor.RelativeCenter.ofCenter e.functor ⋙
    Functor.RelativeCenter.toCenterOfEquivalence e).Monoidal

/-- Over an object in the image of the equivalence, transport conjugates the image of the
half-braiding by the forward tensorators. -/
theorem mapCenterFunctor_obj_snd_β_hom_functor_obj (X : Center C) (U : C) :
    (((mapCenterFunctor e).obj X).2.β (e.functor.obj U)).hom =
      μ e.functor X.1 U ≫ e.functor.map (X.2.β U).hom ≫ δ e.functor U X.1 := by
  exact HalfBraiding.toHalfBraiding_map_β_hom_functor_obj e X.2 U

/-- Over an object in the image of the equivalence, the inverse transported half-braiding
conjugates the image of the inverse half-braiding by the forward tensorators. -/
theorem mapCenterFunctor_obj_snd_β_inv_functor_obj (X : Center C) (U : C) :
    (((mapCenterFunctor e).obj X).2.β (e.functor.obj U)).inv =
      μ e.functor U X.1 ≫ e.functor.map (X.2.β U).inv ≫ δ e.functor X.1 U := by
  refine Iso.inv_ext ?_
  rw [mapCenterFunctor_obj_snd_β_hom_functor_obj]
  -- The transported object's underlying object is definitionally the forward image.
  change (μ e.functor X.1 U ≫ e.functor.map (X.2.β U).hom ≫ δ e.functor U X.1) ≫
      μ e.functor U X.1 ≫ e.functor.map (X.2.β U).inv ≫ δ e.functor X.1 U =
    𝟙 (e.functor.obj X.1 ⊗ e.functor.obj U)
  simp

/-- The tensorator of `mapCenterFunctor e` has underlying morphism that of `e.functor`. -/
@[simp]
lemma mapCenterFunctor_μ_f {e : C ≌ D} [e.functor.Monoidal]
    (X Y : Center C) :
    (μ (mapCenterFunctor e) X Y).f = μ e.functor X.1 Y.1 :=
  -- The composite monoidal structure reduces its toCenter tensorator to an identity.
  Category.id_comp _

/-- The unit comparison of centre transport projects to that of the forward functor. -/
@[simp]
lemma mapCenterFunctor_ε_f : (ε (mapCenterFunctor e)).f = ε e.functor :=
  -- The composite monoidal structure reduces its toCenter unit component to an identity.
  Category.id_comp _

/-- The inverse unit of `mapCenterFunctor e` has underlying morphism that of `e.functor`. -/
@[simp]
lemma mapCenterFunctor_η_f {e : C ≌ D} [e.functor.Monoidal] :
    (η (mapCenterFunctor e)).f = η e.functor :=
  -- The composite oplax structure reduces its toCenter inverse unit to an identity.
  Category.comp_id _

/-- The inverse tensor comparison projects to that of the forward functor. -/
@[simp]
lemma mapCenterFunctor_δ_f (X Y : Center C) :
    (δ (mapCenterFunctor e) X Y).f = δ e.functor X.1 Y.1 :=
  -- The composite oplax structure reduces its toCenter inverse tensorator to an identity.
  Category.comp_id _

instance : (mapCenterFunctor e).Braided where
  braided X Y := by
    ext
    simp only [comp_f, mapCenterFunctor_μ_f, mapCenterFunctor_map_f, braiding_hom_f']
    have h := mapCenterFunctor_obj_snd_β_hom_functor_obj e X Y.1
    -- The second transported object's underlying object is definitionally the forward image.
    change _ = (((mapCenterFunctor e).obj X).2.β (e.functor.obj Y.1)).hom ≫ _
    rw [h]
    -- Give simp a composition typed entirely in D after projecting the centre morphisms.
    let m := e.functor.map (X.2.β Y.1).hom
    let a := μ e.functor X.1 Y.1
    let d := δ e.functor Y.1 X.1
    let b := μ e.functor Y.1 X.1
    change a ≫ m = (a ≫ m ≫ d) ≫ b
    simp [a, m, d, b]

instance : (mapCenterFunctor e).Faithful where
  map_injective {X Y} f g h := by
    ext
    exact e.functor.map_injective (congrArg Hom.f h)

instance : (mapCenterFunctor e).Full where
  map_surjective {X Y} g := by
    refine ⟨⟨e.functor.preimage g.f,
      fun U ↦ HalfBraiding.comm_of_map_comm (F := e.functor) X.2 Y.2 _ U ?_⟩, ?_⟩
    · have hg := g.comm (e.functor.obj U)
      rw [mapCenterFunctor_obj_snd_β_hom_functor_obj,
        mapCenterFunctor_obj_snd_β_hom_functor_obj] at hg
      rw [e.functor.map_preimage g.f]
      exact hg
    · ext
      exact e.functor.map_preimage g.f

/-- Extending the relative image of a pulled-back half-braiding recovers the original component. -/
theorem mapCenterFunctor_obj_comap_β_hom {A : C} (c : HalfBraiding (e.functor.obj A)) (V : D) :
    (((mapCenterFunctor e).obj ⟨A, HalfBraiding.comap e.functor c⟩).2.β V).hom = (c.β V).hom := by
  exact HalfBraiding.toHalfBraiding_map_comap_β_hom e c V

/-- Extending the relative image of a pulled-back half-braiding recovers the original inverse
component. -/
theorem mapCenterFunctor_obj_comap_β_inv {A : C} (c : HalfBraiding (e.functor.obj A)) (V : D) :
    (((mapCenterFunctor e).obj ⟨A, HalfBraiding.comap e.functor c⟩).2.β V).inv = (c.β V).inv :=
  congrArg Iso.inv (Iso.ext (mapCenterFunctor_obj_comap_β_hom e c V))

instance : (mapCenterFunctor e).EssSurj where
  mem_essImage Z := by
    let ε : e.functor.obj (e.inverse.obj Z.1) ≅ Z.1 := e.counitIso.app Z.1
    let c' := HalfBraiding.ofIso ε Z.2
    refine ⟨⟨e.inverse.obj Z.1, HalfBraiding.comap e.functor c'⟩, ⟨?_⟩⟩
    refine Center.mkIso ε fun V ↦ ?_
    rw [mapCenterFunctor_obj_comap_β_hom]
    simp only [c', HalfBraiding.ofIso_β_hom]
    let a := ε.hom ▷ V
    let b := (Z.2.β V).hom
    -- After ofIso_β_hom, the only definitional changes are the local names a and b.
    change a ≫ b = (a ≫ b ≫ V ◁ ε.inv) ≫ V ◁ ε.hom
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]

instance : (mapCenterFunctor e).IsEquivalence where

/-- Transporting along `e` and forgetting half-braidings is forgetting them and applying
`e.functor`. -/
def mapCenterFunctorCompForgetIso : mapCenterFunctor e ⋙ forget D ≅ forget C ⋙ e.functor :=
  Iso.refl _

/-- The equivalence of Drinfeld centres induced by a monoidal equivalence. -/
-- Its forward objects must reduce in the public tensorator component statements below.
@[expose]
def mapCenter : Center C ≌ Center D := (mapCenterFunctor e).asEquivalence

/-- The forward functor of the centre equivalence is centre transport. -/
@[simp]
lemma mapCenter_functor : (mapCenter e).functor = mapCenterFunctor e := (rfl)

instance : (mapCenter e).functor.Monoidal :=
  inferInstanceAs (mapCenterFunctor e).Monoidal

instance : (mapCenter e).functor.Braided :=
  inferInstanceAs (mapCenterFunctor e).Braided

/-- The tensorator of the bundled centre equivalence projects to that of the forward functor. -/
@[simp]
lemma mapCenter_μ_f (X Y : Center C) :
    (μ (mapCenter e).functor X Y).f = μ e.functor X.1 Y.1 :=
  mapCenterFunctor_μ_f (e := e) X Y

/-- The unit of the bundled centre equivalence projects to that of the forward functor. -/
@[simp]
lemma mapCenter_ε_f : (ε (mapCenter e).functor).f = ε e.functor :=
  mapCenterFunctor_ε_f e

/-- The inverse tensorator of the bundled centre equivalence projects to the forward one. -/
@[simp]
lemma mapCenter_δ_f (X Y : Center C) :
    (δ (mapCenter e).functor X Y).f = δ e.functor X.1 Y.1 :=
  mapCenterFunctor_δ_f e X Y

/-- The inverse unit of the bundled centre equivalence projects to that of the forward functor. -/
@[simp]
lemma mapCenter_η_f : (η (mapCenter e).functor).f = η e.functor :=
  mapCenterFunctor_η_f (e := e)

/-- The forward component of the forgetful comparison is an identity. -/
@[simp]
lemma mapCenterFunctorCompForgetIso_hom_app (X : Center C) :
    (mapCenterFunctorCompForgetIso e).hom.app X = 𝟙 (e.functor.obj X.1) := (rfl)

/-- The inverse component of the forgetful comparison is an identity. -/
@[simp]
lemma mapCenterFunctorCompForgetIso_inv_app (X : Center C) :
    (mapCenterFunctorCompForgetIso e).inv.app X = 𝟙 (e.functor.obj X.1) := (rfl)

/-- The forgetful comparison is monoidal. -/
instance : NatTrans.IsMonoidal (mapCenterFunctorCompForgetIso e).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, forget_ε, mapCenterFunctorCompForgetIso_hom_app]
    -- Forgetting projects morphisms, and the centre unit lies over the unit of `C`.
    change (𝟙 (𝟙_ D) ≫ (ε (mapCenterFunctor e)).f) ≫ 𝟙 (e.functor.obj (𝟙_ C)) =
      ε e.functor ≫ e.functor.map (𝟙 (𝟙_ C))
    rw [mapCenterFunctor_ε_f, Functor.map_id]
    -- The identities are indexed by definitionally equal objects that `simp` cannot rewrite.
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  tensor X Y := by
    simp only [Functor.LaxMonoidal.comp_μ, forget_μ, mapCenterFunctorCompForgetIso_hom_app]
    -- Forgetting projects morphisms, and centre tensors lie over tensors in `C`.
    change (𝟙 (e.functor.obj X.1 ⊗ e.functor.obj Y.1) ≫ (μ (mapCenterFunctor e) X Y).f) ≫
        𝟙 (e.functor.obj (X.1 ⊗ Y.1)) =
      (𝟙 (e.functor.obj X.1) ⊗ₘ 𝟙 (e.functor.obj Y.1)) ≫ μ e.functor X.1 Y.1 ≫
        e.functor.map (𝟙 (X.1 ⊗ Y.1))
    rw [mapCenterFunctor_μ_f, Functor.map_id, id_tensorHom_id]
    -- The identities are indexed by definitionally equal objects that `simp` cannot rewrite.
    exact (Category.comp_id _).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

end CategoryTheory.Equivalence

namespace CategoryTheory.Equivalence

variable {C D E : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [Category E] [MonoidalCategory E]

variable (C) in
/-- Transport along the identity equivalence is the identity. -/
def mapCenterFunctorReflIso : mapCenterFunctor (Equivalence.refl : C ≌ C) ≅ 𝟭 (Center C) :=
  NatIso.ofComponents (fun X ↦ Center.mkIso (Iso.refl _) fun V ↦
    Center.id_whiskerRight_comp_eq (HalfBraiding.β_hom_eq_of_essSurj
      X.2 ((mapCenterFunctor Equivalence.refl).obj X).2
      (Equivalence.refl : C ≌ C).functor (fun U ↦ by
        rw [mapCenterFunctor_obj_snd_β_hom_functor_obj]
        simp) V))
    (fun f ↦ by
      ext
      -- Projecting mkIso (Iso.refl _) reduces both comparison components to identities.
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The underlying forward component of the identity comparison. -/
@[simp]
lemma mapCenterFunctorReflIso_hom_app_f (X : Center C) :
    ((mapCenterFunctorReflIso C).hom.app X).f = 𝟙 X.1 := (rfl)

/-- The underlying inverse component of the identity comparison. -/
@[simp]
lemma mapCenterFunctorReflIso_inv_app_f (X : Center C) :
    ((mapCenterFunctorReflIso C).inv.app X).f = 𝟙 X.1 := (rfl)

variable (e : C ≌ D) [e.functor.Monoidal]
  (f : D ≌ E) [f.functor.Monoidal]

/-- Transport along a composite of monoidal equivalences is the composite of the transports. -/
def mapCenterFunctorTransIso :
    mapCenterFunctor (e.trans f) ≅ mapCenterFunctor e ⋙ mapCenterFunctor f :=
  NatIso.ofComponents (fun X ↦ Center.mkIso (Iso.refl _) fun V ↦
    Center.id_whiskerRight_comp_eq (HalfBraiding.β_hom_eq_of_essSurj
      ((mapCenterFunctor f).obj ((mapCenterFunctor e).obj X)).2
      ((mapCenterFunctor (e.trans f)).obj X).2 (e.trans f).functor (fun U ↦ by
        rw [mapCenterFunctor_obj_snd_β_hom_functor_obj]
        -- The composite forward functor evaluates to f.functor.obj (e.functor.obj U).
        change (((mapCenterFunctor f).obj ((mapCenterFunctor e).obj X)).2.β
          (f.functor.obj (e.functor.obj U))).hom = _
        rw [mapCenterFunctor_obj_snd_β_hom_functor_obj, mapCenterFunctor_obj_snd_β_hom_functor_obj]
        simp only [Equivalence.trans_functor, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
          Functor.OplaxMonoidal.comp_δ, Category.assoc]
        -- The underlying object of the first transport is the forward image under e.
        change μ f.functor (e.functor.obj X.1) (e.functor.obj U) ≫ f.functor.map _ ≫
          δ f.functor (e.functor.obj U) (e.functor.obj X.1) = _
        simp only [Functor.map_comp, Category.assoc]) V))
    (fun g ↦ by
      ext
      -- Projecting mkIso (Iso.refl _) reduces both comparison components to identities.
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The underlying forward component of the composition comparison. -/
@[simp]
lemma mapCenterFunctorTransIso_hom_app_f (X : Center C) :
    ((mapCenterFunctorTransIso e f).hom.app X).f = 𝟙 (f.functor.obj (e.functor.obj X.1)) := (rfl)

/-- The underlying inverse component of the composition comparison. -/
@[simp]
lemma mapCenterFunctorTransIso_inv_app_f (X : Center C) :
    ((mapCenterFunctorTransIso e f).inv.app X).f = 𝟙 (f.functor.obj (e.functor.obj X.1)) := (rfl)

/-- The identity comparison is monoidal. -/
instance : NatTrans.IsMonoidal (mapCenterFunctorReflIso C).hom where
  unit := by
    ext
    simp only [comp_f, mapCenterFunctor_ε_f, mapCenterFunctorReflIso_hom_app_f, refl_functor,
      Functor.LaxMonoidal.id_ε, id_f]
    -- The centre tensor unit and the identity forward functor identify the unit objects.
    exact Category.id_comp _
  tensor X Y := by
    ext
    simp only [comp_f, mapCenterFunctor_μ_f, mapCenterFunctorReflIso_hom_app_f, refl_functor,
      Functor.LaxMonoidal.id_μ, Functor.id_obj, tensor_f, id_f, tensor_fst]
    let A := X.1
    let B := Y.1
    -- The centre tensor projects to X.1 ⊗ Y.1; A and B name those underlying objects.
    change 𝟙 (A ⊗ B) ≫ 𝟙 (A ⊗ B) = (𝟙 A ⊗ₘ 𝟙 B) ≫ 𝟙 (A ⊗ B)
    simp

/-- The composition comparison is monoidal. -/
instance : NatTrans.IsMonoidal (mapCenterFunctorTransIso e f).hom where
  unit := by
    ext
    simp only [comp_f, mapCenterFunctor_ε_f, mapCenterFunctorTransIso_hom_app_f, trans_functor,
      Functor.LaxMonoidal.comp_ε, mapCenterFunctor_map_f]
    -- The projected composite unit uses the definitionally identical transport unit object.
    exact Category.comp_id _
  tensor X Y := by
    ext
    simp only [comp_f, mapCenterFunctor_μ_f, mapCenterFunctorTransIso_hom_app_f, trans_functor,
      Functor.LaxMonoidal.comp_μ, mapCenterFunctor_map_f, tensor_f, tensor_fst]
    let A := X.1
    let B := Y.1
    let t := f.functor.map (μ e.functor A B)
    let m := μ f.functor (e.functor.obj A) (e.functor.obj B)
    -- Centre tensors project to A ⊗ B; m and t name the composite tensorator factors.
    change (m ≫ t) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ m ≫ t
    simp

section IsoOfIso

variable {e e' : C ≌ D} [e.functor.Monoidal] [e'.functor.Monoidal]

/-- Monoidally isomorphic equivalences transport the centre isomorphically. -/
def mapCenterFunctorIsoOfIso (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom] :
    mapCenterFunctor e ≅ mapCenterFunctor e' :=
  NatIso.ofComponents (fun X ↦ Center.mkIso (φ.app X.1) fun V ↦
    HalfBraiding.comm_of_essSurj _ _ _ e.functor (fun U ↦ by
      rw [mapCenterFunctor_obj_snd_β_hom_functor_obj]
      exact HalfBraiding.whiskerRight_app_comp_β_hom φ X.2
        ((mapCenterFunctor e').obj X).2 U
        (mapCenterFunctor_obj_snd_β_hom_functor_obj e' X U)) V)
    (fun g ↦ by ext; exact φ.hom.naturality g.f)

/-- The underlying forward component of `mapCenterFunctorIsoOfIso`. -/
@[simp]
lemma mapCenterFunctorIsoOfIso_hom_app_f (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom]
    (X : Center C) :
    ((mapCenterFunctorIsoOfIso φ).hom.app X).f = φ.hom.app X.1 := (rfl)

/-- The underlying inverse component of `mapCenterFunctorIsoOfIso`. -/
@[simp]
lemma mapCenterFunctorIsoOfIso_inv_app_f (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom]
    (X : Center C) :
    ((mapCenterFunctorIsoOfIso φ).inv.app X).f = φ.inv.app X.1 := (rfl)

/-- `mapCenterFunctorIsoOfIso φ` is monoidal. -/
instance (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom] :
    NatTrans.IsMonoidal (mapCenterFunctorIsoOfIso φ).hom where
  unit := by
    ext
    simp only [comp_f, mapCenterFunctor_ε_f, mapCenterFunctorIsoOfIso_hom_app_f]
    exact NatTrans.IsMonoidal.unit (τ := φ.hom)
  tensor X Y := by
    ext
    simp only [comp_f, mapCenterFunctor_μ_f, mapCenterFunctorIsoOfIso_hom_app_f, tensor_f,
      tensor_fst]
    exact NatTrans.IsMonoidal.tensor (τ := φ.hom) X.1 Y.1

end IsoOfIso

section Coherence

variable {F : Type*} [Category F] [MonoidalCategory F]
variable (e : C ≌ D) [e.functor.Monoidal]
  (f : D ≌ E) [f.functor.Monoidal]
  (g : E ≌ F) [g.functor.Monoidal]

/-- Associativity of the composition comparisons. -/
theorem mapCenterFunctorTransIso_assoc :
    (mapCenterFunctorTransIso (e.trans f) g).hom ≫
        Functor.whiskerRight (mapCenterFunctorTransIso e f).hom (mapCenterFunctor g) ≫
          (Functor.associator _ _ _).hom =
      (mapCenterFunctorIsoOfIso (Functor.associator e.functor f.functor g.functor :
          ((e.trans f).trans g).functor ≅ (e.trans (f.trans g)).functor)).hom ≫
        (mapCenterFunctorTransIso e (f.trans g)).hom ≫
          Functor.whiskerLeft (mapCenterFunctor e) (mapCenterFunctorTransIso f g).hom := by
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.comp_obj, comp_f, Category.comp_id,
    mapCenterFunctorTransIso_hom_app_f, mapCenterFunctorIsoOfIso_hom_app_f,
    mapCenterFunctor_map_f, trans_functor]
  let A := f.functor.obj (e.functor.obj X.1)
  -- Nested transport objects project to f.functor.obj (e.functor.obj X.1), named A.
  change 𝟙 (g.functor.obj A) ≫ g.functor.map (𝟙 A) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

/-- Left unitality of the comparisons. -/
theorem mapCenterFunctorTransIso_refl_left :
    (mapCenterFunctorTransIso CategoryTheory.Equivalence.refl e).hom ≫
        Functor.whiskerRight (mapCenterFunctorReflIso C).hom (mapCenterFunctor e) ≫
          (Functor.leftUnitor _).hom =
      (mapCenterFunctorIsoOfIso (e := CategoryTheory.Equivalence.refl.trans e) (e' := e)
        (Functor.leftUnitor e.functor :
        (CategoryTheory.Equivalence.refl.trans e).functor ≅ e.functor)).hom := by
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, comp_f, Category.comp_id,
    mapCenterFunctorTransIso_hom_app_f, mapCenterFunctorIsoOfIso_hom_app_f,
    mapCenterFunctorReflIso_hom_app_f, mapCenterFunctor_map_f, refl_functor, trans_functor]
  let A := X.1
  -- The identity transport projects to X.1, named A, in the functor unitor components.
  change 𝟙 (e.functor.obj A) ≫ e.functor.map (𝟙 A) = 𝟙 _
  simp

/-- Right unitality of the comparisons. -/
theorem mapCenterFunctorTransIso_refl_right :
    (mapCenterFunctorTransIso e CategoryTheory.Equivalence.refl).hom ≫
        Functor.whiskerLeft (mapCenterFunctor e) (mapCenterFunctorReflIso D).hom ≫
          (Functor.rightUnitor _).hom =
      (mapCenterFunctorIsoOfIso (e := e.trans CategoryTheory.Equivalence.refl) (e' := e)
        (Functor.rightUnitor e.functor :
        (e.trans CategoryTheory.Equivalence.refl).functor ≅ e.functor)).hom := by
  ext X
  simp only [NatTrans.comp_app, Functor.comp_obj, Functor.id_obj, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Category.comp_id, comp_f, mapCenterFunctorTransIso_hom_app_f,
    refl_functor, mapCenterFunctorReflIso_hom_app_f, mapCenterFunctorIsoOfIso_hom_app_f,
    trans_functor]
  -- The identity transport and functor unitor project to identities on e.functor.obj X.1.
  exact Category.id_comp _

end Coherence

section Braided

variable {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [Category D] [MonoidalCategory D] [BraidedCategory D]
variable (e : C ≌ D) [e.functor.Braided]

/-- For a braided equivalence, transporting the lift of a braided category to its centre is the
lift of the target. -/
def ofBraidedCompMapCenterFunctorIso :
    ofBraided C ⋙ mapCenterFunctor e ≅ e.functor ⋙ ofBraided D :=
  NatIso.ofComponents (fun X ↦ Center.mkIso (Iso.refl _) fun V ↦
    HalfBraiding.comm_of_essSurj _ _ _ e.functor (fun U ↦ by
      apply Center.id_whiskerRight_comp_eq
      dsimp only [Functor.comp_obj]
      -- The object reduction agrees with ofBraided_obj; rewriting that dependent object
      -- changes the hom types, so use its component projection at the definitionally same lift.
      have hC : (((ofBraided C).obj X).2.β U).hom = (β_ X U).hom :=
        congrArg Iso.hom (ofBraidedObj_snd_β X U)
      have hD : (((ofBraided D).obj (e.functor.obj X)).2.β (e.functor.obj U)).hom =
          (β_ (e.functor.obj X) (e.functor.obj U)).hom :=
        congrArg Iso.hom (ofBraidedObj_snd_β (e.functor.obj X) (e.functor.obj U))
      rw [mapCenterFunctor_obj_snd_β_hom_functor_obj, hC, hD]
      -- The remaining object indices are the lift's underlying object and the forward image.
      change (β_ (e.functor.obj X) (e.functor.obj U)).hom =
        μ e.functor X U ≫ e.functor.map (β_ X U).hom ≫ δ e.functor U X
      rw [← Category.assoc, Functor.Braided.braided, Category.assoc,
        Functor.Monoidal.μ_δ, Category.comp_id]) V)
    (fun g ↦ by
      ext
      -- Projecting mkIso (Iso.refl _) reduces both comparison components to identities.
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The underlying forward component of `ofBraidedCompMapCenterFunctorIso`. -/
@[simp]
lemma ofBraidedCompMapCenterFunctorIso_hom_app_f (X : C) :
    ((ofBraidedCompMapCenterFunctorIso e).hom.app X).f = 𝟙 (e.functor.obj X) := (rfl)

/-- The underlying inverse component of `ofBraidedCompMapCenterFunctorIso`. -/
@[simp]
lemma ofBraidedCompMapCenterFunctorIso_inv_app_f (X : C) :
    ((ofBraidedCompMapCenterFunctorIso e).inv.app X).f = 𝟙 (e.functor.obj X) := (rfl)

/-- `ofBraidedCompMapCenterFunctorIso e` is monoidal. -/
instance : NatTrans.IsMonoidal (ofBraidedCompMapCenterFunctorIso e).hom where
  unit := by
    ext
    simp only [comp_f, ofBraidedCompMapCenterFunctorIso_hom_app_f, Functor.LaxMonoidal.comp_ε,
      mapCenterFunctor_ε_f, mapCenterFunctor_map_f, ofBraided_ε_f]
    -- The centre tensor unit projects to 𝟙_; the composite maps the lift unit identity.
    change (ε e.functor ≫ e.functor.map (𝟙 (𝟙_ C))) ≫ 𝟙 _ = 𝟙 (𝟙_ D) ≫ ε e.functor
    simp
  tensor X Y := by
    ext
    simp only [comp_f, tensor_f, Functor.LaxMonoidal.comp_μ,
      ofBraidedCompMapCenterFunctorIso_hom_app_f, mapCenterFunctor_μ_f,
      mapCenterFunctor_map_f, ofBraided_μ_f]
    let m := μ e.functor X Y
    -- The lift tensor projects to X ⊗ Y; m names the underlying forward tensorator.
    change (m ≫ e.functor.map (𝟙 (X ⊗ Y))) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ m
    simp

end Braided

section Rigid

variable {D : Type*} [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal]

variable [RigidCategory C] [RigidCategory D]

/-- The comparison between the transport of a right dual and the right dual of the transport has
underlying morphism the comparison for `e.functor`. -/
theorem mapCenterFunctor_mapRightDualIso_hom_f (X : Center C) :
    ((mapCenterFunctor e).mapRightDualIso X).hom.f = (e.functor.mapRightDualIso X.1).hom := by
  refine ExactPairing.rightHom_ext (X := e.functor.obj X.1) (Y := (e.functor.obj X.1)ᘁ) ?_
  have h := congrArg Hom.f (Functor.mapRightDualIso_hom_whiskerRight_evaluation
    (F := mapCenterFunctor e) X)
  calc
    _ = μ e.functor X.1ᘁ X.1 ≫ e.functor.map (ε_ X.1 X.1ᘁ) ≫ η e.functor := by
      simpa only [comp_f, whiskerRight_f, evaluation_f, mapCenterFunctor_μ_f,
        mapCenterFunctor_map_f, mapCenterFunctor_η_f] using! h
    _ = _ := (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := e.functor) X.1).symm

end Rigid

end CategoryTheory.Equivalence

end
