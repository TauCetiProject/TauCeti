/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Functoriality
public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Transporting the Drinfeld centre along a monoidal equivalence

Let `e : C ≌ D` be a monoidal equivalence: `e.functor` and `e.inverse` are monoidal and the unit
and counit of `e` are monoidal (`CategoryTheory.Equivalence.IsMonoidal`). Main already carries a
half-braiding on `X` to a half-braiding relative to `e.functor` on `e.functor.obj X`
(`CategoryTheory.HalfBraiding.map`), monoidally (`CategoryTheory.Functor.RelativeCenter.ofCenter`).
This file turns a half-braiding `b` relative to `e.functor` on `Y : D` into an honest half-braiding
on `Y`, with components `Y ⊗ V ≅ Y ⊗ e.functor.obj (e.inverse.obj V) ≅ ... ≅ V ⊗ Y` obtained by
conjugating `b` at `e.inverse.obj V` with the counit of `e`
(`CategoryTheory.Functor.RelativeHalfBraiding.toHalfBraiding`), and assembles a monoidal functor
`CategoryTheory.Functor.RelativeCenter.toCenterOfEquivalence e` from the centre of `e.functor` to
the Drinfeld centre of `D`.

The composite `CategoryTheory.Center.mapEquivalence e : Center C ⥤ Center D` is a braided monoidal
functor, and it is an equivalence of categories: it is faithful and full because `e.functor` is,
and every object `Z` of `Center D` is isomorphic to the image of `e.inverse.obj Z.1` with the
half-braiding pulled back from `Z` along the counit (`CategoryTheory.HalfBraiding.ofIso` and
`CategoryTheory.HalfBraiding.comap`). The resulting equivalence is
`CategoryTheory.Center.equivalenceOfEquivalence e`.

## Main declarations

* `CategoryTheory.Functor.RelativeHalfBraiding.toHalfBraiding`: a half-braiding relative to
  `e.functor` as a half-braiding;
* `CategoryTheory.Functor.RelativeCenter.toCenterOfEquivalence`: the monoidal functor
  `Z(e.functor) ⥤ Center D`;
* `CategoryTheory.HalfBraiding.ofIso` and `CategoryTheory.HalfBraiding.comap`: transport of
  half-braidings along an isomorphism and pullback along a fully faithful monoidal functor;
* `CategoryTheory.Center.mapEquivalence`: the braided monoidal functor `Center C ⥤ Center D`,
  with `CategoryTheory.Center.mapEquivalence_obj_snd_β_hom` computing its half-braidings;
* `CategoryTheory.Center.equivalenceOfEquivalence`: the equivalence `Center C ≌ Center D`;
* `CategoryTheory.Center.mapEquivalenceReflIso` and `CategoryTheory.Center.mapEquivalenceTransIso`:
  functoriality of the transport in the equivalence, up to isomorphisms with identity components;
  both rest on `CategoryTheory.HalfBraiding.β_hom_eq_of_essSurj`;
* `CategoryTheory.Center.mapEquivalenceIsoOfIso`: monoidally isomorphic equivalences give
  isomorphic transports;
* `CategoryTheory.Center.mapEquivalenceTransIso_assoc`,
  `CategoryTheory.Center.mapEquivalenceTransIso_refl_left` and
  `CategoryTheory.Center.mapEquivalenceTransIso_refl_right`: the comparisons satisfy the
  associativity and unit coherence laws, against the functor associator and unitors;
* `CategoryTheory.Center.mapEquivalence_mapRightDualIso_hom_f`: for rigid `C` and `D`, the
  comparison `(mapEquivalence e).obj Xᘁ ≅ ((mapEquivalence e).obj X)ᘁ` of the monoidal functor
  `mapEquivalence e` with right duals is computed by that of `e.functor`;
* `CategoryTheory.Center.ofBraidedCompMapEquivalenceIso`: for a braided equivalence, the transport
  of the lift `Center.ofBraided` is the lift of the target.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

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
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
variable {Y : D} (b : e.functor.RelativeHalfBraiding Y)

/-- The components of `toHalfBraiding`: `Y ◁ ε⁻¹`, then `b` at `e.inverse.obj V`, then `ε ▷ Y`,
for the counit `ε` of `e`. -/
def toHalfBraidingβ (V : D) : Y ⊗ V ≅ V ⊗ Y :=
  whiskerLeftIso Y (e.counitIso.app V).symm ≪≫ b.β (e.inverse.obj V) ≪≫
    whiskerRightIso (e.counitIso.app V) Y

omit [e.inverse.Monoidal] [e.IsMonoidal] in
/-- Naturality of the components of `toHalfBraiding`. -/
theorem toHalfBraidingβ_naturality {V W : D} (f : V ⟶ W) :
    Y ◁ f ≫ (toHalfBraidingβ e b W).hom = (toHalfBraidingβ e b V).hom ≫ f ▷ Y := by
  simp only [toHalfBraidingβ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    whiskerRightIso_hom, Iso.app_hom, Category.assoc]
  have h1 : f ≫ e.counitIso.inv.app W = e.counitIso.inv.app V ≫ e.functor.map (e.inverse.map f) :=
    (e.counitIso.inv.naturality f)
  have h2 : e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app W = e.counitIso.hom.app V ≫ f :=
    e.counitIso.hom.naturality f
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h1, MonoidalCategory.whiskerLeft_comp_assoc,
    b.naturality_assoc, ← comp_whiskerRight, h2, comp_whiskerRight]

private theorem counitIso_inv_app_tensor (V W : D) :
    e.counitIso.inv.app (V ⊗ W) = (e.counitIso.inv.app V ⊗ₘ e.counitIso.inv.app W) ≫
      μ e.functor _ _ ≫ e.functor.map (μ e.inverse V W) := by
  rw [← cancel_mono (e.counitIso.hom.app (V ⊗ W)), Iso.inv_hom_id_app, Category.assoc,
    Category.assoc, e.functor_map_μ_inverse_comp_counit_app_tensor, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom]
  simp

/-- Monoidality of the components of `toHalfBraiding`. -/
theorem toHalfBraidingβ_monoidal (V W : D) :
    (toHalfBraidingβ e b (V ⊗ W)).hom = (α_ _ _ _).inv ≫ (toHalfBraidingβ e b V).hom ▷ W ≫
      (α_ _ _ _).hom ≫ V ◁ (toHalfBraidingβ e b W).hom ≫ (α_ _ _ _).inv := by
  simp only [toHalfBraidingβ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.app_inv,
    whiskerRightIso_hom, Iso.app_hom]
  rw [counitIso_inv_app_tensor, MonoidalCategory.whiskerLeft_comp_assoc,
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

namespace CategoryTheory.Functor.RelativeCenter

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The functor from the centre of `e.functor` to the Drinfeld centre of `D`. -/
def toCenterOfEquivalence : e.functor.RelativeCenter ⥤ Center D where
  obj X := ⟨X.obj, X.halfBraiding.toHalfBraiding e⟩
  map f := ⟨f.f, fun V ↦ by
    simp only [RelativeHalfBraiding.toHalfBraiding, RelativeHalfBraiding.toHalfBraidingβ,
      Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.app_inv,
      Iso.app_hom, Category.assoc]
    rw [← whisker_exchange_assoc]
    simp only [Functor.comp_obj]
    rw [f.comm_assoc, whisker_exchange]
    rfl⟩

instance : (toCenterOfEquivalence e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Center.mkIso (Iso.refl _) fun V ↦
        (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
          (RelativeHalfBraiding.toHalfBraiding_tensorUnit_β_hom e V).trans <|
            (Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)
      μIso X Y := Center.mkIso (Iso.refl _) fun V ↦
        (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
          (RelativeHalfBraiding.toHalfBraiding_tensor_β_hom e Y.halfBraiding X.halfBraiding
            V).trans <| (Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)
      μIso_hom_natural_left _ _ := by
        ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right _ _ := by
        ext
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      associativity X Y Z := by
        ext
        exact (show 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _ by simp)
      left_unitality X := by
        ext
        exact (show (λ_ X.obj).hom = 𝟙 (𝟙_ D) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom by simp)
      right_unitality X := by
        ext
        exact (show (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ D) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom by simp) }

end CategoryTheory.Functor.RelativeCenter

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The transport of the Drinfeld centre along a monoidal equivalence `e : C ≌ D`. -/
def mapEquivalence : Center C ⥤ Center D :=
  Functor.RelativeCenter.ofCenter e.functor ⋙ Functor.RelativeCenter.toCenterOfEquivalence e

variable {e}

/-- The underlying object of `(mapEquivalence e).obj X`. -/
lemma mapEquivalence_obj_fst (X : Center C) : ((mapEquivalence e).obj X).1 = e.functor.obj X.1 :=
  rfl

/-- The underlying morphism of `(mapEquivalence e).map f`. -/
lemma mapEquivalence_map_f {X Y : Center C} (f : X ⟶ Y) :
    ((mapEquivalence e).map f).f = e.functor.map f.f :=
  rfl

/-- The transported half-braiding at `V` conjugates `e.functor.map (X.2.β (e.inverse.obj V))` by
the tensorators of `e.functor` and the counit of `e`. -/
lemma mapEquivalence_obj_snd_β_hom (X : Center C) (V : D) :
    (((mapEquivalence e).obj X).2.β V).hom =
      e.functor.obj X.1 ◁ e.counitIso.inv.app V ≫ μ e.functor X.1 (e.inverse.obj V) ≫
        e.functor.map (X.2.β (e.inverse.obj V)).hom ≫ δ e.functor (e.inverse.obj V) X.1 ≫
          e.counitIso.hom.app V ▷ e.functor.obj X.1 := by
  have h0 : (((mapEquivalence e).obj X).2.β V).hom =
      e.functor.obj X.1 ◁ e.counitIso.inv.app V ≫ ((X.2.map e.functor).β (e.inverse.obj V)).hom ≫
        e.counitIso.hom.app V ▷ e.functor.obj X.1 := rfl
  have h := h0.trans (congrArg (fun k ↦ _ ≫ k ≫ _) (HalfBraiding.map_β_hom X.2 e.functor _))
  exact h.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end CategoryTheory.Center

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

instance : (mapEquivalence e).Monoidal :=
  inferInstanceAs (Functor.RelativeCenter.ofCenter e.functor ⋙
    Functor.RelativeCenter.toCenterOfEquivalence e).Monoidal

omit [e.inverse.Monoidal] [e.IsMonoidal] in
/-- At an object in the image of `e.functor`, the transported half-braiding is the image of the
original one, conjugated by the tensorators. -/
theorem transport_β_hom_functor_obj {A : C} (b : HalfBraiding A) (Y : C) :
    e.functor.obj A ◁ e.counitIso.inv.app (e.functor.obj Y) ≫
        μ e.functor A (e.inverse.obj (e.functor.obj Y)) ≫
          e.functor.map (b.β (e.inverse.obj (e.functor.obj Y))).hom ≫
            δ e.functor (e.inverse.obj (e.functor.obj Y)) A ≫
              e.counitIso.hom.app (e.functor.obj Y) ▷ e.functor.obj A =
      μ e.functor A Y ≫ e.functor.map (b.β Y).hom ≫ δ e.functor Y A := by
  have hε : e.counitIso.inv.app (e.functor.obj Y) = e.functor.map (e.unitIso.hom.app Y) := by
    rw [← cancel_mono (e.counitIso.hom.app _), Iso.inv_hom_id_app]
    exact (e.functor_unit_comp Y).symm
  rw [hε]
  erw [μ_natural_right_assoc, ← e.functor.map_comp_assoc, b.naturality,
    e.functor.map_comp_assoc, ← δ_natural_left_assoc, ← comp_whiskerRight, e.functor_unit_comp,
    id_whiskerRight, Category.comp_id]
  rfl

end CategoryTheory.Center

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The tensorator of `mapEquivalence e` has underlying morphism that of `e.functor`. -/
lemma mapEquivalence_μ_f {e : C ≌ D} [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (X Y : Center C) :
    (μ (mapEquivalence e) X Y).f = μ e.functor X.1 Y.1 :=
  Category.id_comp _

instance : (mapEquivalence e).Braided where
  braided X Y := by
    ext
    have hβ : (β_ ((mapEquivalence e).obj X) ((mapEquivalence e).obj Y)).hom.f =
        μ e.functor X.1 Y.1 ≫ e.functor.map (X.2.β Y.1).hom ≫ δ e.functor Y.1 X.1 :=
      (mapEquivalence_obj_snd_β_hom X (e.functor.obj Y.1)).trans
        (transport_β_hom_functor_obj e X.2 Y.1)
    have hP : μ e.functor X.1 Y.1 ≫ e.functor.map (X.2.β Y.1).hom =
        (μ e.functor X.1 Y.1 ≫ e.functor.map (X.2.β Y.1).hom ≫ δ e.functor Y.1 X.1) ≫
          μ e.functor Y.1 X.1 := by
      simp
    exact (congrArg₂ (· ≫ ·) (mapEquivalence_μ_f X Y) rfl).trans <| hP.trans <|
      congrArg₂ (· ≫ ·) hβ.symm (mapEquivalence_μ_f Y X).symm

end CategoryTheory.Center

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
/-- A morphism `f` commutes with half-braidings at `U` as soon as `e.functor.map f` commutes with
their images, conjugated by the tensorators. -/
theorem comm_of_map_comm {A B : C} (bA : HalfBraiding A) (bB : HalfBraiding B) (f : A ⟶ B)
    (U : C)
    (h : e.functor.map f ▷ e.functor.obj U ≫
        (μ e.functor B U ≫ e.functor.map (bB.β U).hom ≫ δ e.functor U B) =
      (μ e.functor A U ≫ e.functor.map (bA.β U).hom ≫ δ e.functor U A) ≫
        e.functor.obj U ◁ e.functor.map f) :
    f ▷ U ≫ (bB.β U).hom = (bA.β U).hom ≫ U ◁ f := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, e.functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, ← cancel_epi (μ e.functor A U)]
  have h' := h =≫ μ e.functor U B
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] at h'
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  exact h'

instance : (mapEquivalence e).Faithful where
  map_injective {X Y} f g h := by
    ext
    exact e.functor.map_injective (congrArg Hom.f h)

instance : (mapEquivalence e).Full where
  map_surjective {X Y} g := by
    refine ⟨⟨e.functor.preimage g.f, fun U ↦ comm_of_map_comm e X.2 Y.2 _ U ?_⟩, ?_⟩
    · have hg := g.comm (e.functor.obj U)
      have hX := (mapEquivalence_obj_snd_β_hom X (e.functor.obj U)).trans
        (transport_β_hom_functor_obj e X.2 U)
      have hY := (mapEquivalence_obj_snd_β_hom Y (e.functor.obj U)).trans
        (transport_β_hom_functor_obj e Y.2 U)
      have hm := e.functor.map_preimage g.f
      exact (congrArg (fun k ↦ k ▷ e.functor.obj U ≫ _) hm).trans <|
        ((congrArg (_ ≫ ·) hY.symm).trans (hg.trans (congrArg (· ≫ _) hX))).trans
          (congrArg (fun k ↦ _ ≫ e.functor.obj U ◁ k) hm.symm)
    · ext
      exact e.functor.map_preimage g.f

end CategoryTheory.Center

namespace CategoryTheory.HalfBraiding

section
variable {D : Type*} [Category D] [MonoidalCategory D]
/-- The half-braiding on `Y` transported from a half-braiding on `Y'` along `i : Y ≅ Y'`. -/
def ofIso {Y Y' : D} (i : Y ≅ Y') (c : HalfBraiding Y') : HalfBraiding Y where
  β V := whiskerRightIso i V ≪≫ c.β V ≪≫ whiskerLeftIso V i.symm
  monoidal V W := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, c.monoidal]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [associator_inv_naturality_left_assoc, ← associator_inv_naturality_right,
      associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc V (i.inv ▷ W) (i.hom ▷ W),
      ← comp_whiskerRight i.inv i.hom W, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  naturality f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, c.naturality_assoc, whisker_exchange]


end

section
variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]
/-- The half-braiding on `A` whose image under a fully faithful monoidal functor `F` is a given
half-braiding on `F.obj A`, conjugated by the tensorators of `F`. -/
def comap {A : C} (c : HalfBraiding (F.obj A)) : HalfBraiding A where
  β U := F.preimageIso ((Functor.Monoidal.μIso F A U).symm ≪≫ c.β (F.obj U) ≪≫
    Functor.Monoidal.μIso F U A)
  monoidal U U' := by
    apply F.map_injective
    simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.whiskerRight_μ_δ_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [← c.monoidal_assoc, ← c.naturality_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc]
  naturality {U U'} f := by
    apply F.map_injective
    simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Functor.map_comp,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    rw [c.naturality_assoc]

/-- The image of `comap F c` under `F`. -/
@[simp]
lemma map_comap_β_hom {A : C} (c : HalfBraiding (F.obj A)) (U : C) :
    F.map ((comap F c).β U).hom = δ F A U ≫ (c.β (F.obj U)).hom ≫ μ F U A := by
  simp [comap]

end

section
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory D]

/-- Half-braidings agreeing on the image of an essentially surjective functor agree. -/
theorem β_hom_eq_of_essSurj {Y : D} (b b' : HalfBraiding Y) (F : C ⥤ D) [F.EssSurj]
    (h : ∀ U, (b.β (F.obj U)).hom = (b'.β (F.obj U)).hom) (V : D) :
    (b.β V).hom = (b'.β V).hom := by
  let i := F.objObjPreimageIso V
  have hb := b.naturality i.hom
  have hb' := b'.naturality i.hom
  rw [← cancel_epi (Y ◁ i.hom), hb, hb', h]

/-- A morphism commutes with two half-braidings as soon as it does so on the image of an
essentially surjective functor. -/
theorem comm_of_essSurj {Y Y' : D} (b : HalfBraiding Y) (b' : HalfBraiding Y') (g : Y ⟶ Y')
    (F : C ⥤ D) [F.EssSurj] (h : ∀ U, g ▷ F.obj U ≫ (b'.β (F.obj U)).hom =
      (b.β (F.obj U)).hom ≫ F.obj U ◁ g) (V : D) :
    g ▷ V ≫ (b'.β V).hom = (b.β V).hom ≫ V ◁ g := by
  let i := F.objObjPreimageIso V
  rw [← cancel_epi (Y ◁ i.hom), whisker_exchange_assoc, b'.naturality, reassoc_of% (h _),
    b.naturality_assoc, whisker_exchange]
end

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

omit [e.inverse.Monoidal] [e.IsMonoidal] in
/-- Transporting `comap e.functor c` back along `e` recovers `c`. -/
theorem transport_comap_β_hom {A : C} (c : HalfBraiding (e.functor.obj A)) (V : D) :
    e.functor.obj A ◁ e.counitIso.inv.app V ≫ μ e.functor A (e.inverse.obj V) ≫
        e.functor.map ((HalfBraiding.comap e.functor c).β (e.inverse.obj V)).hom ≫
          δ e.functor (e.inverse.obj V) A ≫ e.counitIso.hom.app V ▷ e.functor.obj A =
      (c.β V).hom := by
  rw [HalfBraiding.map_comap_β_hom]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← c.naturality, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)

instance : (mapEquivalence e).EssSurj where
  mem_essImage Z := by
    let ε : e.functor.obj (e.inverse.obj Z.1) ≅ Z.1 := e.counitIso.app Z.1
    let c' := HalfBraiding.ofIso ε Z.2
    let W : Center D := ⟨e.functor.obj (e.inverse.obj Z.1), c'⟩
    refine ⟨⟨e.inverse.obj Z.1, HalfBraiding.comap e.functor c'⟩, ⟨?_⟩⟩
    refine (mkIso (Y := W) (Iso.refl _) fun V ↦ ?_) ≪≫ mkIso (X := W) (Y := Z) ε fun V ↦ ?_
    · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
        ((mapEquivalence_obj_snd_β_hom (e := e)
          ⟨e.inverse.obj Z.1, HalfBraiding.comap e.functor c'⟩ V).trans
            (transport_comap_β_hom e c' V)).symm.trans <|
          (Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)
    · exact (show ε.hom ▷ V ≫ (Z.2.β V).hom =
        (ε.hom ▷ V ≫ (Z.2.β V).hom ≫ V ◁ ε.inv) ≫ V ◁ ε.hom by simp)

end CategoryTheory.Center

namespace CategoryTheory.Center

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

instance : (mapEquivalence e).IsEquivalence where

/-- Transporting along `e` and forgetting half-braidings is forgetting them and applying
`e.functor`. -/
def mapEquivalenceCompForgetIso : mapEquivalence e ⋙ forget D ≅ forget C ⋙ e.functor :=
  Iso.refl _

/-- The equivalence of Drinfeld centres induced by a monoidal equivalence. -/
def equivalenceOfEquivalence : Center C ≌ Center D := (mapEquivalence e).asEquivalence

end CategoryTheory.Center

namespace CategoryTheory.Center

variable {C D E : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [Category E] [MonoidalCategory E]

variable (C) in
/-- Transport along the identity equivalence is the identity. -/
def mapEquivalenceReflIso : mapEquivalence (Equivalence.refl : C ≌ C) ≅ 𝟭 (Center C) :=
  NatIso.ofComponents (fun X ↦ mkIso (Iso.refl _) fun U ↦ by
    have h := HalfBraiding.β_hom_eq_of_essSurj ((mapEquivalence Equivalence.refl).obj X).2 X.2
      (Equivalence.refl : C ≌ C).functor (fun U ↦
        (mapEquivalence_obj_snd_β_hom X _).trans <|
          (transport_β_hom_functor_obj _ X.2 U).trans (by simp)) U
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
      h.symm.trans <| (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))
    (fun f ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  (f : D ≌ E) [f.functor.Monoidal] [f.inverse.Monoidal] [f.IsMonoidal]

/-- Transport along a composite of monoidal equivalences is the composite of the transports. -/
def mapEquivalenceTransIso :
    mapEquivalence (e.trans f) ≅ mapEquivalence e ⋙ mapEquivalence f :=
  NatIso.ofComponents (fun X ↦ mkIso (Iso.refl _) fun V ↦ by
    have h := HalfBraiding.β_hom_eq_of_essSurj ((mapEquivalence (e.trans f)).obj X).2
      ((mapEquivalence f).obj ((mapEquivalence e).obj X)).2 (e.trans f).functor (fun U ↦
        ((mapEquivalence_obj_snd_β_hom X _).trans (transport_β_hom_functor_obj _ X.2 U)).trans
          (((mapEquivalence_obj_snd_β_hom ((mapEquivalence e).obj X) _).trans
            (transport_β_hom_functor_obj f ((mapEquivalence e).obj X).2
              (e.functor.obj U))).trans ?_).symm) V
    · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
        h.symm.trans <| (Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)
    · refine (congrArg (fun k ↦ μ f.functor _ _ ≫ f.functor.map k ≫ δ f.functor _ _)
        ((mapEquivalence_obj_snd_β_hom X _).trans (transport_β_hom_functor_obj e X.2 U))).trans ?_
      erw [Functor.map_comp, Functor.map_comp]
      simp [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ]
      rfl)
    (fun g ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The identity comparison is monoidal. -/
instance : NatTrans.IsMonoidal (mapEquivalenceReflIso C).hom where
  unit := by
    ext
    exact (show (𝟙 _ ≫ ε (CategoryTheory.Equivalence.refl : C ≌ C).functor) ≫ 𝟙 (𝟙_ C) = 𝟙 _ by
      simp)
  tensor X Y := by
    ext
    exact (show (𝟙 _ ≫ μ (CategoryTheory.Equivalence.refl : C ≌ C).functor X.1 Y.1) ≫ 𝟙 _ =
      (𝟙 X.1 ⊗ₘ 𝟙 Y.1) ≫ 𝟙 _ by simp)

/-- The composition comparison is monoidal. -/
instance : NatTrans.IsMonoidal (mapEquivalenceTransIso e f).hom where
  unit := by
    ext
    exact (show (𝟙 _ ≫ ε (e.trans f).functor) ≫ 𝟙 _ =
      (𝟙 _ ≫ ε f.functor) ≫ f.functor.map (𝟙 _ ≫ ε e.functor) by
      simp [Functor.LaxMonoidal.comp_ε])
  tensor X Y := by
    ext
    exact (show (𝟙 _ ≫ μ (e.trans f).functor X.1 Y.1) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ≫ μ f.functor (e.functor.obj X.1) (e.functor.obj Y.1)) ≫
        f.functor.map (𝟙 _ ≫ μ e.functor X.1 Y.1) by simp [Functor.LaxMonoidal.comp_μ])

section IsoOfIso

variable {e e' : C ≌ D} [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  [e'.functor.Monoidal] [e'.inverse.Monoidal] [e'.IsMonoidal]

omit [e.inverse.Monoidal] [e.IsMonoidal] [e'.inverse.Monoidal] [e'.IsMonoidal] in
/-- The components of a monoidal natural isomorphism `e.functor ≅ e'.functor` commute with the
half-braidings at objects `e.functor.obj U`, given the image formula for the target. -/
theorem whiskerRight_app_comp_β_hom_functor_obj (φ : e.functor ≅ e'.functor)
    [NatTrans.IsMonoidal φ.hom] {A : C}
    (b : HalfBraiding A) (c : HalfBraiding (e'.functor.obj A))
    (hc : ∀ U, (c.β (e'.functor.obj U)).hom =
      μ e'.functor A U ≫ e'.functor.map (b.β U).hom ≫ δ e'.functor U A) (U : C) :
    φ.hom.app A ▷ e.functor.obj U ≫ (c.β (e.functor.obj U)).hom =
      (μ e.functor A U ≫ e.functor.map (b.β U).hom ≫ δ e.functor U A) ≫
        e.functor.obj U ◁ φ.hom.app A := by
  have hn := c.naturality (φ.hom.app U)
  have hμ := NatTrans.IsMonoidal.tensor (τ := φ.hom) A U
  have hδ : φ.hom.app (U ⊗ A) ≫ δ e'.functor U A =
      δ e.functor U A ≫ (φ.hom.app U ⊗ₘ φ.hom.app A) := by
    rw [← cancel_epi (μ e.functor U A), Functor.Monoidal.μ_δ_assoc,
      reassoc_of% (NatTrans.IsMonoidal.tensor (τ := φ.hom) U A), Functor.Monoidal.μ_δ,
      Category.comp_id]
  rw [← cancel_mono (φ.hom.app U ▷ e'.functor.obj A), Category.assoc, ← hn, hc,
    ← tensorHom_def_assoc, ← reassoc_of% hμ, ← φ.hom.naturality_assoc, hδ]
  simp only [Category.assoc, ← tensorHom_def']

/-- Monoidally isomorphic equivalences transport the centre isomorphically. -/
def mapEquivalenceIsoOfIso (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom] :
    mapEquivalence e ≅ mapEquivalence e' :=
  NatIso.ofComponents (fun X ↦ mkIso (φ.app X.1) fun V ↦
    HalfBraiding.comm_of_essSurj _ _ _ e.functor (fun U ↦ by
      have h1 := whiskerRight_app_comp_β_hom_functor_obj φ X.2 ((mapEquivalence e').obj X).2
        (fun U ↦
        (mapEquivalence_obj_snd_β_hom X _).trans (transport_β_hom_functor_obj e' X.2 U)) U
      have h2 := (mapEquivalence_obj_snd_β_hom X (e.functor.obj U)).trans
        (transport_β_hom_functor_obj e X.2 U)
      exact h1.trans (congrArg (· ≫ _) h2.symm)) V)
    (fun g ↦ by ext; exact φ.hom.naturality g.f)

/-- `mapEquivalenceIsoOfIso φ` is monoidal. -/
instance (φ : e.functor ≅ e'.functor) [NatTrans.IsMonoidal φ.hom] :
    NatTrans.IsMonoidal (mapEquivalenceIsoOfIso φ).hom where
  unit := by
    ext
    exact (show (𝟙 _ ≫ ε e.functor) ≫ φ.hom.app (𝟙_ C) = 𝟙 _ ≫ ε e'.functor by
      simp)
  tensor X Y := by
    ext
    exact (show (𝟙 _ ≫ μ e.functor X.1 Y.1) ≫ φ.hom.app (X.1 ⊗ Y.1) =
      (φ.hom.app X.1 ⊗ₘ φ.hom.app Y.1) ≫ 𝟙 _ ≫ μ e'.functor X.1 Y.1 by
      simp)

end IsoOfIso

section Coherence

variable {F : Type*} [Category F] [MonoidalCategory F]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  (f : D ≌ E) [f.functor.Monoidal] [f.inverse.Monoidal] [f.IsMonoidal]
  (g : E ≌ F) [g.functor.Monoidal] [g.inverse.Monoidal] [g.IsMonoidal]

/-- Associativity of the composition comparisons. -/
theorem mapEquivalenceTransIso_assoc :
    (mapEquivalenceTransIso (e.trans f) g).hom ≫
        Functor.whiskerRight (mapEquivalenceTransIso e f).hom (mapEquivalence g) ≫
          (Functor.associator _ _ _).hom =
      (mapEquivalenceIsoOfIso (Functor.associator e.functor f.functor g.functor :
          ((e.trans f).trans g).functor ≅ (e.trans (f.trans g)).functor)).hom ≫
        (mapEquivalenceTransIso e (f.trans g)).hom ≫
          Functor.whiskerLeft (mapEquivalence e) (mapEquivalenceTransIso f g).hom := by
  ext X
  exact (show (𝟙 (g.functor.obj (f.functor.obj (e.functor.obj X.1))) ≫
      g.functor.map (𝟙 _) ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ by simp)

/-- Left unitality of the comparisons. -/
theorem mapEquivalenceTransIso_refl_left :
    (mapEquivalenceTransIso CategoryTheory.Equivalence.refl e).hom ≫
        Functor.whiskerRight (mapEquivalenceReflIso C).hom (mapEquivalence e) ≫
          (Functor.leftUnitor _).hom =
      (mapEquivalenceIsoOfIso (e := CategoryTheory.Equivalence.refl.trans e) (e' := e)
        (Functor.leftUnitor e.functor :
        (CategoryTheory.Equivalence.refl.trans e).functor ≅ e.functor)).hom := by
  ext X
  exact (show (𝟙 (e.functor.obj X.1) ≫ e.functor.map (𝟙 _) ≫ 𝟙 _) = 𝟙 _ by simp)

/-- Right unitality of the comparisons. -/
theorem mapEquivalenceTransIso_refl_right :
    (mapEquivalenceTransIso e CategoryTheory.Equivalence.refl).hom ≫
        Functor.whiskerLeft (mapEquivalence e) (mapEquivalenceReflIso D).hom ≫
          (Functor.rightUnitor _).hom =
      (mapEquivalenceIsoOfIso (e := e.trans CategoryTheory.Equivalence.refl) (e' := e)
        (Functor.rightUnitor e.functor :
        (e.trans CategoryTheory.Equivalence.refl).functor ≅ e.functor)).hom := by
  ext X
  exact (show (𝟙 (e.functor.obj X.1) ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ by simp)

end Coherence

section Braided

variable {C D : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [Category D] [MonoidalCategory D] [BraidedCategory D]
variable (e : C ≌ D) [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal]

/-- For a braided equivalence, transporting the lift of a braided category to its centre is the
lift of the target. -/
def ofBraidedCompMapEquivalenceIso :
    ofBraided C ⋙ mapEquivalence e ≅ e.functor ⋙ ofBraided D :=
  NatIso.ofComponents (fun X ↦ mkIso (Iso.refl _) fun V ↦
    HalfBraiding.comm_of_essSurj _ _ _ e.functor (fun U ↦ by
      have h := (mapEquivalence_obj_snd_β_hom ((ofBraided C).obj X) (e.functor.obj U)).trans
        (transport_β_hom_functor_obj e ((ofBraided C).obj X).2 U)
      have hb : (β_ (e.functor.obj X) (e.functor.obj U)).hom =
          μ e.functor X U ≫ e.functor.map (β_ X U).hom ≫ δ e.functor U X := by
        simp
      exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <| (Category.id_comp _).trans <|
        hb.trans <| h.symm.trans <| (Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm)) V)
    (fun g ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `ofBraidedCompMapEquivalenceIso e` is monoidal. -/
instance : NatTrans.IsMonoidal (ofBraidedCompMapEquivalenceIso e).hom where
  unit := by
    ext
    exact (show ((𝟙 _ ≫ ε e.functor) ≫ e.functor.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε e.functor by simp)
  tensor X Y := by
    ext
    exact (show ((𝟙 _ ≫ μ e.functor X Y) ≫ e.functor.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ e.functor X Y by simp)

end Braided

section Rigid

variable {D : Type*} [Category D] [MonoidalCategory D]
variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The inverse unit of `mapEquivalence e` has underlying morphism that of `e.functor`. -/
lemma mapEquivalence_η_f {e : C ≌ D} [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal] :
    (η (mapEquivalence e)).f = η e.functor :=
  Category.comp_id _

variable [RigidCategory C] [RigidCategory D]

/-- The comparison between the transport of a right dual and the right dual of the transport has
underlying morphism the comparison for `e.functor`. -/
theorem mapEquivalence_mapRightDualIso_hom_f (X : Center C) :
    ((mapEquivalence e).mapRightDualIso X).hom.f = (e.functor.mapRightDualIso X.1).hom := by
  refine ExactPairing.rightHom_ext (X := e.functor.obj X.1) (Y := (e.functor.obj X.1)ᘁ) ?_
  have h := congrArg Hom.f (Functor.mapRightDualIso_hom_whiskerRight_evaluation
    (F := mapEquivalence e) X)
  refine Eq.trans ?_ (h.trans (?_ : _ = _ ≫ _ ≫ _) |>.trans
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := e.functor) X.1).symm)
  · refine Eq.symm ((comp_f _ _).trans ?_)
    exact congrArg₂ (· ≫ ·) (whiskerRight_f _ _) (evaluation_f (X := (mapEquivalence e).obj X))
  exact congrArg₂ (· ≫ ·) (mapEquivalence_μ_f _ _) (congrArg₂ (· ≫ ·)
    ((mapEquivalence_map_f _).trans (congrArg e.functor.map evaluation_f)) mapEquivalence_η_f)

end Rigid

end CategoryTheory.Center

end
