/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.InvolutiveDual.SymmetricSpace
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Sesquilinear duality in a closed symmetric monoidal category

Let `C` be a closed symmetric monoidal category with an involution `J : C ⥤ C`, that is a braided
functor with a monoidal isomorphism `ε : J ∘ J ≅ 𝟭`, and let `N` be an object with an isomorphism
`c : J N ≅ N` compatible with `ε`. A *sesquilinear pairing* of `E` and `F` with values in `N` is a
morphism `J E ⊗ F ⟶ N`. Exchanging the two arguments turns it into a pairing of `F` and `E`, the
composite

```text
J F ⊗ E ≅ J F ⊗ J (J E) ≅ J (F ⊗ J E) ≅ J (J E ⊗ F) ⟶ J N ≅ N,
```

and exchanging twice does nothing (`TauCeti.SesquilinearDuality.flip_flip`). Pairings of `E` and `F`
are morphisms from `F` to the *sesquilinear dual* `D E = (J E ⟶[C] N)`, and exchanging the
arguments gives the map `E ⟶ D (D E)` to the double dual. So `C` is a category with duality, and its
symmetric spaces (`TauCeti.SymmetricSpace`) are the objects with a nondegenerate hermitian form
(`TauCeti.SesquilinearDuality.HermitianSpace`). With `C` the modules over a commutative ring `R`
with an involution, `J` the restriction along it and `N = R`, these are the usual hermitian forms.
With `C` the vector bundles on a double cover of a curve, they are hermitian bundles.

A braided functor `G : C ⥤ C'` that commutes with the involutions and maps `N` to `N'`, compatibly
with `ε` and `c`, sends pairings to pairings and respects the exchange of the arguments
(`TauCeti.SesquilinearDuality.EquivariantStructure.flip_mapPairing`). If it also commutes with the
sesquilinear duals, for instance because it commutes with all internal Homs, it is a functor of
categories with duality, and it sends hermitian spaces to hermitian spaces.

All compatibilities are proved for pairings, where they only involve tensor products, and then
carried over to the duals by currying.

## Main declarations

* `TauCeti.SesquilinearDuality`: the data `(J, ε, N, c)`;
* `TauCeti.SesquilinearDuality.flip`: exchanging the arguments of a sesquilinear pairing;
* `TauCeti.SesquilinearDuality.dual`, `TauCeti.SesquilinearDuality.doubleDual`: the sesquilinear
  dual and its double-dual map, which satisfies the triangle identity
  `TauCeti.SesquilinearDuality.doubleDual_app_comp_map_doubleDual_app`;
* `TauCeti.SesquilinearDuality.pairing`: the pairing of a morphism to a dual, with inverse
  `TauCeti.SesquilinearDuality.ofPairing`. A morphism `E ⟶ D E` is symmetric exactly when its
  pairing is invariant under the exchange of the arguments
  (`TauCeti.SesquilinearDuality.doubleDual_app_comp_map_eq_iff`);
* `TauCeti.SesquilinearDuality.HermitianSpace`: objects with a nondegenerate hermitian form;
* `TauCeti.SesquilinearDuality.EquivariantStructure`: the structure on a functor that commutes with
  the involutions and the values, with `TauCeti.SesquilinearDuality.EquivariantStructure.refl` for
  the identity functor;
* `TauCeti.SesquilinearDuality.EquivariantStructure.dualComparison`: the map `G (D E) ⟶ D' (G E)`;
* `TauCeti.SesquilinearDuality.EquivariantStructure.mapHermitianSpace`: the functor on hermitian
  spaces, with `TauCeti.SesquilinearDuality.EquivariantStructure.mapHermitianSpaceIsoId` for the
  identity and `TauCeti.SesquilinearDuality.EquivariantStructure.mapHermitianSpaceCompIso` for
  composites.

## References

* M. Schlichting, *Hermitian K-theory of exact categories*, J. K-Theory 5 (2010), 105–165, §2,
  for categories with duality and form functors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

universe v v' u u'

/-- The data for sesquilinear forms in a symmetric monoidal category `C`: an involution
`J : C ⥤ C`, and an object `N`, where the forms take their values, that is isomorphic to `J N`. -/
structure SesquilinearDuality (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The involution `J`. -/
  conj : C ⥤ C
  [braided : conj.Braided]
  /-- The isomorphism `ε : J ∘ J ≅ 𝟭`. -/
  conjConj : conj ⋙ conj ≅ 𝟭 C
  [isMonoidal : NatTrans.IsMonoidal conjConj.hom]
  /-- The two identifications of `J (J (J E))` with `J E` agree. -/
  map_conjConj (E : C) : conj.map (conjConj.hom.app E) = conjConj.hom.app (conj.obj E)
  /-- The object `N` in which the forms take their values. -/
  value : C
  /-- The isomorphism `c : J N ≅ N`. -/
  valueIso : conj.obj value ≅ value
  /-- The two identifications of `J (J N)` with `N` agree. -/
  map_valueIso_comp : conj.map valueIso.hom ≫ valueIso.hom = conjConj.hom.app value

namespace SesquilinearDuality

attribute [instance] braided isMonoidal
attribute [reassoc] map_valueIso_comp map_conjConj

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (σ : SesquilinearDuality C)

/-! ### Exchanging the arguments of a pairing -/

/-- The sesquilinear pairing of `F` and `E` obtained from one of `E` and `F` by exchanging the
arguments: `J F ⊗ E ≅ J F ⊗ J (J E) ≅ J (J E ⊗ F) ⟶ J N ≅ N`. -/
def flip {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) : σ.conj.obj F ⊗ E ⟶ σ.value :=
  σ.conj.obj F ◁ σ.conjConj.inv.app E ≫ μ σ.conj F (σ.conj.obj E) ≫
    σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom

/-- The formula for the exchange of the arguments of a pairing. -/
theorem flip_def {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    σ.flip b = σ.conj.obj F ◁ σ.conjConj.inv.app E ≫ μ σ.conj F (σ.conj.obj E) ≫
      σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom :=
  (rfl)

/-- Exchanging the arguments is natural in the first argument. -/
theorem flip_whiskerRight_comp {E E' F : C} (f : E ⟶ E') (b : σ.conj.obj E' ⊗ F ⟶ σ.value) :
    σ.flip (σ.conj.map f ▷ F ≫ b) = σ.conj.obj F ◁ f ≫ σ.flip b := by
  have h := σ.conjConj.inv.naturality f
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [flip_def, flip_def, ← BraidedCategory.braiding_naturality_right_assoc, σ.conj.map_comp,
    Category.assoc, ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h]

/-- Exchanging the arguments is natural in the second argument. -/
theorem flip_whiskerLeft_comp {E F F' : C} (f : F ⟶ F') (b : σ.conj.obj E ⊗ F' ⟶ σ.value) :
    σ.flip (σ.conj.obj E ◁ f ≫ b) = σ.conj.map f ▷ E ≫ σ.flip b := by
  rw [flip_def, flip_def, ← BraidedCategory.braiding_naturality_left_assoc, σ.conj.map_comp,
    Category.assoc, ← μ_natural_left_assoc]
  -- `rw` does not see that `J` and `𝟭` in the types of the components of `ε` are applied.
  exact whisker_exchange_assoc _ _ _

/-- The isomorphism `ε : J ∘ J ≅ 𝟭` is monoidal, stated with the tensorators of `J`. -/
@[reassoc]
theorem map_μ_comp_conjConj_hom_app (F G : C) :
    σ.conj.map (μ σ.conj F G) ≫ σ.conjConj.hom.app (F ⊗ G) =
      δ σ.conj (σ.conj.obj F) (σ.conj.obj G) ≫
        (σ.conjConj.hom.app F ⊗ₘ σ.conjConj.hom.app G) := by
  have h := NatTrans.IsMonoidal.tensor (τ := σ.conjConj.hom) F G
  simp only [comp_μ, id_μ, Category.assoc, Category.comp_id] at h
  rw [← h]
  simp

/-- Exchanging the arguments of a sesquilinear pairing twice does nothing. -/
@[simp]
theorem flip_flip {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) : σ.flip (σ.flip b) = b := by
  -- Applying `J` to the values: `J (J b') ≫ J c ≫ c = ε ≫ b'` for `b' = β ≫ b`.
  have value : σ.conj.map (σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom) ≫
      σ.valueIso.hom = σ.conjConj.hom.app _ ≫ (β_ F (σ.conj.obj E)).hom ≫ b := by
    rw [σ.conj.map_comp, Category.assoc, map_valueIso_comp]
    simpa only [Functor.comp_map, Functor.id_map] using
      σ.conjConj.hom.naturality ((β_ F (σ.conj.obj E)).hom ≫ b)
  -- Since `ε` is monoidal and `J ε = ε J`, the two copies of `ε` at `E` cancel.
  have unit : σ.conj.map (σ.conj.obj F ◁ σ.conjConj.inv.app E ≫ μ σ.conj F (σ.conj.obj E)) ≫
      σ.conjConj.hom.app (F ⊗ σ.conj.obj E) =
        δ σ.conj (σ.conj.obj F) E ≫ σ.conjConj.hom.app F ▷ σ.conj.obj E := by
    have hE : σ.conj.map (σ.conjConj.inv.app E) ≫ σ.conjConj.hom.app (σ.conj.obj E) = 𝟙 _ := by
      rw [← σ.map_conjConj, ← σ.conj.map_comp, Iso.inv_hom_id_app, σ.conj.map_id]
    rw [σ.conj.map_comp, Category.assoc, map_μ_comp_conjConj_hom_app, tensorHom_def']
    dsimp only [Functor.comp_obj, Functor.id_obj] at hE ⊢
    rw [← δ_natural_right_assoc, ← whiskerLeft_comp_assoc, hE, whiskerLeft_id, Category.id_comp]
  calc σ.flip (σ.flip b)
    _ = σ.conj.obj E ◁ σ.conjConj.inv.app F ≫ μ σ.conj E (σ.conj.obj F) ≫
          σ.conj.map (β_ E (σ.conj.obj F)).hom ≫ δ σ.conj (σ.conj.obj F) E ≫
            σ.conjConj.hom.app F ▷ σ.conj.obj E ≫ (β_ F (σ.conj.obj E)).hom ≫ b := by
      rw [← reassoc_of% unit, ← value, flip_def, flip_def]
      simp only [Functor.map_comp, Category.assoc]
    -- `J` is braided, and `μ` and `δ` cancel.
    _ = σ.conj.obj E ◁ σ.conjConj.inv.app F ≫
          (β_ (σ.conj.obj E) (σ.conj.obj (σ.conj.obj F))).hom ≫
            σ.conjConj.hom.app F ▷ σ.conj.obj E ≫ (β_ F (σ.conj.obj E)).hom ≫ b := by
      rw [Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ_assoc]
    -- The two copies of `ε` at `F` cancel, as do the two symmetries.
    _ = b := by
      rw [← BraidedCategory.braiding_naturality_right_assoc, ← whiskerLeft_comp_assoc]
      simp

variable [MonoidalClosed C]

/-! ### The dual and the double dual -/

/-- The *sesquilinear dual* `D E = (J E ⟶[C] N)`. -/
@[expose]
def dual : Cᵒᵖ ⥤ C :=
  σ.conj.op ⋙ internalHom ⋙ (CategoryTheory.evaluation C C).obj σ.value

/-- The formula for the sesquilinear dual. -/
theorem dual_obj (E : Cᵒᵖ) : σ.dual.obj E = (ihom (σ.conj.obj E.unop)).obj σ.value :=
  (rfl)

/-- The formula for the sesquilinear dual of a morphism. -/
theorem dual_map {E F : Cᵒᵖ} (f : E ⟶ F) :
    σ.dual.map f = (pre (σ.conj.map f.unop)).app σ.value :=
  (rfl)

variable {σ} in
/-- The sesquilinear pairing `J E ⊗ F ⟶ N` of a morphism `F ⟶ D E`. -/
def pairing {E F : C} (h : F ⟶ σ.dual.obj (op E)) : σ.conj.obj E ⊗ F ⟶ σ.value :=
  uncurry h

/-- The pairing of a morphism to a dual is obtained by uncurrying. -/
theorem pairing_def {E F : C} (h : F ⟶ σ.dual.obj (op E)) : pairing h = uncurry h := (rfl)

/-- A morphism to a dual is determined by its pairing. -/
theorem pairing_injective {E F : C} :
    Function.Injective (pairing (σ := σ) (E := E) (F := F)) :=
  uncurry_injective

variable {σ} in
/-- The morphism `F ⟶ D E` with a given sesquilinear pairing `J E ⊗ F ⟶ N`. -/
def ofPairing {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) : F ⟶ σ.dual.obj (op E) :=
  curry b

/-- The morphism with a given pairing is obtained by currying. -/
theorem ofPairing_def {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) : ofPairing b = curry b := (rfl)

/-- The pairing of `ofPairing b` is `b`. -/
@[simp]
theorem pairing_ofPairing {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) : pairing (ofPairing b) = b :=
  uncurry_curry b

/-- A morphism to a dual is recovered from its pairing. -/
@[simp]
theorem ofPairing_pairing {E F : C} (h : F ⟶ σ.dual.obj (op E)) : ofPairing (pairing h) = h :=
  curry_uncurry h

/-- The pairing of the identity of `D E` is evaluation. -/
@[simp]
theorem pairing_id (E : C) : pairing (𝟙 (σ.dual.obj (op E))) =
    (ihom.ev (σ.conj.obj E)).app σ.value :=
  uncurry_id_eq_ev _ _

/-- Pairings are natural in the second argument. -/
theorem pairing_comp {E F F' : C} (f : F ⟶ F') (h : F' ⟶ σ.dual.obj (op E)) :
    pairing (f ≫ h) = σ.conj.obj E ◁ f ≫ pairing h :=
  uncurry_natural_left _ _

/-- Pairings are natural in the first argument. -/
theorem pairing_comp_map {E E' F : C} (h : F ⟶ σ.dual.obj (op E')) (f : E ⟶ E') :
    pairing (h ≫ σ.dual.map f.op) = σ.conj.map f ▷ F ≫ pairing h :=
  uncurry_pre_app _ h (σ.conj.map f)

/-- `ofPairing` is natural in the second argument. -/
theorem comp_ofPairing {E F F' : C} (f : F ⟶ F') (b : σ.conj.obj E ⊗ F' ⟶ σ.value) :
    f ≫ ofPairing b = ofPairing (σ.conj.obj E ◁ f ≫ b) :=
  σ.pairing_injective <| by rw [pairing_comp, pairing_ofPairing, pairing_ofPairing]

/-- `ofPairing` is natural in the first argument. -/
theorem ofPairing_comp_dual_map {E E' F : C} (b : σ.conj.obj E' ⊗ F ⟶ σ.value) (f : E ⟶ E') :
    ofPairing b ≫ σ.dual.map f.op = ofPairing (σ.conj.map f ▷ F ≫ b) :=
  σ.pairing_injective <| by rw [pairing_comp_map, pairing_ofPairing, pairing_ofPairing]

/-- Evaluation `J E ⊗ D E ⟶ N` is dinatural in `E`. -/
theorem whiskerLeft_dual_map_comp_pairing_id {E E' : C} (f : E ⟶ E') :
    σ.conj.obj E ◁ σ.dual.map f.op ≫ pairing (𝟙 (σ.dual.obj (op E))) =
      σ.conj.map f ▷ σ.dual.obj (op E') ≫ pairing (𝟙 (σ.dual.obj (op E'))) := by
  rw [← pairing_comp, ← pairing_comp_map, Category.comp_id, Category.id_comp]

/-- The pairing induced on `E` by a morphism `h : F ⟶ D F` and `f : E ⟶ F` is the pairing of `h`
applied to the images of both arguments under `f`. -/
theorem pairing_comp_comp_dual_map {E F : C} (f : E ⟶ F) (h : F ⟶ σ.dual.obj (op F)) :
    pairing (f ≫ h ≫ σ.dual.map f.op) = (σ.conj.map f ⊗ₘ f) ≫ pairing h := by
  rw [pairing_comp, pairing_comp_map, MonoidalCategory.tensorHom_def', Category.assoc]

/-- The map `E ⟶ D (D E)` to the double dual: its pairing is evaluation `J E ⊗ D E ⟶ N` with the
arguments exchanged. -/
def doubleDual : 𝟭 C ⟶ σ.dual.rightOp ⋙ σ.dual where
  app E := ofPairing (σ.flip (pairing (𝟙 (σ.dual.obj (op E)))))
  naturality E E' f := by
    -- The composite functor `D ∘ D` is applied in the types, which `rw` does not see.
    refine (σ.comp_ofPairing f _).trans (Eq.trans ?_ (σ.ofPairing_comp_dual_map _ _).symm)
    rw [← flip_whiskerRight_comp, ← flip_whiskerLeft_comp, whiskerLeft_dual_map_comp_pairing_id]

/-- The pairing of the double-dual map is evaluation with the arguments exchanged. -/
theorem pairing_doubleDual_app (E : C) :
    pairing (σ.doubleDual.app E) = σ.flip (pairing (𝟙 (σ.dual.obj (op E)))) :=
  σ.pairing_ofPairing _

/-- For `h : F ⟶ D E`, the pairing of `E ⟶ D (D E) ⟶ D F` is that of `h` with the arguments
exchanged. -/
theorem pairing_doubleDual_app_comp_map {E F : C} (h : F ⟶ σ.dual.obj (op E)) :
    pairing (σ.doubleDual.app E ≫ σ.dual.map h.op) = σ.flip (pairing h) := by
  -- `rw` does not see that the functor `D ∘ D` in the type of `σ.doubleDual.app E` is applied.
  refine (σ.pairing_comp_map (σ.doubleDual.app E) h).trans ?_
  rw [pairing_doubleDual_app, ← flip_whiskerLeft_comp, ← pairing_comp, Category.comp_id]

/-- Two morphisms `F ⟶ D E` and `E ⟶ D F` are adjoint to each other exactly when their pairings
differ by the exchange of the arguments. For `F = E` and `h' = h` this says that `h : E ⟶ D E` is
symmetric exactly when its pairing is hermitian. -/
theorem doubleDual_app_comp_map_eq_iff {E F : C} (h : F ⟶ σ.dual.obj (op E))
    (h' : E ⟶ σ.dual.obj (op F)) :
    σ.doubleDual.app E ≫ σ.dual.map h.op = h' ↔ σ.flip (pairing h) = pairing h' := by
  rw [← σ.pairing_injective.eq_iff, pairing_doubleDual_app_comp_map]

/-- The triangle identity for the sesquilinear dual and its double-dual map. -/
@[reassoc]
theorem doubleDual_app_comp_map_doubleDual_app (E : C) :
    σ.doubleDual.app (σ.dual.obj (op E)) ≫ σ.dual.map (σ.doubleDual.app E).op =
      𝟙 (σ.dual.obj (op E)) :=
  (σ.doubleDual_app_comp_map_eq_iff _ _).mpr (by rw [pairing_doubleDual_app, flip_flip])

/-! ### Hermitian spaces -/

/-- A *hermitian space*: an object `E` with an isomorphism `h : E ≅ D E`, the form, whose pairing
`J E ⊗ E ⟶ N` is invariant under the exchange of the arguments. The morphisms preserve the forms. -/
abbrev HermitianSpace := SymmetricSpace σ.dual σ.doubleDual

namespace HermitianSpace

variable {σ}

/-- The pairing of a hermitian space is invariant under the exchange of the arguments. -/
@[simp]
theorem flip_pairing_form (V : σ.HermitianSpace) :
    σ.flip (pairing V.form.hom) = pairing V.form.hom :=
  (σ.doubleDual_app_comp_map_eq_iff _ _).mp V.app_comp_map_form

/-- A morphism of the underlying objects of two hermitian spaces preserves the forms exactly when
it preserves the pairings. -/
theorem comp_form_comp_map_eq_iff {V W : σ.HermitianSpace} (f : V.carrier ⟶ W.carrier) :
    f ≫ W.form.hom ≫ σ.dual.map f.op = V.form.hom ↔
      (σ.conj.map f ⊗ₘ f) ≫ pairing W.form.hom = pairing V.form.hom := by
  rw [← σ.pairing_injective.eq_iff, pairing_comp_comp_dual_map]

end HermitianSpace

end

/-! ### Functors that commute with the involutions -/

/-- The structure on a braided functor `G : C ⥤ D` that commutes with the data `(J, ε, N, c)` and
`(J', ε', N', c')` for sesquilinear forms: a monoidal isomorphism `J' (G E) ≅ G (J E)` and an
isomorphism `G N ≅ N'`, compatible with `ε` and `c`. -/
structure EquivariantStructure {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [SymmetricCategory D] (σ : SesquilinearDuality C) (τ : SesquilinearDuality D)
    (G : C ⥤ D) [G.Braided] where
  /-- The isomorphism `θ : J' (G E) ≅ G (J E)`. -/
  conjIso : G ⋙ τ.conj ≅ σ.conj ⋙ G
  [isMonoidal : NatTrans.IsMonoidal conjIso.hom]
  /-- The isomorphism `θ` is compatible with `J ∘ J ≅ 𝟭` and `J' ∘ J' ≅ 𝟭`. -/
  map_conjIso_comp (E : C) : τ.conj.map (conjIso.hom.app E) ≫ conjIso.hom.app (σ.conj.obj E) ≫
    G.map (σ.conjConj.hom.app E) = τ.conjConj.hom.app (G.obj E)
  /-- The isomorphism `G N ≅ N'`. -/
  valueIso : G.obj σ.value ≅ τ.value
  /-- The isomorphism `G N ≅ N'` is compatible with `J N ≅ N` and `J' N' ≅ N'`. -/
  conjIso_comp_valueIso : conjIso.hom.app σ.value ≫ G.map σ.valueIso.hom ≫ valueIso.hom =
    τ.conj.map valueIso.hom ≫ τ.valueIso.hom

namespace EquivariantStructure

attribute [instance] isMonoidal
attribute [reassoc] map_conjIso_comp conjIso_comp_valueIso

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  {σ : SesquilinearDuality C} {τ : SesquilinearDuality D} {G : C ⥤ D} [G.Braided]
  (e : EquivariantStructure σ τ G)

/-- The image of a sesquilinear pairing `J E ⊗ F ⟶ N` under `G`, the pairing
`J' (G E) ⊗ G F ≅ G (J E) ⊗ G F ≅ G (J E ⊗ F) ⟶ G N ≅ N'`. -/
def mapPairing {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    τ.conj.obj (G.obj E) ⊗ G.obj F ⟶ τ.value :=
  e.conjIso.hom.app E ▷ G.obj F ≫ μ G (σ.conj.obj E) F ≫ G.map b ≫ e.valueIso.hom

/-- The formula for the image of a pairing. -/
theorem mapPairing_def {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    e.mapPairing b =
      e.conjIso.hom.app E ▷ G.obj F ≫ μ G (σ.conj.obj E) F ≫ G.map b ≫ e.valueIso.hom :=
  (rfl)

/-- The image of a pairing is natural in the first argument. -/
theorem mapPairing_whiskerRight_comp {E E' F : C} (f : E ⟶ E')
    (b : σ.conj.obj E' ⊗ F ⟶ σ.value) :
    e.mapPairing (σ.conj.map f ▷ F ≫ b) = τ.conj.map (G.map f) ▷ G.obj F ≫ e.mapPairing b := by
  have h := e.conjIso.hom.naturality f
  simp only [Functor.comp_map] at h
  rw [mapPairing_def, mapPairing_def, G.map_comp, Category.assoc, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h]

/-- The image of a pairing is natural in the second argument. -/
theorem mapPairing_whiskerLeft_comp {E F F' : C} (f : F ⟶ F')
    (b : σ.conj.obj E ⊗ F' ⟶ σ.value) :
    e.mapPairing (σ.conj.obj E ◁ f ≫ b) = τ.conj.obj (G.obj E) ◁ G.map f ≫ e.mapPairing b := by
  rw [mapPairing_def, mapPairing_def, G.map_comp, Category.assoc, ← μ_natural_right_assoc]
  -- `rw` does not see that the composite functors in the type of `θ` are applied.
  exact (whisker_exchange_assoc _ _ _).symm

/-- The isomorphism `θ` is compatible with the inverses of `J ∘ J ≅ 𝟭` and `J' ∘ J' ≅ 𝟭`. -/
@[reassoc]
theorem conjConj_inv_app_comp_map_conjIso_comp (E : C) :
    τ.conjConj.inv.app (G.obj E) ≫ τ.conj.map (e.conjIso.hom.app E) ≫
      e.conjIso.hom.app (σ.conj.obj E) = G.map (σ.conjConj.inv.app E) := by
  rw [← cancel_mono (G.map (σ.conjConj.hom.app E)), Category.assoc, Category.assoc,
    map_conjIso_comp, ← G.map_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  -- The identity on the left is that of `𝟭.obj (G.obj E)`.
  exact (G.map_id E).symm

/-- Taking the image of a pairing commutes with exchanging its arguments. -/
theorem flip_mapPairing {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    τ.flip (e.mapPairing b) = e.mapPairing (σ.flip b) := by
  -- `θ` is natural and compatible with the values.
  have value : τ.conj.map (G.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ e.valueIso.hom) ≫
      τ.valueIso.hom = e.conjIso.hom.app (F ⊗ σ.conj.obj E) ≫
        G.map (σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom) ≫ e.valueIso.hom := by
    rw [τ.conj.map_comp, Category.assoc, ← conjIso_comp_valueIso,
      G.map_comp _ σ.valueIso.hom, Category.assoc]
    simpa only [Functor.comp_map] using
      e.conjIso.hom.naturality_assoc ((β_ F (σ.conj.obj E)).hom ≫ b) _
  -- `θ` is monoidal.
  have tensor : μ τ.conj (G.obj F) (G.obj (σ.conj.obj E)) ≫ τ.conj.map (μ G F (σ.conj.obj E)) ≫
      e.conjIso.hom.app (F ⊗ σ.conj.obj E) =
        (e.conjIso.hom.app F ⊗ₘ e.conjIso.hom.app (σ.conj.obj E)) ≫
          μ G (σ.conj.obj F) (σ.conj.obj (σ.conj.obj E)) ≫ G.map (μ σ.conj F (σ.conj.obj E)) := by
    simpa only [comp_μ, Category.assoc] using
      NatTrans.IsMonoidal.tensor (τ := e.conjIso.hom) F (σ.conj.obj E)
  -- `G` is braided.
  have swap : (β_ (G.obj F) (τ.conj.obj (G.obj E))).hom ≫ e.mapPairing b =
      G.obj F ◁ e.conjIso.hom.app E ≫ μ G F (σ.conj.obj E) ≫
        G.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ e.valueIso.hom := by
    rw [mapPairing_def, ← BraidedCategory.braiding_naturality_right_assoc, G.map_comp,
      Category.assoc]
    simp only [Functor.comp_obj, Functor.LaxBraided.braided_assoc]
  calc τ.flip (e.mapPairing b)
    _ = τ.conj.obj (G.obj F) ◁ τ.conjConj.inv.app (G.obj E) ≫
          τ.conj.obj (G.obj F) ◁ τ.conj.map (e.conjIso.hom.app E) ≫
            μ τ.conj (G.obj F) (G.obj (σ.conj.obj E)) ≫ τ.conj.map (μ G F (σ.conj.obj E)) ≫
              e.conjIso.hom.app (F ⊗ σ.conj.obj E) ≫
                G.map (σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom) ≫
                  e.valueIso.hom := by
      rw [flip_def, swap, τ.conj.map_comp, τ.conj.map_comp, Category.assoc, Category.assoc, value]
      simp only [Functor.comp_obj, μ_natural_right_assoc]
    _ = (τ.conj.obj (G.obj F) ◁ (τ.conjConj.inv.app (G.obj E) ≫
            τ.conj.map (e.conjIso.hom.app E) ≫ e.conjIso.hom.app (σ.conj.obj E)) ≫
          e.conjIso.hom.app F ▷ G.obj (σ.conj.obj (σ.conj.obj E))) ≫
            μ G (σ.conj.obj F) (σ.conj.obj (σ.conj.obj E)) ≫ G.map (μ σ.conj F (σ.conj.obj E)) ≫
              G.map (σ.conj.map ((β_ F (σ.conj.obj E)).hom ≫ b) ≫ σ.valueIso.hom) ≫
                e.valueIso.hom := by
      rw [reassoc_of% tensor, tensorHom_def']
      simp only [whiskerLeft_comp, Category.assoc]
    _ = e.mapPairing (σ.flip b) := by
      rw [conjConj_inv_app_comp_map_conjIso_comp, mapPairing_def, flip_def]
      simp only [Functor.comp_obj, Functor.id_obj, Functor.map_comp, Category.assoc,
        whisker_exchange_assoc, μ_natural_right_assoc]

/-- Images of pairings under composites: if `α : H ∘ G ⟶ K` is a monoidal transformation that is
compatible with the isomorphisms `θ` and the identifications of the values of `G`, `H` and `K`, it
identifies the image of a pairing under `K` with its image under `G` and then `H`. -/
theorem conj_map_tensorHom_comp_mapPairing {B : Type*} [Category* B] [MonoidalCategory B]
    [SymmetricCategory B] {ρ : SesquilinearDuality B} {H : D ⥤ B} [H.Braided]
    (e' : EquivariantStructure τ ρ H) {K : C ⥤ B} [K.Braided] (e'' : EquivariantStructure σ ρ K)
    (α : G ⋙ H ⟶ K) [NatTrans.IsMonoidal α]
    (hconj : ∀ E, ρ.conj.map (α.app E) ≫ e''.conjIso.hom.app E =
      e'.conjIso.hom.app (G.obj E) ≫ H.map (e.conjIso.hom.app E) ≫ α.app (σ.conj.obj E))
    (hvalue : α.app σ.value ≫ e''.valueIso.hom = H.map e.valueIso.hom ≫ e'.valueIso.hom)
    {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    (ρ.conj.map (α.app E) ⊗ₘ α.app F) ≫ e''.mapPairing b =
      e'.mapPairing (e.mapPairing b) := by
  -- `α` is monoidal, natural at `b`, and compatible with the values.
  have tensor : (α.app (σ.conj.obj E) ⊗ₘ α.app F) ≫ μ K (σ.conj.obj E) F ≫ K.map b ≫
      e''.valueIso.hom = μ H (G.obj (σ.conj.obj E)) (G.obj F) ≫ H.map (μ G (σ.conj.obj E) F) ≫
        H.map (G.map b) ≫ H.map e.valueIso.hom ≫ e'.valueIso.hom := by
    have hμ := NatTrans.IsMonoidal.tensor (τ := α) (σ.conj.obj E) F
    simp only [comp_μ, Category.assoc] at hμ
    rw [← hvalue, ← reassoc_of% hμ]
    simp only [← Functor.comp_map, NatTrans.naturality_assoc]
  calc (ρ.conj.map (α.app E) ⊗ₘ α.app F) ≫ e''.mapPairing b
    _ = (ρ.conj.map (α.app E) ≫ e''.conjIso.hom.app E) ▷ H.obj (G.obj F) ≫
          K.obj (σ.conj.obj E) ◁ α.app F ≫ μ K (σ.conj.obj E) F ≫ K.map b ≫
            e''.valueIso.hom := by
      rw [mapPairing_def, tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc]
      simp only [Functor.comp_obj, whisker_exchange_assoc]
    _ = (e'.conjIso.hom.app (G.obj E) ≫ H.map (e.conjIso.hom.app E)) ▷ H.obj (G.obj F) ≫
          (α.app (σ.conj.obj E) ⊗ₘ α.app F) ≫ μ K (σ.conj.obj E) F ≫ K.map b ≫
            e''.valueIso.hom := by
      rw [hconj, tensorHom_def, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    _ = e'.mapPairing (e.mapPairing b) := by
      rw [tensor, mapPairing_def, mapPairing_def]
      simp only [Functor.comp_obj, Functor.map_comp, Category.assoc, comp_whiskerRight,
        μ_natural_left_assoc]

/-- The structure on the identity functor. -/
@[expose, simps]
def refl (σ : SesquilinearDuality C) : EquivariantStructure σ σ (𝟭 C) where
  conjIso := σ.conj.leftUnitor ≪≫ σ.conj.rightUnitor.symm
  isMonoidal := by
    rw [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  map_conjIso_comp E := by simp
  valueIso := Iso.refl _
  conjIso_comp_valueIso := by simp

/-- The image of a pairing under the identity functor is the pairing. -/
@[simp]
theorem refl_mapPairing {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    (refl σ).mapPairing b = b := by
  simp [mapPairing_def]

/-- The image of a pairing under a functor with a transformation to the identity: if `α : T ⟶ 𝟭` is
a monoidal transformation that is compatible with `θ` and with the identification of the values, the
image of a pairing under `T` is the pairing applied to the images of both arguments under `α`. -/
theorem conj_map_tensorHom_comp {T : C ⥤ C} [T.Braided] (e : EquivariantStructure σ σ T)
    (α : T ⟶ 𝟭 C) [NatTrans.IsMonoidal α]
    (hconj : ∀ E, e.conjIso.hom.app E ≫ α.app (σ.conj.obj E) = σ.conj.map (α.app E))
    (hvalue : α.app σ.value = e.valueIso.hom) {E F : C} (b : σ.conj.obj E ⊗ F ⟶ σ.value) :
    (σ.conj.map (α.app E) ⊗ₘ α.app F) ≫ b = e.mapPairing b := by
  simpa using e.conj_map_tensorHom_comp_mapPairing (refl σ) (refl σ) (T.rightUnitor.hom ≫ α)
    (by simp [hconj]) (by simp [hvalue]) b

variable [MonoidalClosed C] [MonoidalClosed D]

/-- The comparison `G (D E) ⟶ D' (G E)` of the duals: its pairing is the image under `G` of
evaluation `J E ⊗ D E ⟶ N`. -/
def dualComparison : σ.dual ⋙ G ⟶ G.op ⋙ τ.dual where
  app E := ofPairing (e.mapPairing (pairing (𝟙 (σ.dual.obj E))))
  naturality E E' f := by
    -- The composite functors are applied in the types, which `rw` does not see.
    refine (τ.comp_ofPairing (G.map (σ.dual.map f)) _).trans
      (Eq.trans ?_ (τ.ofPairing_comp_dual_map _ (G.map f.unop)).symm)
    rw [← mapPairing_whiskerRight_comp, ← mapPairing_whiskerLeft_comp]
    -- `E` and `E'` are the opposites of `E.unop` and `E'.unop` by definition.
    exact congrArg (ofPairing <| e.mapPairing ·) (σ.whiskerLeft_dual_map_comp_pairing_id f.unop)

/-- The pairing of the comparison of the duals is the image of evaluation. -/
theorem pairing_dualComparison_app (E : Cᵒᵖ) :
    pairing (E := G.obj E.unop) (e.dualComparison.app E) =
      e.mapPairing (pairing (𝟙 (σ.dual.obj E))) :=
  τ.pairing_ofPairing _

/-- After the comparison of the duals, the image of a morphism `h : F ⟶ D E` has as its pairing the
image of the pairing of `h`. -/
theorem pairing_map_comp_dualComparison_app {E F : C} (h : F ⟶ σ.dual.obj (op E)) :
    pairing (E := G.obj E) (G.map h ≫ e.dualComparison.app (op E)) =
      e.mapPairing (pairing h) := by
  -- `rw` does not see that the composite functors in the type of the comparison are applied.
  refine (τ.pairing_comp (G.map h) _).trans ?_
  rw [pairing_dualComparison_app, ← mapPairing_whiskerLeft_comp, ← pairing_comp, Category.comp_id]

/-- The comparison of the duals is compatible with the double-dual maps. -/
theorem map_doubleDual_app_comp_dualComparison_app (E : C) :
    G.map (σ.doubleDual.app E) ≫ e.dualComparison.app (op (σ.dual.obj (op E))) =
      τ.doubleDual.app (G.obj E) ≫ τ.dual.map (e.dualComparison.app (op E)).op := by
  -- `rw` does not see that the composite functors in the types of the components are applied.
  refine τ.pairing_injective ?_
  refine (e.pairing_map_comp_dualComparison_app _).trans
    (Eq.trans ?_ (τ.pairing_doubleDual_app_comp_map _).symm)
  rw [pairing_doubleDual_app, pairing_dualComparison_app, flip_mapPairing]

/-- The comparison of the duals in terms of the comparison `CategoryTheory.Functor.ihomComparison`
of internal Homs. -/
theorem dualComparison_app (E : Cᵒᵖ) :
    e.dualComparison.app E = (G.ihomComparison (σ.conj.obj E.unop)).app σ.value ≫
      (pre (e.conjIso.hom.app E.unop)).app (G.obj σ.value) ≫
        (ihom (τ.conj.obj (G.obj E.unop))).map e.valueIso.hom := by
  -- `rw` does not see that the composite functors in the type of the comparison are applied.
  refine τ.pairing_injective (E := G.obj E.unop) ?_
  refine (e.pairing_dualComparison_app E).trans ?_
  have h : uncurry ((G.ihomComparison (σ.conj.obj E.unop)).app σ.value ≫
      (pre (e.conjIso.hom.app E.unop)).app (G.obj σ.value) ≫
        (ihom (τ.conj.obj (G.obj E.unop))).map e.valueIso.hom) =
      e.mapPairing ((ihom.ev (σ.conj.obj E.unop)).app σ.value) := by
    rw [← Category.assoc, uncurry_natural_right, uncurry_pre_app,
      Functor.uncurry_ihomComparison, mapPairing_def]
    simp only [Category.assoc]
    -- The two sides differ in the composite functors `G.op ⋙ τ.dual` and `σ.conj ⋙ G` in the types.
    rfl
  exact (congrArg e.mapPairing (σ.pairing_id E.unop)).trans h.symm

/-- If `G` commutes with internal Homs, it commutes with the sesquilinear duals. -/
instance isIso_dualComparison [∀ A : C, IsIso (G.ihomComparison A)] : IsIso e.dualComparison := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  rw [dualComparison_app]
  have h₁ : IsIso ((pre (e.conjIso.hom.app E.unop)).app (G.obj σ.value)) := inferInstance
  have h₂ : IsIso ((G.ihomComparison (σ.conj.obj E.unop)).app σ.value) :=
    NatIso.isIso_app_of_isIso (G.ihomComparison (σ.conj.obj E.unop)) _
  have h₃ : IsIso ((ihom (τ.conj.obj (G.obj E.unop))).map e.valueIso.hom) := inferInstance
  -- Instance search does not unfold the composite functors in the types of the three factors.
  exact IsIso.comp_isIso' h₂ (IsIso.comp_isIso' h₁ h₃)

variable [IsIso e.dualComparison]

/-- The functor on hermitian spaces of a functor that commutes with the involutions, the values and
the sesquilinear duals. -/
@[expose, simps!]
def mapHermitianSpace : σ.HermitianSpace ⥤ τ.HermitianSpace :=
  SymmetricSpace.map G (asIso e.dualComparison) e.map_doubleDual_app_comp_dualComparison_app

/-- The pairing of the image of a hermitian space is the image of its pairing. -/
theorem pairing_mapHermitianSpace_obj_form (V : σ.HermitianSpace) :
    pairing (e.mapHermitianSpace.obj V).form.hom = e.mapPairing (pairing V.form.hom) :=
  e.pairing_map_comp_dualComparison_app V.form.hom

/-- An isomorphism `α : T ≅ 𝟭` as in `conj_map_tensorHom_comp` is an isometry on hermitian
spaces. -/
@[expose, simps! hom_app_hom inv_app_hom]
def mapHermitianSpaceIsoId {T : C ⥤ C} [T.Braided] (e : EquivariantStructure σ σ T)
    [IsIso e.dualComparison] (α : T ≅ 𝟭 C) [NatTrans.IsMonoidal α.hom]
    (hconj : ∀ E, e.conjIso.hom.app E ≫ α.hom.app (σ.conj.obj E) = σ.conj.map (α.hom.app E))
    (hvalue : α.hom.app σ.value = e.valueIso.hom) : e.mapHermitianSpace ≅ 𝟭 σ.HermitianSpace :=
  SymmetricSpace.natIsoMk (Functor.isoWhiskerLeft (SymmetricSpace.forget _ _) α) fun V ↦
    -- The underlying object of `e.mapHermitianSpace.obj V` is `T V` by definition.
    (HermitianSpace.comp_form_comp_map_eq_iff (V := e.mapHermitianSpace.obj V) (W := V) _).mpr <|
      (e.conj_map_tensorHom_comp α.hom hconj hvalue _).trans
        (e.pairing_mapHermitianSpace_obj_form V).symm

/-- An isomorphism `α : H ∘ G ≅ K` as in `conj_map_tensorHom_comp_mapPairing` is an isometry on
hermitian spaces. -/
@[expose, simps! hom_app_hom inv_app_hom]
def mapHermitianSpaceCompIso {B : Type*} [Category* B] [MonoidalCategory B]
    [SymmetricCategory B] [MonoidalClosed B] {ρ : SesquilinearDuality B} {H : D ⥤ B} [H.Braided]
    (e' : EquivariantStructure τ ρ H) [IsIso e'.dualComparison] {K : C ⥤ B} [K.Braided]
    (e'' : EquivariantStructure σ ρ K) [IsIso e''.dualComparison]
    (α : G ⋙ H ≅ K) [NatTrans.IsMonoidal α.hom]
    (hconj : ∀ E, ρ.conj.map (α.hom.app E) ≫ e''.conjIso.hom.app E =
      e'.conjIso.hom.app (G.obj E) ≫ H.map (e.conjIso.hom.app E) ≫ α.hom.app (σ.conj.obj E))
    (hvalue : α.hom.app σ.value ≫ e''.valueIso.hom = H.map e.valueIso.hom ≫ e'.valueIso.hom) :
    e.mapHermitianSpace ⋙ e'.mapHermitianSpace ≅ e''.mapHermitianSpace :=
  SymmetricSpace.natIsoMk (Functor.isoWhiskerLeft (SymmetricSpace.forget _ _) α) fun V ↦ by
    refine (HermitianSpace.comp_form_comp_map_eq_iff (V := e'.mapHermitianSpace.obj
      (e.mapHermitianSpace.obj V)) (W := e''.mapHermitianSpace.obj V) _).mpr ?_
    -- The underlying objects of the spaces are `H (G V)` and `K V` by definition.
    refine (congrArg (_ ≫ ·) (e''.pairing_mapHermitianSpace_obj_form V)).trans ?_
    refine (e.conj_map_tensorHom_comp_mapPairing e' e'' α.hom hconj hvalue _).trans ?_
    exact ((e'.pairing_mapHermitianSpace_obj_form _).trans
      (congrArg e'.mapPairing (e.pairing_mapHermitianSpace_obj_form V))).symm

end

end EquivariantStructure

end SesquilinearDuality

end TauCeti
