/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Functor
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Preadditive

/-!
# The linear category of module functors

Let a monoidal category `C` act on `R`-linear categories `M` and `N`, and suppose that each
action functor `d ↦ c ⊙ₗ d` of `N` is additive (resp. `R`-linear). A morphism of module functors
`F ⟶ G` in `TauCeti.ModuleFunctor R C M N` is a natural transformation `τ` with
`μₗ F c x ≫ τ.app (c ⊙ₗ x) = c ⊴ₗ τ.app x ≫ μₗ G c x`. This condition is preserved by sums,
negatives and scalar multiples (`TauCeti.CategoryTheory.Monoidal.Action.Preadditive`), so the
category of module functors is preadditive (resp.
`R`-linear), with the operations computed on underlying natural transformations. The faithful
forgetful functor to `M ⥤ N` is then additive (resp. `R`-linear).

If moreover `N` has finite biproducts, so does the category of module functors: the biproduct of
a finite family of module functors `F j` is the pointwise biproduct `x ↦ ⨁ j, F j x`, with
lineator distributing `c ⊙ₗ ⨁ j, F j x` over the summands and applying the lineators of the
`F j`. The inclusions and projections are those of the pointwise biproduct.

For module endofunctors of `M`, whose tensor product is composition, the whiskerings are additive
(resp. `R`-linear), since module functors are additive (resp. `R`-linear) functors. So the
monoidal category `ModuleFunctor R C M M`, the underlying monoidal category of the dual category
`C*_M`, is monoidal preadditive (resp. monoidal `R`-linear) and has finite biproducts.

## Main declarations

* `TauCeti.ModuleFunctor.instPreadditive` and `TauCeti.ModuleFunctor.instLinear`, with the
  operations characterized by `TauCeti.ModuleFunctor.add_val`, `TauCeti.ModuleFunctor.smul_val`
  and their relatives;
* `TauCeti.ModuleFunctor.pointwiseBiproduct`: the pointwise biproduct of a finite family of
  module functors, with lineators characterized by `TauCeti.ModuleFunctor.pointwiseBiproduct_μₗ`
  and `TauCeti.ModuleFunctor.pointwiseBiproduct_δₗ`;
* `TauCeti.ModuleFunctor.biproductBicone` and `TauCeti.ModuleFunctor.isBilimitBiproductBicone`:
  the bicone of pointwise projections and inclusions is a biproduct, giving
  `HasFiniteBiproducts (ModuleFunctor R C M N)`;
* `TauCeti.ModuleFunctor.instMonoidalPreadditive` and `TauCeti.ModuleFunctor.instMonoidalLinear`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12:
  categories of module functors and the dual category `C*_M`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
  Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]

namespace ModuleFunctor

section Preadditive

variable [∀ c : C, (actionLeft N c).Additive] {F G : ModuleFunctor R C M N}

instance instZeroHom : Zero (F ⟶ G) where
  zero := homMk 0

instance instAddHom : Add (F ⟶ G) where
  add τ σ := homMk (τ.val + σ.val)

instance instNegHom : Neg (F ⟶ G) where
  neg τ := homMk (-τ.val)

instance instSubHom : Sub (F ⟶ G) where
  sub τ σ := homMk (τ.val - σ.val)

instance instSMulNatHom : SMul ℕ (F ⟶ G) where
  smul n τ := homMk (n • τ.val)

instance instSMulIntHom : SMul ℤ (F ⟶ G) where
  smul n τ := homMk (n • τ.val)

@[simp] theorem zero_val : (0 : F ⟶ G).val = 0 := (rfl)
@[simp] theorem add_val (τ σ : F ⟶ G) : (τ + σ).val = τ.val + σ.val := (rfl)
@[simp] theorem neg_val (τ : F ⟶ G) : (-τ).val = -τ.val := (rfl)
@[simp] theorem sub_val (τ σ : F ⟶ G) : (τ - σ).val = τ.val - σ.val := (rfl)
@[simp] theorem nsmul_val (n : ℕ) (τ : F ⟶ G) : (n • τ).val = n • τ.val := (rfl)
@[simp] theorem zsmul_val (n : ℤ) (τ : F ⟶ G) : (n • τ).val = n • τ.val := (rfl)

/-- Module functors and equivariant transformations form a preadditive category, with the
additive structure computed on underlying natural transformations. -/
instance instPreadditive : Preadditive (ModuleFunctor R C M N) where
  homGroup _ _ :=
    Function.Injective.addCommGroup Subtype.val (fun _ _ h ↦ hom_ext h)
      zero_val add_val neg_val sub_val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := by ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by ext; exact Preadditive.comp_add _ _ _ _ _ _

/-- The forgetful functor from module functors is additive. -/
instance instAdditiveForget : (forget (R := R) (C := C) (M := M) (N := N)).Additive where

@[simp]
theorem sum_val {ι : Type*} (s : Finset ι) (τ : ι → (F ⟶ G)) :
    (∑ i ∈ s, τ i).val = ∑ i ∈ s, (τ i).val :=
  (forget (R := R) (C := C) (M := M) (N := N)).map_sum τ s

end Preadditive

section Linear

section SMul

variable [∀ c : C, (actionLeft N c).Linear R] {F G : ModuleFunctor R C M N}

instance instSMulHom : SMul R (F ⟶ G) where
  smul r τ := homMk (r • τ.val)

@[simp] theorem smul_val (r : R) (τ : F ⟶ G) : (r • τ).val = r • τ.val := (rfl)

end SMul

variable [∀ c : C, (actionLeft N c).Additive] [∀ c : C, (actionLeft N c).Linear R]

/-- Module functors and equivariant transformations form an `R`-linear category, with scalar
multiplication computed on underlying natural transformations. -/
instance instLinear : Linear R (ModuleFunctor R C M N) where
  homModule _ _ :=
    Function.Injective.module R
      { toFun := Subtype.val, map_zero' := zero_val, map_add' := add_val }
      (fun _ _ h ↦ hom_ext h) smul_val
  smul_comp _ _ _ _ _ _ := by ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := by ext; exact Linear.comp_smul _ _ _ _ _ _

/-- The forgetful functor from module functors is `R`-linear. -/
instance instLinearForget : (forget (R := R) (C := C) (M := M) (N := N)).Linear R where

end Linear

section Biproduct

section Shape

variable {J : Type*} [HasBiproductsOfShape J N] (F : J → ModuleFunctor R C M N)

/-- The pointwise biproduct `x ↦ ⨁ j, F j x` of the underlying functors of a family of
module functors, the underlying functor of `pointwiseBiproduct F`. It is reducible so that its
values are seen as biproducts by the biproduct API for morphisms in `N`. -/
abbrev biproductFunctor : M ⥤ N :=
  Functor.pi' (fun j ↦ (F j).toFunctor) ⋙ biproduct.functor J N

instance : (biproductFunctor F).Additive where
  map_add := biproduct.hom_ext _ _ fun j ↦ by simp

instance : (biproductFunctor F).Linear R where
  map_smul _ _ := biproduct.hom_ext _ _ fun j ↦ by simp

/-- The lax lineator `c ⊙ₗ ⨁ j, F j x ⟶ ⨁ j, F j (c ⊙ₗ x)` of the pointwise biproduct, with
`j`-th component `c ⊴ₗ π_j ≫ μₗ (F j) c x`. -/
private abbrev biproductμₗ (c : C) (x : M) :
    c ⊙ₗ (⨁ fun j ↦ (F j).toFunctor.obj x) ⟶ ⨁ fun j ↦ (F j).toFunctor.obj (c ⊙ₗ x) :=
  biproduct.lift fun j ↦
    c ⊴ₗ biproduct.π (fun j ↦ (F j).toFunctor.obj x) j ≫ μₗ (F j).toFunctor c x

/-- The inverse `⨁ j, F j (c ⊙ₗ x) ⟶ c ⊙ₗ ⨁ j, F j x` of `biproductμₗ F c x`, with `j`-th
component `δₗ (F j) c x ≫ c ⊴ₗ ι_j`. -/
private abbrev biproductδₗ (c : C) (x : M) :
    (⨁ fun j ↦ (F j).toFunctor.obj (c ⊙ₗ x)) ⟶ c ⊙ₗ (⨁ fun j ↦ (F j).toFunctor.obj x) :=
  biproduct.desc fun j ↦
    δₗ (F j).toFunctor c x ≫ c ⊴ₗ biproduct.ι (fun j ↦ (F j).toFunctor.obj x) j

private lemma biproductFunctor_map_eq {x y : M} (f : x ⟶ y) :
    (biproductFunctor F).map f = biproduct.map fun j ↦ (F j).toFunctor.map f := rfl

@[instance_reducible]
private def biproductLaxLeftLinear : (biproductFunctor F).LaxLeftLinear C where
  μₗ := biproductμₗ F
  μₗ_naturality_left f x :=
    biproduct.hom_ext (f := fun j ↦ (F j).toFunctor.obj _) _ _ fun j ↦ by
      rw [biproductFunctor_map_eq]
      simp [biproductμₗ, ← action_exchange_assoc]
  μₗ_naturality_right c {x y} f :=
    biproduct.hom_ext (f := fun j ↦ (F j).toFunctor.obj (c ⊙ₗ y)) _ _ fun j ↦ by
      rw [biproductFunctor_map_eq, biproductFunctor_map_eq]
      simp only [biproductμₗ, Category.assoc, biproduct.lift_π, ← actionHomRight_comp_assoc,
        biproduct.map_π]
      simp
  μₗ_associativity c c' x :=
    biproduct.hom_ext (f := fun j ↦ (F j).toFunctor.obj (c ⊙ₗ c' ⊙ₗ x)) _ _ fun j ↦ by
      rw [biproductFunctor_map_eq]
      simp only [biproductμₗ, Category.assoc, biproduct.lift_π, biproduct.map_π]
      simp only [← actionHomRight_comp_assoc, biproduct.lift_π]
      simp
      rfl
  μₗ_unitality x :=
    biproduct.hom_ext (f := fun j ↦ (F j).toFunctor.obj x) _ _ fun j ↦ by
      rw [biproductFunctor_map_eq]
      simp [biproductμₗ]
      rfl

variable [Finite J] [∀ c : C, (actionLeft N c).Additive]

omit [HasBiproductsOfShape J N] in
private lemma preservesBiproduct_actionLeft (c : C) (x : M) :
    PreservesBiproduct (fun j ↦ (F j).toFunctor.obj x) (actionLeft N c) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨fun {b} hb ↦ ⟨((actionLeft N c).mapBicone b |>.whiskerIsBilimitIff e.symm).toFun
    (isBilimitOfPreserves (actionLeft N c) ((b.whiskerIsBilimitIff e.symm).invFun hb))⟩⟩

private def biproductμₗIso (c : C) (x : M) :
    c ⊙ₗ (⨁ fun j ↦ (F j).toFunctor.obj x) ≅
      ⨁ fun j ↦ (F j).toFunctor.obj (c ⊙ₗ x) :=
  letI := preservesBiproduct_actionLeft F c x
  eqToIso (curriedAction_obj_obj C N c _).symm ≪≫
    (actionLeft N c).mapBiproduct (fun j ↦ (F j).toFunctor.obj x) ≪≫
    biproduct.mapIso fun j ↦
      eqToIso (curriedAction_obj_obj C N c ((F j).toFunctor.obj x)) ≪≫
        Functor.LeftLinear.μₗIso (F j).toFunctor c x

private theorem biproductμₗIso_hom (c : C) (x : M) :
    (biproductμₗIso F c x).hom = biproductμₗ F c x := by
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  rw [biproductμₗIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    biproduct.mapIso_hom, biproduct.map_π, Functor.mapBiproduct_hom]
  rw [show (biproduct.lift fun j ↦
        (actionLeft N c).map (biproduct.π (fun j ↦ (F j).toFunctor.obj x) j)) ≫
      biproduct.π ((actionLeft N c).obj ∘ fun j ↦ (F j).toFunctor.obj x) j ≫ _ =
      (actionLeft N c).map (biproduct.π (fun j ↦ (F j).toFunctor.obj x) j) ≫ _
    from biproduct.lift_π_assoc _ _ _]
  simp only [biproductμₗ, biproduct.lift_π, Iso.trans_hom, eqToIso.hom,
    Functor.LeftLinear.μₗIso]
  change 𝟙 _ ≫ _ ≫ 𝟙 (c ⊙ₗ _) ≫ _ = _
  simp

private theorem biproductμₗIso_inv (c : C) (x : M) :
    (biproductμₗIso F c x).inv = biproductδₗ F c x := by
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  rw [biproductμₗIso, Iso.trans_inv, Iso.trans_inv, Category.assoc, biproduct.mapIso_inv,
    biproduct.ι_map_assoc, Functor.mapBiproduct_inv, biproduct.ι_desc_assoc]
  simp only [biproductδₗ, biproduct.ι_desc, Iso.trans_inv, eqToIso.inv,
    Functor.LeftLinear.μₗIso, Category.assoc]
  change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp

private theorem isIso_biproductμₗ (c : C) (x : M) : IsIso (biproductμₗ F c x) :=
  biproductμₗIso_hom F c x ▸ (biproductμₗIso F c x).isIso_hom

/-- The left-linear structure of the pointwise biproduct `biproductFunctor F`, whose lax lineator
has `j`-th component `c ⊴ₗ π_j ≫ μₗ (F j) c x`; see `pointwiseBiproduct_μₗ` and
`pointwiseBiproduct_δₗ`. -/
@[instance_reducible]
def biproductLeftLinear : (biproductFunctor F).LeftLinear C :=
  letI := biproductLaxLeftLinear F
  haveI : ∀ (c : C) (x : M), IsIso (μₗ (biproductFunctor F) c x) := isIso_biproductμₗ F
  Functor.LeftLinear.ofLaxLeftLinear _

/-- The pointwise biproduct `x ↦ ⨁ j, F j x` of a finite family of module functors, with lax
lineator `c ⊙ₗ ⨁ j, F j x ⟶ ⨁ j, F j (c ⊙ₗ x)` whose `j`-th component is
`c ⊴ₗ π_j ≫ μₗ (F j) c x`. It is the cone point of `biproductBicone F`. -/
@[expose]
def pointwiseBiproduct : ModuleFunctor R C M N where
  toFunctor := biproductFunctor F
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := biproductLeftLinear F

@[simp]
theorem pointwiseBiproduct_obj (x : M) :
    (pointwiseBiproduct F).toFunctor.obj x = ⨁ fun j ↦ (F j).toFunctor.obj x := (rfl)

@[simp]
theorem pointwiseBiproduct_map {x y : M} (f : x ⟶ y) :
    (pointwiseBiproduct F).toFunctor.map f = biproduct.map fun j ↦ (F j).toFunctor.map f :=
  (rfl)

/-- The lax lineator of the pointwise biproduct has `j`-th component
`c ⊴ₗ π_j ≫ μₗ (F j) c x`. -/
@[simp]
theorem pointwiseBiproduct_μₗ (c : C) (x : M) :
    μₗ (pointwiseBiproduct F).toFunctor c x =
      biproduct.lift fun j ↦ c ⊴ₗ biproduct.π _ j ≫ μₗ (F j).toFunctor c x :=
  letI := biproductLaxLeftLinear F
  haveI : ∀ (c : C) (x : M), IsIso (μₗ (biproductFunctor F) c x) := isIso_biproductμₗ F
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := C) (biproductFunctor F) c x

/-- The oplax lineator of the pointwise biproduct has `j`-th component
`δₗ (F j) c x ≫ c ⊴ₗ ι_j`. -/
@[simp]
theorem pointwiseBiproduct_δₗ (c : C) (x : M) :
    δₗ (pointwiseBiproduct F).toFunctor c x =
      biproduct.desc fun j ↦
        δₗ (F j).toFunctor c x ≫ c ⊴ₗ biproduct.ι (fun j ↦ (F j).toFunctor.obj x) j :=
  (cancel_epi (μₗ (pointwiseBiproduct F).toFunctor c x)).1 <| by
    rw [Functor.LeftLinear.μₗ_comp_δₗ, pointwiseBiproduct_μₗ]
    exact ((biproductμₗIso_hom F c x ▸ biproductμₗIso_inv F c x ▸
      (biproductμₗIso F c x).hom_inv_id) : biproductμₗ F c x ≫ biproductδₗ F c x = 𝟙 _).symm

/-- The biproduct bicone of a finite family `F` of module functors: its cone point is the
pointwise biproduct `pointwiseBiproduct F`, and its projections and inclusions are the pointwise
projections and inclusions. -/
@[expose]
def biproductBicone : Bicone F where
  pt := pointwiseBiproduct F
  π j :=
    ⟨{  app x := biproduct.π (fun j ↦ (F j).toFunctor.obj x) j
        naturality _ _ f := biproduct.map_π (fun j ↦ (F j).toFunctor.map f) j }, ⟨fun c x ↦ by
      -- The values of `pointwiseBiproduct F` are biproducts by definition
      -- (`pointwiseBiproduct_obj`), so the biproduct lemmas apply to them with `exact`.
      rw [pointwiseBiproduct_μₗ]
      exact biproduct.lift_π _ _⟩⟩
  ι j :=
    ⟨{  app x := biproduct.ι (fun j ↦ (F j).toFunctor.obj x) j
        naturality _ _ f := (biproduct.ι_map (fun j ↦ (F j).toFunctor.map f) j).symm },
      NatTrans.IsLeftLinear.of_app_comp_δₗ _ fun c x ↦ by
        rw [pointwiseBiproduct_δₗ]
        exact biproduct.ι_desc _ _⟩
  ι_π j j' := by
    -- As above, the components are those of a biproduct in `N` by definition.
    split_ifs with h
    · subst h
      ext x
      exact biproduct.ι_π_self _ j
    · ext x
      exact biproduct.ι_π_ne _ h

@[simp]
theorem biproductBicone_pt : (biproductBicone F).pt = pointwiseBiproduct F := (rfl)

@[simp]
theorem biproductBicone_π_val_app (j : J) (x : M) :
    ((biproductBicone F).π j).val.app x = biproduct.π (fun j ↦ (F j).toFunctor.obj x) j :=
  (rfl)

@[simp]
theorem biproductBicone_ι_val_app (j : J) (x : M) :
    ((biproductBicone F).ι j).val.app x = biproduct.ι (fun j ↦ (F j).toFunctor.obj x) j :=
  (rfl)

/-- The pointwise biproduct bicone `biproductBicone F` is a biproduct of module functors. -/
def isBilimitBiproductBicone : (biproductBicone F).IsBilimit :=
  have := Fintype.ofFinite J
  isBilimitOfTotal _ <| by
    ext x
    simp only [sum_val, comp_val, NatTrans.app_sum, NatTrans.comp_app, biproductBicone_π_val_app,
      biproductBicone_ι_val_app, id_val, NatTrans.id_app]
    exact biproduct.total (f := fun j ↦ (F j).toFunctor.obj x)

instance : HasBiproduct F :=
  HasBiproduct.mk ⟨_, isBilimitBiproductBicone F⟩

instance : HasBiproductsOfShape J (ModuleFunctor R C M N) where
  has_biproduct _ := inferInstance

end Shape

instance [∀ c : C, (actionLeft N c).Additive] [HasFiniteBiproducts N] :
    HasFiniteBiproducts (ModuleFunctor R C M N) where
  out _ := inferInstance

end Biproduct

section Monoidal

variable [∀ c : C, (actionLeft M c).Additive]

/-- Module endofunctors form a monoidal preadditive category: whiskering by a module functor is
additive since module functors are additive functors. -/
instance instMonoidalPreadditive : MonoidalPreadditive (ModuleFunctor R C M M) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp
  add_whiskerRight := by intros; ext; simp

/-- Module endofunctors form a monoidal `R`-linear category. -/
instance instMonoidalLinear [∀ c : C, (actionLeft M c).Linear R] :
    MonoidalLinear R (ModuleFunctor R C M M) where
  whiskerLeft_smul := by intros; ext; simp
  smul_whiskerRight := by intros; ext; simp

end Monoidal

end ModuleFunctor

end TauCeti
