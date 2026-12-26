/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct

/-!
# Raising coefficients and tensor products

The functor `uliftCoeff` raising the coefficients of functors to abelian groups to a higher
universe preserves flat values and commutes with objectwise tensor products
(`uliftCoeffTensorIso`, natural in each factor). Consequently it commutes with external products
of `Ext` classes: the raised external product of `x` and `y` along a pairing `μ` is the external
product of the raised classes along the raised pairing.

## Main declarations

* `CategoryTheory.Functor.uliftCoeffTensorIso`: `uliftCoeff (M ⊗ N) ≅ uliftCoeff M ⊗ uliftCoeff N`.
* `CategoryTheory.Functor.uliftCoeffTensorIso_hom_app_up_tmul`,
  `CategoryTheory.Functor.uliftCoeffTensorIso_inv_app_tmul`: its values on pure tensors.
* `CategoryTheory.Functor.whiskerLeft_uliftCoeffTensorIso_hom`,
  `CategoryTheory.Functor.whiskerLeft_uliftCoeffTensorIso_inv`: its restriction along a functor.
* `CategoryTheory.Functor.uliftCoeffCompTensorIso`:
  `uliftCoeff (Θ ⋙ (N ⊗ N')) ≅ uliftCoeff (Θ ⋙ N) ⊗ uliftCoeff (Θ ⋙ N')`, with its values on pure
  tensors (`CategoryTheory.Functor.uliftCoeffCompTensorIso_hom_app_up_tmul`,
  `CategoryTheory.Functor.uliftCoeffCompTensorIso_inv_app_tmul`) and its naturality in `N` and `N'`
  (`CategoryTheory.Functor.uliftCoeffCompTensorIso_hom_naturality`).
* `CategoryTheory.Functor.uliftCoeffTensorIso_inv_naturality`,
  `CategoryTheory.Functor.uliftCoeffTensorIso_inv_app_comp_map_mapHom`: naturality of its inverse.
* `CategoryTheory.Abelian.Ext.mapExactFunctor_uliftCoeff_externalProduct`: raising commutes with
  external products.
-/

public section

open CategoryTheory Limits TensorProduct

universe t t' w s v u v' u' v₃ u₃

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- Raising coefficients preserves flat values. -/
instance hasFlatValues_uliftCoeff (M : C ⥤ AddCommGrpCat.{s}) [M.HasFlatValues] :
    ((uliftCoeff.{w} C).obj M).HasFlatValues :=
  ⟨fun c ↦ have := HasFlatValues.flat (F := M) c
    Module.Flat.of_linearEquiv (AddEquiv.ulift (α := M.obj c)).toIntLinearEquiv⟩

/-- Raising coefficients commutes with objectwise tensor products. -/
noncomputable def uliftCoeffTensorIso (M N : C ⥤ AddCommGrpCat.{s}) :
    (uliftCoeff.{w} C).obj (((objectwiseTensor C).obj M).obj N) ≅
      ((objectwiseTensor C).obj ((uliftCoeff.{w} C).obj M)).obj ((uliftCoeff.{w} C).obj N) :=
  (NatIso.ofComponents
    (fun c ↦ (AddEquiv.ulift.trans (TensorProduct.congr
      (AddEquiv.ulift (α := M.obj c)).symm.toIntLinearEquiv
      (AddEquiv.ulift (α := N.obj c)).symm.toIntLinearEquiv).toAddEquiv).toAddCommGrpIso.symm)
    -- both sides send `up m ⊗ up n` to `up (M(f) m ⊗ N(f) n)`
    fun _ ↦ objectwiseTensor.obj_hom_ext (M := (uliftCoeff.{w} C).obj M)
      (N := (uliftCoeff.{w} C).obj N) fun _ _ ↦ rfl).symm

/-- `uliftCoeffTensorIso` sends the raised pure tensor of `m` and `n` to the pure tensor of the
raised elements. Not `@[simp]`: `simp` first unfolds the types of the elements by
`Functor.whiskeringRight_obj_obj`. -/
lemma uliftCoeffTensorIso_hom_app_up_tmul (M N : C ⥤ AddCommGrpCat.{s}) (c : C) (m : M.obj c)
    (n : N.obj c) :
    (uliftCoeffTensorIso.{w} M N).hom.app c
        (ULift.up (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n)) =
      (show (((objectwiseTensor C).obj ((uliftCoeff.{w} C).obj M)).obj
        ((uliftCoeff.{w} C).obj N)).obj c from ULift.up m ⊗ₜ ULift.up n) :=
  (rfl)

/-- The inverse of `uliftCoeffTensorIso` sends a pure tensor of raised elements to the raised pure
tensor. Not `@[simp]`: `simp` first unfolds the types of the elements by
`Functor.whiskeringRight_obj_obj`. -/
lemma uliftCoeffTensorIso_inv_app_tmul (M N : C ⥤ AddCommGrpCat.{s}) (c : C)
    (m : ULift.{w} (M.obj c)) (n : ULift.{w} (N.obj c)) :
    (uliftCoeffTensorIso.{w} M N).inv.app c
        (show (((objectwiseTensor C).obj ((uliftCoeff.{w} C).obj M)).obj
          ((uliftCoeff.{w} C).obj N)).obj c from m ⊗ₜ n) =
      ULift.up (show (((objectwiseTensor C).obj M).obj N).obj c from m.down ⊗ₜ n.down) :=
  (rfl)

/-- Two maps out of a raised objectwise tensor product agree if they agree on raised pure
tensors. -/
lemma uliftCoeff_tensor_hom_ext {M N : C ⥤ AddCommGrpCat.{s}}
    {K : C ⥤ AddCommGrpCat.{max s w}}
    {f g : (uliftCoeff.{w} C).obj (((objectwiseTensor C).obj M).obj N) ⟶ K}
    (h : ∀ (c : C) (m : M.obj c) (n : N.obj c),
      f.app c (ULift.up (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n)) =
        g.app c (ULift.up (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n))) :
    f = g := by
  refine (cancel_epi (uliftCoeffTensorIso M N).inv).1 (objectwiseTensor.hom_ext fun c m n ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact (congrArg (f.app c) (uliftCoeffTensorIso_inv_app_tmul M N c m n)).trans
    ((h c m.down n.down).trans
      (congrArg (g.app c) (uliftCoeffTensorIso_inv_app_tmul M N c m n)).symm)

/-- Restricting `uliftCoeffTensorIso` along a functor `φ` gives `uliftCoeffTensorIso` for the
restricted functors. -/
lemma whiskerLeft_uliftCoeffTensorIso_hom {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    (M N : C ⥤ AddCommGrpCat.{s}) :
    φ.whiskerLeft (uliftCoeffTensorIso.{w} M N).hom =
      (uliftCoeffTensorIso.{w} (φ ⋙ M) (φ ⋙ N)).hom :=
  (rfl)

/-- Restricting the inverse of `uliftCoeffTensorIso` along a functor `φ` gives the inverse for the
restricted functors. -/
lemma whiskerLeft_uliftCoeffTensorIso_inv {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    (M N : C ⥤ AddCommGrpCat.{s}) :
    φ.whiskerLeft (uliftCoeffTensorIso.{w} M N).inv =
      (uliftCoeffTensorIso.{w} (φ ⋙ M) (φ ⋙ N)).inv :=
  (rfl)

/-- `uliftCoeffTensorIso` as a natural transformation in the right factor. -/
private noncomputable def uliftCoeffTensorLeft (M : C ⥤ AddCommGrpCat.{s}) :
    (objectwiseTensor C).obj M ⋙ uliftCoeff.{w} C ⟶
      uliftCoeff.{w} C ⋙ (objectwiseTensor C).obj ((uliftCoeff.{w} C).obj M) where
  app N := (uliftCoeffTensorIso.{w} M N).hom
  -- both composites send `up (m ⊗ n)` to the same raised elementary tensor by definition
  naturality _ _ _ := uliftCoeff_tensor_hom_ext fun _ _ _ ↦ rfl

private lemma uliftCoeffTensorLeft_app (M N : C ⥤ AddCommGrpCat.{s}) :
    (uliftCoeffTensorLeft.{w} M).app N = (uliftCoeffTensorIso.{w} M N).hom :=
  rfl

/-- `uliftCoeffTensorIso` as a natural transformation in the left factor. -/
private noncomputable def uliftCoeffTensorRight (G : C ⥤ AddCommGrpCat.{s}) :
    (objectwiseTensor C).flip.obj G ⋙ uliftCoeff.{w} C ⟶
      uliftCoeff.{w} C ⋙ (objectwiseTensor C).flip.obj ((uliftCoeff.{w} C).obj G) where
  app M := (uliftCoeffTensorIso.{w} M G).hom
  -- both composites send `up (m ⊗ n)` to the same raised elementary tensor by definition
  naturality _ _ _ := uliftCoeff_tensor_hom_ext fun _ _ _ ↦ rfl

private lemma uliftCoeffTensorRight_app (M G : C ⥤ AddCommGrpCat.{s}) :
    (uliftCoeffTensorRight.{w} G).app M = (uliftCoeffTensorIso.{w} M G).hom :=
  rfl

local notation "T" => objectwiseTensor C

/-- Raising coefficients is natural in both factors of a tensor product. -/
@[reassoc]
theorem uliftCoeffTensorIso_inv_naturality {M M' G G' : C ⥤ AddCommGrpCat.{s}}
    (f : M ⟶ M') (g : G ⟶ G') :
    ((T).map ((uliftCoeff.{w} C).map f)).app ((uliftCoeff.{w} C).obj G) ≫
        ((T).obj ((uliftCoeff.{w} C).obj M')).map ((uliftCoeff.{w} C).map g) ≫
        (uliftCoeffTensorIso.{w} M' G').inv =
      (uliftCoeffTensorIso.{w} M G).inv ≫
        (uliftCoeff.{w} C).map (((T).map f).app G ≫ ((T).obj M').map g) :=
  objectwiseTensor.hom_ext (M := (uliftCoeff.{w} C).obj M) (N := (uliftCoeff.{w} C).obj G)
    fun _ x y ↦ by
      obtain ⟨x⟩ := x
      obtain ⟨y⟩ := y
      -- both sides send `x ⊗ y` to `ULift.up (f x ⊗ g y)`
      rfl

/-- Raising coefficients commutes with tensor products of morphisms between evaluations. -/
@[reassoc]
theorem uliftCoeffTensorIso_inv_app_comp_map_mapHom {M M' N N' : C ⥤ AddCommGrpCat.{s}}
    {c d : C} (a : M.obj c ⟶ M'.obj d) (b : N.obj c ⟶ N'.obj d) :
    (uliftCoeffTensorIso.{w} M N).inv.app c ≫
        AddCommGrpCat.uliftFunctor.{w}.map (objectwiseTensor.mapHom a b) =
      objectwiseTensor.mapHom (M := (uliftCoeff.{w} C).obj M) (N := (uliftCoeff.{w} C).obj N)
          (M' := (uliftCoeff.{w} C).obj M') (N' := (uliftCoeff.{w} C).obj N')
          (AddCommGrpCat.uliftFunctor.{w}.map a) (AddCommGrpCat.uliftFunctor.{w}.map b) ≫
        (uliftCoeffTensorIso.{w} M' N').inv.app d := by
  refine objectwiseTensor.obj_hom_ext fun x y ↦ ?_
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- `uliftCoeffTensorIso.inv` sends `up m ⊗ up n` to `up (m ⊗ n)`, and a raised map acts on
  -- `up z` as the map on `z`, so both sides are `up (a x ⊗ b y)`
  exact (congrArg ULift.up (objectwiseTensor.mapHom_tmul a b x y)).trans
    (congrArg ((uliftCoeffTensorIso.{w} M' N').inv.app d)
      (objectwiseTensor.mapHom_tmul (M := (uliftCoeff.{w} C).obj M)
        (N := (uliftCoeff.{w} C).obj N) (M' := (uliftCoeff.{w} C).obj M')
        (N' := (uliftCoeff.{w} C).obj N') (AddCommGrpCat.uliftFunctor.{w}.map a)
        (AddCommGrpCat.uliftFunctor.{w}.map b) (ULift.up x) (ULift.up y)).symm)

/-- Raising the restriction along `Θ` of a tensor product `N ⊗ N'` gives the tensor product of the
raised restrictions. -/
noncomputable def uliftCoeffCompTensorIso {A : Type u₃} [Category.{v₃} A] (Θ : C ⥤ A)
    (N N' : A ⥤ AddCommGrpCat.{s}) :
    (uliftCoeff.{w} C).obj (Θ ⋙ ((objectwiseTensor A).obj N).obj N') ≅
      ((T).obj ((uliftCoeff.{w} C).obj (Θ ⋙ N))).obj ((uliftCoeff.{w} C).obj (Θ ⋙ N')) :=
  (uliftCoeff.{w} C).mapIso (eqToIso (objectwiseTensor.comp_obj_obj Θ N N')) ≪≫
    uliftCoeffTensorIso.{w} (Θ ⋙ N) (Θ ⋙ N')

/-- `uliftCoeffCompTensorIso` is `uliftCoeffTensorIso` for the restricted functors, read through
`objectwiseTensor.comp_obj_obj`. -/
lemma uliftCoeffCompTensorIso_hom {A : Type u₃} [Category.{v₃} A] (Θ : C ⥤ A)
    (N N' : A ⥤ AddCommGrpCat.{s}) :
    (uliftCoeffCompTensorIso.{w} Θ N N').hom =
      (uliftCoeff.{w} C).map (eqToHom (objectwiseTensor.comp_obj_obj Θ N N')) ≫
        (uliftCoeffTensorIso.{w} (Θ ⋙ N) (Θ ⋙ N')).hom := by
  simp [uliftCoeffCompTensorIso]

/-- `uliftCoeffCompTensorIso` sends the raised pure tensor of `m` and `n` to the pure tensor of the
raised elements. Not `@[simp]`, like `uliftCoeffTensorIso_hom_app_up_tmul`. -/
lemma uliftCoeffCompTensorIso_hom_app_up_tmul {A : Type u₃} [Category.{v₃} A] (Θ : C ⥤ A)
    (N N' : A ⥤ AddCommGrpCat.{s}) (c : C) (m : N.obj (Θ.obj c)) (n : N'.obj (Θ.obj c)) :
    (uliftCoeffCompTensorIso.{w} Θ N N').hom.app c
        (ULift.up (show (((objectwiseTensor A).obj N).obj N').obj (Θ.obj c) from m ⊗ₜ n)) =
      (show (((T).obj ((uliftCoeff.{w} C).obj (Θ ⋙ N))).obj
        ((uliftCoeff.{w} C).obj (Θ ⋙ N'))).obj c from ULift.up m ⊗ₜ ULift.up n) :=
  (rfl)

/-- The inverse of `uliftCoeffCompTensorIso` sends a pure tensor of raised elements to the raised
pure tensor. Not `@[simp]`, like `uliftCoeffTensorIso_inv_app_tmul`. -/
lemma uliftCoeffCompTensorIso_inv_app_tmul {A : Type u₃} [Category.{v₃} A] (Θ : C ⥤ A)
    (N N' : A ⥤ AddCommGrpCat.{s}) (c : C) (m : ULift.{w} (N.obj (Θ.obj c)))
    (n : ULift.{w} (N'.obj (Θ.obj c))) :
    (uliftCoeffCompTensorIso.{w} Θ N N').inv.app c
        (show (((T).obj ((uliftCoeff.{w} C).obj (Θ ⋙ N))).obj
          ((uliftCoeff.{w} C).obj (Θ ⋙ N'))).obj c from m ⊗ₜ n) =
      ULift.up (show (((objectwiseTensor A).obj N).obj N').obj (Θ.obj c) from
        m.down ⊗ₜ n.down) :=
  (rfl)

/-- `uliftCoeffCompTensorIso` is natural in both coefficient functors. -/
@[reassoc]
theorem uliftCoeffCompTensorIso_hom_naturality {A : Type u₃} [Category.{v₃} A] (Θ : C ⥤ A)
    {N M N' M' : A ⥤ AddCommGrpCat.{s}} (f : N ⟶ M) (g : N' ⟶ M') :
    (uliftCoeff.{w} C).map (Θ.whiskerLeft
        (((objectwiseTensor A).map f).app N' ≫ ((objectwiseTensor A).obj M).map g)) ≫
        (uliftCoeffCompTensorIso.{w} Θ M M').hom =
      (uliftCoeffCompTensorIso.{w} Θ N N').hom ≫
        ((T).map ((uliftCoeff.{w} C).map (Θ.whiskerLeft f))).app _ ≫
          ((T).obj _).map ((uliftCoeff.{w} C).map (Θ.whiskerLeft g)) :=
  -- the source is `(Θ ⋙ N) ⊗ (Θ ⋙ N')` raised (`objectwiseTensor.comp_obj_obj`); both sides
  -- send `up (m ⊗ m')` to `up (f m) ⊗ up (g m')`
  uliftCoeff_tensor_hom_ext (M := Θ ⋙ N) (N := Θ ⋙ N') fun _ _ _ ↦ rfl

/-- `uliftCoeffCompTensorIso` is compatible with a natural transformation `η : Θ' ⟶ φ ⋙ Θ`. -/
theorem uliftCoeff_map_whiskerRight_comp_whiskerLeft_uliftCoeffCompTensorIso_hom
    {C' : Type u'} [Category.{v'} C'] {A : Type u₃} [Category.{v₃} A] (φ : C' ⥤ C) {Θ : C ⥤ A}
    {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ) (N N' : A ⥤ AddCommGrpCat.{s}) :
    (uliftCoeff.{w} C').map (whiskerRight η (((objectwiseTensor A).obj N).obj N')) ≫
        φ.whiskerLeft (uliftCoeffCompTensorIso.{w} Θ N N').hom =
      (uliftCoeffCompTensorIso.{w} Θ' N N').hom ≫
        ((objectwiseTensor C').map ((uliftCoeff.{w} C').map (whiskerRight η N))).app _ ≫
          ((objectwiseTensor C').obj _).map ((uliftCoeff.{w} C').map (whiskerRight η N')) :=
  -- the source is `(Θ' ⋙ N) ⊗ (Θ' ⋙ N')` raised (`objectwiseTensor.comp_obj_obj`); both sides
  -- send `up (m ⊗ m')` to `up (N(η) m) ⊗ up (N'(η) m')`
  uliftCoeff_tensor_hom_ext (M := Θ' ⋙ N) (N := Θ' ⋙ N') fun _ _ _ ↦ rfl

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{s})]
  [HasExt.{t'} (C ⥤ AddCommGrpCat.{max s w})] {M N F G K : C ⥤ AddCommGrpCat.{s}} {a b n : ℕ}

/-- Raising coefficients commutes with external products: the raised external product of `x` and
`y` along `μ` is the external product of the raised classes along the raised pairing, read through
`uliftCoeffTensorIso`. -/
theorem mapExactFunctor_uliftCoeff_externalProduct [M.HasFlatValues] [G.HasFlatValues]
    (μ : ((objectwiseTensor C).obj F).obj G ⟶ K) (x : Ext.{t} M F a) (y : Ext.{t} N G b)
    (h : a + b = n) :
    (externalProduct μ x y h).mapExactFunctor (Functor.uliftCoeff.{w} C) =
      (mk₀ (Functor.uliftCoeffTensorIso.{w} M N).hom).comp
        (externalProduct ((Functor.uliftCoeffTensorIso.{w} F G).inv ≫
            (Functor.uliftCoeff.{w} C).map μ)
          (x.mapExactFunctor (Functor.uliftCoeff.{w} C))
          (y.mapExactFunctor (Functor.uliftCoeff.{w} C)) h) (zero_add n) := by
  have hy := mapExactFunctor_comp_mk₀_natTransApp y (Functor.uliftCoeffTensorLeft.{w} M)
  have hx := mapExactFunctor_comp_mk₀_natTransApp x (Functor.uliftCoeffTensorRight.{w} G)
  rw [Functor.uliftCoeffTensorLeft_app, Functor.uliftCoeffTensorLeft_app] at hy
  rw [Functor.uliftCoeffTensorRight_app, Functor.uliftCoeffTensorRight_app] at hx
  -- solve the naturality square of `x` for the class raised after tensoring
  have hx' : x.mapExactFunctor ((objectwiseTensor C).flip.obj G ⋙ Functor.uliftCoeff.{w} C) =
      ((mk₀ (Functor.uliftCoeffTensorIso.{w} M G).hom).comp
        (x.mapExactFunctor (Functor.uliftCoeff.{w} C ⋙
          (objectwiseTensor C).flip.obj ((Functor.uliftCoeff.{w} C).obj G))) (zero_add a)).comp
        (mk₀ (Functor.uliftCoeffTensorIso.{w} F G).inv) (add_zero a) := by
    rw [← hx, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, Iso.hom_inv_id, comp_mk₀_id]
  rw [externalProduct_def, externalProduct_def, mapExactFunctor_comp, mapExactFunctor_comp,
    mapExactFunctor_mk₀, ← comp_mapExactFunctor, ← comp_mapExactFunctor,
    ← comp_mapExactFunctor, ← comp_mapExactFunctor, hx']
  simp only [comp_assoc_of_second_deg_zero, comp_assoc_of_third_deg_zero, mk₀_comp_mk₀]
  rw [← comp_assoc_of_second_deg_zero, hy, comp_assoc_of_first_deg_zero]

end CategoryTheory.Abelian.Ext
