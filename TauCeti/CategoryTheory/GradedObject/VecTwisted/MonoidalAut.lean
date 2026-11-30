/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted
public import Mathlib.CategoryTheory.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor

/-!
# Monoidal automorphisms of the identity of `Vec^ω_G`

Let `R` be a commutative ring, `G` a monoid and `c` a normalized three-cocycle on `G` with values
in `Rˣ`. A character `χ : G →* Rˣ` gives a monoidal natural automorphism of the identity functor
of `VecTwisted R G c`: it multiplies the component of every object in degree `g` by `χ g`. It is
monoidal because the component of `X ⊗ Y` in degree `g` is the sum of the `X a ⊗ Y b` with
`a * b = g`, and `χ g = χ a * χ b` there; the twisted associator plays no role.

Conversely, every monoidal natural automorphism `u` of the identity is of this form. Since `δ_g`
has scalar endomorphisms, `u` acts on `δ_g` by a scalar `χ g`, and since every element `x` of
the component of an object `X` in degree `g` is the image of `1` under a morphism `δ_g ⟶ X`,
naturality forces `u` to act on that component by `χ g` as well. Compatibility of `u` with the
unit and with the tensor product makes `χ` a character. The resulting group isomorphism
`Aut_⊗(𝟭) ≃* (G →* Rˣ)` is `TauCeti.VecTwisted.monoidalAutCharacterEquiv`. No finiteness of
`G`, no hypothesis on `R` and no rigidity is needed.

When `G` is a group, `VecTwisted R G c` is rigid, and its pivotal structures, when there is one,
form a torsor over `Aut_⊗(𝟭)`. Relative to any pivotal structure `P`, the pivotal structures
are therefore classified by the characters of `G`
(`TauCeti.VecTwisted.pivotalCategoryCharacterEquiv`): twisting `P` by `χ` multiplies its
component at `δ_g` by `χ g`.

## Main declarations

* `TauCeti.VecTwisted.characterMonoidalAut`: the monoidal natural automorphism of the identity
  given by a character, acting in degree `g` by `χ g`
  (`TauCeti.VecTwisted.characterMonoidalAut_app_hom`);
* `TauCeti.VecTwisted.monoidalAutCharacter`: the character of a monoidal natural automorphism of
  the identity, its scalar on the objects `δ_g`
  (`TauCeti.VecTwisted.monoidalAutCharacter_app_delta`);
* `TauCeti.VecTwisted.monoidalAutCharacterEquiv`: these are inverse group isomorphisms;
* `TauCeti.VecTwisted.pivotalCategoryCharacterEquiv` and
  `TauCeti.VecTwisted.existsUnique_character_smul_eq`: the classification of pivotal structures
  relative to a given one.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.3.8
  and §4.7
* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. **16** (2010), Proposition 2.3
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R]

section Monoid

variable [Monoid G] {c : GradedObject.TwistingCocycle (Additive G) R}

section Character

/-- The endomorphism of an object multiplying its component in degree `g` by `s g`. -/
private def scaleHom (s : G → R) (X : VecTwisted R G c) : X ⟶ X :=
  ObjectProperty.homMk fun n ↦ s n.toMul • 𝟙 (X.obj n)

private theorem scaleHom_hom (s : G → R) (X : VecTwisted R G c) (n : Additive G) :
    (scaleHom s X).hom n = s n.toMul • 𝟙 (X.obj n) :=
  (rfl)

variable (c) in
/-- The natural endomorphism of the identity multiplying the component of every object in degree
`g` by `s g`. -/
private def degreeScale (s : G → R) : CatCenter (VecTwisted R G c) :=
  End.of
    { app := scaleHom s
      naturality X Y f := by
        refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
        simp [scaleHom_hom] }

private theorem degreeScale_app_hom (s : G → R) (X : VecTwisted R G c) (n : Additive G) :
    ((degreeScale c s).app X).hom n = s n.toMul • 𝟙 (X.obj n) :=
  (rfl)

private theorem degreeScale_mul (s t : G → R) :
    degreeScale c (s * t) = degreeScale c s * degreeScale c t := by
  refine CatCenter.ext _ _ fun X ↦ ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
  simp [CatCenter.mul_app, degreeScale_app_hom, smul_smul, mul_comm]

private theorem degreeScale_one : degreeScale c (1 : G → R) = 1 := by
  refine CatCenter.ext _ _ fun X ↦ ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
  simp [degreeScale_app_hom]

/-- The natural automorphism of the identity multiplying the component in degree `g` by `χ g`. -/
private def characterNatIso (χ : G →* Rˣ) : 𝟭 (VecTwisted R G c) ≅ 𝟭 (VecTwisted R G c) :=
  (Aut.unitsEndEquivAut _
    { val := degreeScale c fun g ↦ (χ g : R)
      inv := degreeScale c fun g ↦ ((χ g)⁻¹ : Rˣ)
      val_inv := by
        rw [← degreeScale_mul, ← degreeScale_one]
        congr 1
        funext g
        simp
      inv_val := by
        rw [← degreeScale_mul, ← degreeScale_one]
        congr 1
        funext g
        simp }).asIso

private theorem characterNatIso_hom_app (χ : G →* Rˣ) (X : VecTwisted R G c) :
    (characterNatIso χ).hom.app X = (degreeScale c fun g ↦ (χ g : R)).app X :=
  (rfl)

variable [DecidableEq G]

/-- The tensor product of two morphisms of `Vec^ω_G` on a summand of the tensor product. -/
@[reassoc]
private theorem ι_tensorHom_hom {X₁ X₂ Y₁ Y₂ : VecTwisted R G c} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (i j n : Additive G) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj X₁.obj Y₁.obj i j n h ≫ (f ⊗ₘ g).hom n =
      (f.hom i ⊗ₘ g.hom j) ≫ GradedObject.Monoidal.ιTensorObj X₂.obj Y₂.obj i j n h :=
  -- The tensor product of `Vec^ω_G` is that of graded objects, `TwistedGradedObject.tensorHom_eq`.
  GradedObject.Monoidal.ι_tensorHom f.hom g.hom i j n h

private instance (χ : G →* Rˣ) : NatTrans.IsMonoidal (characterNatIso (c := c) χ).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun X Y ↦ by
    refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j h ↦ ?_
    simp only [characterNatIso_hom_app, ObjectProperty.FullSubcategory.comp_hom,
      TwistedGradedObject.comp_apply, Functor.id_obj]
    rw [ι_tensorHom_hom_assoc]
    simp only [degreeScale_app_hom, Functor.LaxMonoidal.id_μ, ObjectProperty.FullSubcategory.id_hom,
      TwistedGradedObject.id_apply]
    simp only [← h, tensorHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, map_mul, toMul_add, Units.val_mul]
    -- The identity sits on `(X.obj ⊗ Y.obj) n`, which is the target of the inclusion only up to
    -- unfolding the tensor product of `TwistedGradedObject`, so `Category.comp_id` is applied up
    -- to definitional equality.
    exact congrArg _ (Category.comp_id _)

/-- The monoidal natural automorphism of the identity given by a character. -/
private def monoidalAut (χ : G →* Rˣ) : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))) :=
  Aut.of (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (characterNatIso χ)
    (by exact (inferInstance : NatTrans.IsMonoidal (characterNatIso (c := c) χ).hom)))

private theorem forgetAut_monoidalAut_app (χ : G →* Rˣ) (X : VecTwisted R G c) :
    (LaxMonoidalFunctor.forgetAut _ (monoidalAut χ)).asIso.hom.app X =
      (degreeScale c fun g ↦ (χ g : R)).app X := by
  rw [LaxMonoidalFunctor.forgetAut_apply_asIso_hom]
  exact characterNatIso_hom_app χ X

/-- The monoidal natural automorphism of the identity functor of `Vec^ω_G` given by a character
`χ : G →* Rˣ`: it multiplies the component of every object in degree `g` by `χ g`. -/
def characterMonoidalAut : (G →* Rˣ) →* Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))) where
  toFun := monoidalAut
  map_one' := by
    refine LaxMonoidalFunctor.forgetAut_injective _ (Aut.ext (Iso.ext ?_))
    ext X : 2
    refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
    rw [forgetAut_monoidalAut_app]
    simp [degreeScale_app_hom]
  map_mul' χ ψ := by
    refine LaxMonoidalFunctor.forgetAut_injective _ (Aut.ext (Iso.ext ?_))
    ext X : 2
    refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom, NatTrans.comp_app, forgetAut_monoidalAut_app,
      forgetAut_monoidalAut_app, forgetAut_monoidalAut_app]
    simp [degreeScale_app_hom, smul_smul]

/-- The monoidal natural automorphism given by a character `χ` multiplies the component of every
object in degree `g` by `χ g`. -/
@[simp]
theorem characterMonoidalAut_app_hom (χ : G →* Rˣ) (X : VecTwisted R G c) (n : Additive G) :
    ((LaxMonoidalFunctor.forgetAut _ (characterMonoidalAut (c := c) χ)).asIso.hom.app X).hom n =
      (χ n.toMul : R) • 𝟙 (X.obj n) :=
  (congrArg (fun f : X ⟶ X ↦ f.hom n) (forgetAut_monoidalAut_app χ X)).trans
    (degreeScale_app_hom _ X n)

end Character

section Classification

variable [DecidableEq G]

/-- The morphism `δ_g ⟶ X` sending `1` to the element `x` of the component of `X` in degree `g`. -/
private def deltaHom (X : VecTwisted R G c) (g : G) (x : X.obj (Additive.ofMul g)) :
    delta g ⟶ X :=
  ObjectProperty.homMk fun n ↦ if h : n = Additive.ofMul g then
      (deltaObjIso g n h).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) ≫
        eqToHom (congrArg X.obj h.symm)
    else 0

private theorem deltaHom_hom (X : VecTwisted R G c) (g : G) (x : X.obj (Additive.ofMul g))
    (n : Additive G) :
    (deltaHom X g x).hom n = if h : n = Additive.ofMul g then
      (deltaObjIso g n h).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) ≫
        eqToHom (congrArg X.obj h.symm)
    else 0 :=
  (rfl)

private theorem deltaHom_apply (X : VecTwisted R G c) (g : G) (x : X.obj (Additive.ofMul g)) :
    ((deltaHom X g x).hom (Additive.ofMul g)).hom
      ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1) = x := by
  simp [deltaHom_hom]

/-- The scalar by which a natural endomorphism of the identity acts on `δ_g`: the image of `1`
in degree `g`. -/
private def deltaScalar (τ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c)) (g : G) : R :=
  (deltaObjIso (c := c) g (Additive.ofMul g) rfl).hom.hom
    (((τ.app (delta g)).hom (Additive.ofMul g)).hom
      ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1))

/-- A natural endomorphism of the identity acts on `δ_g` by its scalar. -/
private theorem app_delta_apply (τ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c)) (g : G) :
    ((τ.app (delta g)).hom (Additive.ofMul g)).hom
        ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1) =
      deltaScalar τ g • (deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 := by
  rw [← map_smul, smul_eq_mul, mul_one, deltaScalar]
  simp

/-- **A natural endomorphism of the identity acts in degree `g` by its scalar on `δ_g`**: every
element `x` of the component of `X` in degree `g` is the image of `1` under `deltaHom X g x`,
and naturality along this morphism moves the action from `x` to `1`. -/
private theorem app_hom_apply (τ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c))
    (X : VecTwisted R G c) (g : G) (x : X.obj (Additive.ofMul g)) :
    ((τ.app X).hom (Additive.ofMul g)).hom x = deltaScalar τ g • x := by
  have h := congr(((($(τ.naturality (deltaHom X g x))).hom (Additive.ofMul g)).hom
    ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1)))
  simp only [Functor.id_obj, Functor.id_map, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rwa [deltaHom_apply, app_delta_apply, map_smul, deltaHom_apply] at h

/-- The scalar of a composite is the product of the scalars. -/
private theorem deltaScalar_comp (τ σ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c)) (g : G) :
    deltaScalar (τ ≫ σ) g = deltaScalar τ g * deltaScalar σ g := by
  rw [deltaScalar, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, app_delta_apply,
    map_smul, app_delta_apply, smul_smul]
  simp [mul_comm]

/-- The scalar of the identity is `1`. -/
private theorem deltaScalar_id (g : G) : deltaScalar (𝟙 (𝟭 (VecTwisted R G c))) g = 1 := by
  simp [deltaScalar]

/-- A monoidal natural endomorphism of the identity acts on the unit `δ_1` by `1`. -/
private theorem deltaScalar_one (τ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c))
    [NatTrans.IsMonoidal τ] : deltaScalar τ 1 = 1 := by
  have hτ : τ.app (𝟙_ (VecTwisted R G c)) = 𝟙 _ := by
    simpa using (NatTrans.IsMonoidal.unit (τ := τ))
  let e := GradedObject.Monoidal.tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} R)
  have h := app_hom_apply τ (𝟙_ (VecTwisted R G c)) 1 (e.inv.hom 1)
  rw [hτ] at h
  simpa using congr(e.hom.hom $h).symm

/-- The linear functional on the component of `δ_g ⊗ δ_h` in degree `g * h` which is `1` on the
tensor product of the elements corresponding to `1`. -/
private def tensorDeltaFunctional (g h : G) :
    (delta (c := c) g ⊗ delta h).obj (Additive.ofMul (g * h)) ⟶ ModuleCat.of R R :=
  GradedObject.Monoidal.tensorObjDesc fun a b _ ↦
    if hab : a = Additive.ofMul g ∧ b = Additive.ofMul h then
      ((deltaObjIso g a hab.1).hom ⊗ₘ (deltaObjIso h b hab.2).hom) ≫
        ModuleCat.ofHom (LinearMap.mul' R R)
    else 0

/-- The tensor product of the elements of `δ_g` and `δ_h` corresponding to `1`, in the
component of `δ_g ⊗ δ_h` in degree `g * h`. -/
private def tensorDeltaOne (g h : G) :
    (delta (c := c) g ⊗ delta h).obj (Additive.ofMul (g * h)) :=
  (GradedObject.Monoidal.ιTensorObj (delta (c := c) g).obj (delta (c := c) h).obj
    (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul (g * h)) rfl).hom
    ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 ⊗ₜ
      (deltaObjIso (c := c) h (Additive.ofMul h) rfl).inv.hom 1)

private theorem tensorDeltaOne_def (g h : G) :
    (GradedObject.Monoidal.ιTensorObj (delta (c := c) g).obj (delta (c := c) h).obj
      (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul (g * h)) rfl).hom
      ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 ⊗ₜ
        (deltaObjIso (c := c) h (Additive.ofMul h) rfl).inv.hom 1) = tensorDeltaOne g h :=
  (rfl)

private theorem tensorDeltaFunctional_tensorDeltaOne (g h : G) :
    (tensorDeltaFunctional (c := c) g h).hom (tensorDeltaOne g h) = 1 := by
  have := congr(($(GradedObject.Monoidal.ι_tensorObjDesc (k := Additive.ofMul (g * h))
    (X₁ := (delta (c := c) g).obj) (X₂ := (delta (c := c) h).obj) (fun a b _ ↦
    if hab : a = Additive.ofMul g ∧ b = Additive.ofMul h then
      ((deltaObjIso g a hab.1).hom ⊗ₘ (deltaObjIso h b hab.2).hom) ≫
        ModuleCat.ofHom (LinearMap.mul' R R)
    else 0) (Additive.ofMul g) (Additive.ofMul h) rfl)).hom
      ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 ⊗ₜ
        (deltaObjIso (c := c) h (Additive.ofMul h) rfl).inv.hom 1))
  simp only [tensorDeltaFunctional, tensorDeltaOne, ModuleCat.hom_comp,
    LinearMap.comp_apply] at this ⊢
  rw [this]
  simp only [and_self, dite_true]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    TensorProduct.map_tmul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply, ModuleCat.hom_ofHom]
  exact (LinearMap.mul'_apply (R := R) (a := (1 : R)) (b := (1 : R))).trans (mul_one 1)

/-- A monoidal natural endomorphism of the identity has multiplicative scalars: it acts on the
summand `δ_g ⊗ δ_h` of degree `g * h` both by its scalar on `δ_{g * h}` and, by monoidality, by
the product of its scalars on `δ_g` and `δ_h`. -/
private theorem deltaScalar_mul (τ : 𝟭 (VecTwisted R G c) ⟶ 𝟭 (VecTwisted R G c))
    [NatTrans.IsMonoidal τ] (g h : G) :
    deltaScalar τ (g * h) = deltaScalar τ g * deltaScalar τ h := by
  have hτ : τ.app (delta g ⊗ delta h) =
      (τ.app (delta g) ⊗ₘ τ.app (delta h) : delta (c := c) g ⊗ delta h ⟶ delta g ⊗ delta h) := by
    simpa using (NatTrans.IsMonoidal.tensor (τ := τ) (delta g) (delta h))
  have h₁ := app_hom_apply τ (delta g ⊗ delta h) (g * h) (tensorDeltaOne g h)
  have h₂ := congr(($(ι_tensorHom_hom (X₁ := delta g) (X₂ := delta g) (Y₁ := delta h)
    (Y₂ := delta h) (τ.app (delta g)) (τ.app (delta h)) (Additive.ofMul g)
    (Additive.ofMul h) (Additive.ofMul (g * h)) rfl)).hom
      ((deltaObjIso (c := c) g (Additive.ofMul g) rfl).inv.hom 1 ⊗ₜ
        (deltaObjIso (c := c) h (Additive.ofMul h) rfl).inv.hom 1))
  rw [hτ] at h₁
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_tensorHom, TensorProduct.map_tmul] at h₂
  rw [tensorDeltaOne_def, h₁, app_delta_apply, app_delta_apply, TensorProduct.smul_tmul_smul,
    map_smul, tensorDeltaOne_def] at h₂
  have := congr((tensorDeltaFunctional (c := c) g h).hom $h₂)
  rwa [map_smul, map_smul, tensorDeltaFunctional_tensorDeltaOne, smul_eq_mul, mul_one,
    smul_eq_mul, mul_one] at this

/-- The scalars of a monoidal natural automorphism of the identity on the objects `δ_g`, as a
character. -/
private def characterOfAut (u : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c)))) :
    G →* Rˣ where
  toFun g :=
    { val := deltaScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.hom g
      inv := deltaScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.inv g
      val_inv := by rw [← deltaScalar_comp, Iso.hom_inv_id, deltaScalar_id]
      inv_val := by rw [← deltaScalar_comp, Iso.inv_hom_id, deltaScalar_id] }
  map_one' := Units.ext (deltaScalar_one _)
  map_mul' g h := Units.ext (deltaScalar_mul _ g h)

private theorem characterOfAut_apply (u : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))))
    (g : G) :
    (characterOfAut u g : R) = deltaScalar (LaxMonoidalFunctor.forgetAut _ u).asIso.hom g :=
  (rfl)

/-- The character of a monoidal natural automorphism `u` of the identity functor of `Vec^ω_G`: its
value at `g` is the scalar by which `u` acts on `δ_g`. -/
def monoidalAutCharacter :
    Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))) →* (G →* Rˣ) where
  toFun := characterOfAut
  map_one' := MonoidHom.ext fun g ↦ Units.ext <| by
    rw [characterOfAut_apply, map_one, Aut.one_asIso, Iso.refl_hom, MonoidHom.one_apply,
      Units.val_one]
    exact deltaScalar_id g
  map_mul' u v := MonoidHom.ext fun g ↦ Units.ext <| by
    rw [MonoidHom.mul_apply, Units.val_mul, characterOfAut_apply, characterOfAut_apply,
      characterOfAut_apply, map_mul, Aut.mul_asIso, Iso.trans_hom, deltaScalar_comp, mul_comm]

/-- The value at `g` of the character of a monoidal natural automorphism of the identity is the
scalar by which it acts on the component of every object in degree `g`. -/
theorem monoidalAutCharacter_app_hom (u : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))))
    (X : VecTwisted R G c) (n : Additive G) :
    ((LaxMonoidalFunctor.forgetAut _ u).asIso.hom.app X).hom n =
      (monoidalAutCharacter u n.toMul : R) • 𝟙 (X.obj n) := by
  ext x
  exact app_hom_apply _ X n.toMul x

/-- Extracting the character of the automorphism given by a character recovers that character. -/
@[simp]
theorem monoidalAutCharacter_characterMonoidalAut (χ : G →* Rˣ) :
    monoidalAutCharacter (characterMonoidalAut (c := c) χ) = χ := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  simp only [monoidalAutCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [characterOfAut_apply, deltaScalar, characterMonoidalAut_app_hom]
  simp

/-- Every monoidal natural automorphism of the identity functor of `Vec^ω_G` is given by its
character. -/
@[simp]
theorem characterMonoidalAut_monoidalAutCharacter
    (u : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c)))) :
    characterMonoidalAut (monoidalAutCharacter u) = u := by
  refine LaxMonoidalFunctor.forgetAut_injective _ (Aut.ext (Iso.ext ?_))
  ext X : 2
  refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun n ↦ ?_)
  exact (characterMonoidalAut_app_hom _ X n).trans (monoidalAutCharacter_app_hom u X n).symm

/-- **The monoidal natural automorphisms of the identity functor of `Vec^ω_G` are the characters
of `G`**: the isomorphism of groups `Aut_⊗(𝟭) ≃* (G →* Rˣ)` sends an automorphism to its scalars on
the objects `δ_g`, and a character `χ` to the automorphism multiplying degree `g` by `χ g`. -/
def monoidalAutCharacterEquiv :
    Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c))) ≃* (G →* Rˣ) :=
  { monoidalAutCharacter with
    invFun := characterMonoidalAut
    left_inv := characterMonoidalAut_monoidalAutCharacter
    right_inv := monoidalAutCharacter_characterMonoidalAut }

/-- The classification sends an automorphism to its character. -/
@[simp]
theorem monoidalAutCharacterEquiv_apply (u : Aut (LaxMonoidalFunctor.of (𝟭 (VecTwisted R G c)))) :
    monoidalAutCharacterEquiv u = monoidalAutCharacter u :=
  (rfl)

/-- The inverse classification sends a character to the automorphism it defines. -/
@[simp]
theorem monoidalAutCharacterEquiv_symm_apply (χ : G →* Rˣ) :
    (monoidalAutCharacterEquiv (c := c)).symm χ = characterMonoidalAut χ :=
  (rfl)

end Classification

end Monoid

section Pivotal

variable [Group G] [DecidableEq G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- Twisting a pivotal structure on `Vec^ω_G` by a character `χ` multiplies the component of its
pivotal isomorphism at every object in degree `g` by `χ g`. -/
theorem characterMonoidalAut_smul_pivotalIso_hom_app_hom (χ : G →* Rˣ)
    (P : PivotalCategory (VecTwisted R G c)) (X : VecTwisted R G c) (n : Additive G) :
    ((characterMonoidalAut (c := c) χ • P).pivotalIso.hom.app X).hom n =
      (χ n.toMul : R) • (P.pivotalIso.hom.app X).hom n := by
  rw [PivotalCategory.smul_pivotalIso, Iso.trans_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    characterMonoidalAut_app_hom, Linear.smul_comp]
  -- The identity sits on `((𝟭 _).obj X).obj n`, which is `X.obj n` only up to unfolding, so
  -- `Category.id_comp` is applied up to definitional equality.
  exact congrArg _ (Category.id_comp _)

/-- Relative to a chosen pivotal structure `P`, the pivotal structures on `Vec^ω_G` are
parametrized by the characters of `G`: `Q` corresponds to the character of `Q /ₛ P`. -/
def pivotalCategoryCharacterEquiv (P : PivotalCategory (VecTwisted R G c)) :
    PivotalCategory (VecTwisted R G c) ≃ (G →* Rˣ) := by
  letI : Nonempty (PivotalCategory (VecTwisted R G c)) := ⟨P⟩
  exact (Equiv.smulConst P).symm.trans monoidalAutCharacterEquiv.toEquiv

/-- The character of `Q` relative to `P` is that of the automorphism `Q /ₛ P`. -/
@[simp]
theorem pivotalCategoryCharacterEquiv_apply (P Q : PivotalCategory (VecTwisted R G c)) :
    pivotalCategoryCharacterEquiv P Q = monoidalAutCharacter (Q /ₛ P) := by
  simp [pivotalCategoryCharacterEquiv]

/-- A character parametrizes the pivotal structure obtained by twisting the base structure. -/
@[simp]
theorem pivotalCategoryCharacterEquiv_symm_apply (P : PivotalCategory (VecTwisted R G c))
    (χ : G →* Rˣ) :
    (pivotalCategoryCharacterEquiv P).symm χ = characterMonoidalAut (c := c) χ • P := by
  simp [pivotalCategoryCharacterEquiv]

/-- Any two pivotal structures on `Vec^ω_G` differ by exactly one character of `G`. -/
theorem existsUnique_character_smul_eq (P Q : PivotalCategory (VecTwisted R G c)) :
    ∃! χ : G →* Rˣ, characterMonoidalAut (c := c) χ • P = Q := by
  simpa only [pivotalCategoryCharacterEquiv_symm_apply] using
    (pivotalCategoryCharacterEquiv P).symm.bijective.existsUnique Q

end Pivotal

end TauCeti.VecTwisted
