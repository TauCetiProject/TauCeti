/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormParameter.Category
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Basic
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.Basic

/-!
# The quadratic functor of hermitian forms

Let `J` be a module with involution on `M` over a ring `R`, and `Λ` a form parameter for `J` on an
abelian group. The hermitian forms with values in `Λ` are a quadratic functor of the module, with
cross-effect the `M`-valued pairings: a pairing has an associated hermitian form, and a hermitian
form has an underlying pairing. This construction is functorial in `Λ`.

## Main definitions

* `TauCeti.ModuleWithInvolution.FormParameter.hermitianFormFunctor`: the quadratic functor of
  hermitian forms with values in a form parameter.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor.ofFormParameterCat`: its functoriality in the form
  parameter.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
-/

public section

universe w t v u

open CategoryTheory Opposite

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

namespace FormParameter

variable {Q : Type w} [AddCommGroup Q] (Λ : J.FormParameter Q)
  (S : ObjectProperty (ModuleCat.{t} R))

/-- **The quadratic functor of hermitian forms** with values in a form parameter `Λ`. Its body is
exposed so that the elements of its value at `P` are seen to be hermitian forms on `P`. -/
@[expose]
def hermitianFormFunctor : QuadraticFunctor.{max t v w} J S where
  -- By definition, the linear maps underlying `𝟙 P` and `u ≫ v` are `LinearMap.id` and the
  -- composite, and `AddCommGrpCat.ofHom f` has the values of `f`. So the lemmas on `comap` apply.
  functor :=
    { obj P := AddCommGrpCat.of (Λ.HermitianForm P.unop.obj)
      map u := AddCommGrpCat.ofHom (HermitianForm.comap u.unop.hom.hom)
      map_id P := AddCommGrpCat.hom_ext HermitianForm.comap_id
      map_comp u v :=
        AddCommGrpCat.hom_ext (HermitianForm.comap_comp u.unop.hom.hom v.unop.hom.hom) }
  str :=
    { transfer P := HermitianForm.ofPairing Λ
      restriction P := HermitianForm.pairingHom Λ P.obj
      transfer_formTranspose := by simp
      formTranspose_restriction := by simp
      restriction_transfer := by simp
      map_transfer u φ := HermitianForm.comap_ofPairing u.hom.hom φ
      restriction_map u h := by simp [HermitianForm.pairing_comap]
      map_add_apply u v h := by
        rw [HermitianForm.pairingHom_apply]
        exact HermitianForm.comap_add u.hom.hom v.hom.hom h }

@[simp]
theorem hermitianFormFunctor_map_apply {P P' : S.FullSubcategory} (u : P ⟶ P')
    (h : Λ.HermitianForm P'.obj) :
    (Λ.hermitianFormFunctor S).functor.map u.op h = HermitianForm.comap u.hom.hom h :=
  rfl

@[simp]
theorem hermitianFormFunctor_str_transfer (P : S.FullSubcategory) :
    (Λ.hermitianFormFunctor S).str.transfer P = HermitianForm.ofPairing Λ :=
  rfl

@[simp]
theorem hermitianFormFunctor_str_restriction (P : S.FullSubcategory) :
    (Λ.hermitianFormFunctor S).str.restriction P = HermitianForm.pairingHom Λ P.obj :=
  rfl

/-- The restriction of the functor of hermitian forms to a smaller class of modules is the functor
of hermitian forms on that class. -/
@[simp]
theorem restrict_obj_hermitianFormFunctor {S S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S) :
    (QuadraticFunctor.restrict h).obj (Λ.hermitianFormFunctor S) = Λ.hermitianFormFunctor S' :=
  rfl

end FormParameter

namespace QuadraticFunctor

open FormParameter

/-- The functor which sends a form parameter to the quadratic functor of its hermitian forms. -/
@[expose]
def ofFormParameterCat (S : ObjectProperty (ModuleCat.{t} R)) :
    FormParameterCat.{w} J ⥤ QuadraticFunctor.{max t v w} J S where
  obj Λ := Λ.formParameter.hermitianFormFunctor S
  -- The value of `hermitianFormFunctor` at `P` is by definition the group of hermitian forms on
  -- `P`, which `simp` does not see. So the following proofs apply the lemmas on hermitian forms
  -- directly.
  map f :=
    { hom :=
        { app P := AddCommGrpCat.ofHom (HermitianForm.map f.hom)
          naturality _ _ u := by
            ext h
            exact (HermitianForm.comap_map_comm f.hom u.unop.hom.hom h).symm }
      app_transfer P φ := HermitianForm.map_ofPairing f.hom φ
      restriction_app P h := (HermitianForm.pairingHom_apply _).trans <|
        (HermitianForm.pairing_map f.hom h).trans (HermitianForm.pairingHom_apply h).symm }
  map_id Λ := by
    ext P h
    exact DFunLike.congr_fun HermitianForm.map_id h
  map_comp f g := by
    ext P h
    exact DFunLike.congr_fun (HermitianForm.map_comp g.hom f.hom) h

-- This is not a `simp` lemma. Rewriting the object inside the type of a morphism or of an element
-- leaves terms to which neither `hermitianFormFunctor_map_apply` nor
-- `ofFormParameterCat_map_hom_app_apply` applies. The three lemmas after it are for `simp`.
theorem ofFormParameterCat_obj (S : ObjectProperty (ModuleCat.{t} R)) (Λ : FormParameterCat.{w} J) :
    (ofFormParameterCat S).obj Λ = Λ.formParameter.hermitianFormFunctor S :=
  rfl

@[simp]
theorem ofFormParameterCat_obj_functor_map_apply (S : ObjectProperty (ModuleCat.{t} R))
    (Λ : FormParameterCat.{w} J) {P P' : S.FullSubcategory} (u : P ⟶ P')
    (h : Λ.formParameter.HermitianForm P'.obj) :
    ((ofFormParameterCat S).obj Λ).functor.map u.op h = HermitianForm.comap u.hom.hom h :=
  hermitianFormFunctor_map_apply Λ.formParameter S u h

@[simp]
theorem ofFormParameterCat_obj_str_transfer (S : ObjectProperty (ModuleCat.{t} R))
    (Λ : FormParameterCat.{w} J) (P : S.FullSubcategory) :
    ((ofFormParameterCat S).obj Λ).str.transfer P = HermitianForm.ofPairing Λ.formParameter :=
  hermitianFormFunctor_str_transfer Λ.formParameter S P

@[simp]
theorem ofFormParameterCat_obj_str_restriction (S : ObjectProperty (ModuleCat.{t} R))
    (Λ : FormParameterCat.{w} J) (P : S.FullSubcategory) :
    ((ofFormParameterCat S).obj Λ).str.restriction P =
      HermitianForm.pairingHom Λ.formParameter P.obj :=
  hermitianFormFunctor_str_restriction Λ.formParameter S P

@[simp]
theorem ofFormParameterCat_map_hom_app_apply (S : ObjectProperty (ModuleCat.{t} R))
    {Λ Λ' : FormParameterCat.{w} J} (f : Λ ⟶ Λ') (P : S.FullSubcategory)
    (h : Λ.formParameter.HermitianForm P.obj) :
    ((ofFormParameterCat S).map f).hom.app (op P) h = HermitianForm.map f.hom h :=
  rfl

/-- The restriction to a smaller class of modules of the morphism between functors of hermitian
forms given by `f` is the one on that class. The two sides have the same type by
`FormParameter.restrict_obj_hermitianFormFunctor`. -/
@[simp]
theorem restrict_map_ofFormParameterCat_map {S S' : ObjectProperty (ModuleCat.{t} R)} (h : S' ≤ S)
    {Λ Λ' : FormParameterCat.{w} J} (f : Λ ⟶ Λ') :
    (restrict h).map ((ofFormParameterCat S).map f) = (ofFormParameterCat S').map f := by
  ext P x
  rw [restrict_map_hom, Functor.whiskerLeft_app]
  exact (ofFormParameterCat_map_hom_app_apply S f ((ObjectProperty.ιOfLE h).obj P.unop) x).trans
    (ofFormParameterCat_map_hom_app_apply S' f P.unop x).symm

end QuadraticFunctor

end TauCeti.ModuleWithInvolution
