/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.FormParameter
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.HermitianForm
import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition

/-!
# Form parameters are quadratic functors on finitely generated projective modules

Let `J` be a module with involution on `M` over a ring `R`, and `S` a class of finitely generated
projective `R`-modules which contains `R`. This file proves that the category of quadratic functors
on `S` with cross-effect the `M`-valued pairings is equivalent to the category of form parameters
for `J`. A functor `F` corresponds to the form parameter on `F(R)`, and a form parameter to the
functor of its hermitian forms.

The reason is that the identity of a finitely generated projective module is a finite sum of maps
which factor through `R`, so that a quadratic functor is determined by its value at `R` and its
cross-effect. The class `S` need not be closed under direct sums or direct summands. Hence the
quadratic functors on finitely generated free modules are the same as those on finitely generated
projective modules.

## Main definitions

* `TauCeti.ModuleWithInvolution.QuadraticFunctor.evalSelf`: the functor which sends a quadratic
  functor `F` to the form parameter on `F(R)`.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor.equivalenceFormParameterCat`: the equivalence
  between quadratic functors and form parameters.

## Main results

* `TauCeti.ModuleWithInvolution.QuadraticFunctor.isIso_iff_bijective_app_self`: a morphism of
  quadratic functors on finitely generated projective modules is an isomorphism if and only if it is
  bijective at `R`.
* `TauCeti.ModuleWithInvolution.QuadraticFunctor.isEquivalence_restrict`: restriction to a smaller
  class of finitely generated projective modules which contains `R`, such as that of the finitely
  generated free modules, is an equivalence.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definition 4.2.26 and
  the discussion following it.
* M. Schlichting, *Higher K-theory of forms I. From rings to exact categories*, J. Inst. Math.
  Jussieu 20 (2021), 1205–1273, Lemma A.16.
-/

public section

universe w v u

open CategoryTheory Opposite

namespace TauCeti.ModuleWithInvolution.QuadraticFunctor

open FormParameter

variable {R : Type u} [Ring R] {M : Type v} {S : ObjectProperty (ModuleCat.{u} R)}
  (hR : S (ModuleCat.of R R))

section AddCommMonoid

variable [AddCommMonoid M] [Module R M] {J : ModuleWithInvolution R M}

/-- A morphism of quadratic functors on finitely generated projective modules is an isomorphism if
and only if it is bijective at `R`. -/
theorem isIso_iff_bijective_app_self (hS : S ≤ finiteProjectiveModules R)
    {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G) :
    IsIso α ↔ Function.Bijective (α.hom.app (op ⟨ModuleCat.of R R, hR⟩)) := by
  rw [isIso_iff_bijective_app]
  refine ⟨fun h ↦ h _, fun h P ↦ ?_⟩
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.1 (hS _ P.property)
  obtain ⟨n, r, s, -, -, hrs⟩ := Module.Finite.exists_comp_eq_id_of_projective R P.obj
  exact ⟨α.app_injective_of_comp_eq_id (X := ⟨ModuleCat.of R R, hR⟩) hrs h.injective,
    α.app_surjective_of_comp_eq_id (X := ⟨ModuleCat.of R R, hR⟩) hrs h.surjective⟩

/-- **Evaluation at `R`**: the functor which sends a quadratic functor `F` to the form parameter on
`F(R)`. -/
@[expose]
def evalSelf : QuadraticFunctor.{w} J S ⥤ FormParameterCat.{w} J where
  obj F := .of (F.str.formParameter hR)
  map α := FormParameterCat.ofHom (α.formParameter hR)
  map_id F := congrArg FormParameterCat.ofHom (Hom.formParameter_id hR F)
  map_comp α β := congrArg FormParameterCat.ofHom (Hom.formParameter_comp hR α β)

@[simp]
theorem evalSelf_obj (F : QuadraticFunctor.{w} J S) :
    (evalSelf hR).obj F = .of (F.str.formParameter hR) :=
  rfl

@[simp]
theorem evalSelf_map {F G : QuadraticFunctor.{w} J S} (α : F ⟶ G) :
    (evalSelf hR).map α = FormParameterCat.ofHom (α.formParameter hR) :=
  rfl

end AddCommMonoid

variable [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}

/-- The morphism from a quadratic functor `F` to the functor of hermitian forms with values in the
form parameter on `F(R)`. -/
def toHermitianFormFunctor (F : QuadraticFunctor.{max u v w} J S) :
    F ⟶ (F.str.formParameter hR).hermitianFormFunctor S where
  hom :=
    { app P := AddCommGrpCat.ofHom (F.str.toHermitianForm hR P.unop)
      naturality _ _ u := by
        ext x
        exact F.str.toHermitianForm_map hR u.unop x }
  app_transfer P φ := F.str.toHermitianForm_transfer hR P φ
  restriction_app P x := (HermitianForm.pairingHom_apply _).trans
    (F.str.pairing_toHermitianForm hR P x)

@[simp]
theorem toHermitianFormFunctor_hom_app_apply (F : QuadraticFunctor.{max u v w} J S)
    (P : S.FullSubcategory) (x : F.functor.obj (op P)) :
    (toHermitianFormFunctor.{w} hR F).hom.app (op P) x = F.str.toHermitianForm hR P x :=
  (rfl)

/-- On finitely generated projective modules, every hermitian form with values in the form parameter
on `F(R)` comes from a unique element of `F`. -/
theorem isIso_toHermitianFormFunctor (hS : S ≤ finiteProjectiveModules R)
    (F : QuadraticFunctor.{max u v w} J S) : IsIso (toHermitianFormFunctor.{w} hR F) := by
  refine (isIso_iff_bijective_app_self hR hS _).2 ?_
  -- At `R`, this is the inverse of the evaluation of hermitian forms at `1`.
  have h (x : F.functor.obj (op ⟨ModuleCat.of R R, hR⟩)) :
      F.str.toHermitianForm hR ⟨ModuleCat.of R R, hR⟩ x =
        (HermitianForm.selfEquiv (F.str.formParameter hR)).symm x :=
    (AddEquiv.eq_symm_apply _).2 <|
      (HermitianForm.selfEquiv_apply _).trans (F.str.toHermitianForm_self_apply_one hR x)
  exact (congrArg Function.Bijective (funext h)).mpr (AddEquiv.bijective _)

/-- The value at `1`, as a morphism to `Λ` from the form parameter on the hermitian forms on `R`
with values in `Λ`. -/
def hermitianFormFunctorEvalSelf {Q : Type w} [AddCommGroup Q] (Λ : J.FormParameter Q) :
    ((Λ.hermitianFormFunctor S).str.formParameter hR).Hom Λ where
  toFun h := HermitianForm.toFun (P := R) h 1
  map_zero' := HermitianForm.zero_apply _
  map_add' h h' := HermitianForm.add_apply (P := R) h h' 1
  map_action' r h := by
    have hr : LinearMap.toSpanSingleton R R r 1 = r • (1 : R) := by simp
    refine (congrArg (fun x ↦ HermitianForm.toFun (P := R) x 1)
      (QuadraticStructure.formParameter_action_apply hR _ r h)).trans ?_
    exact (HermitianForm.comap_apply _ _ _).trans
      ((congrArg h.toFun hr).trans (HermitianForm.apply_smul (P := R) h r 1))
  map_transfer' m := by
    refine (congrArg (fun x ↦ HermitianForm.toFun (P := R) x 1)
      (QuadraticStructure.formParameter_transfer_apply hR _ m)).trans ?_
    refine (HermitianForm.ofPairing_apply (P := R) _ _).trans (congrArg Λ.transfer ?_)
    rw [pairingSelfEquiv_apply, map_one, one_smul, one_apply_eq_self]
  restriction_map' h := by
    refine (HermitianForm.restriction_apply (P := R) h 1).trans (Eq.symm ?_)
    refine (QuadraticStructure.formParameter_restriction_apply hR _ h).trans ?_
    exact (J.pairingSelfEquiv_symm_apply _).trans
      (congrArg (fun φ : R →ₗ[R] J.FormDual R ↦ φ 1 1) (HermitianForm.pairingHom_apply (P := R) h))

@[simp]
theorem hermitianFormFunctorEvalSelf_apply {Q : Type w} [AddCommGroup Q] (Λ : J.FormParameter Q)
    (h : Λ.HermitianForm R) : hermitianFormFunctorEvalSelf hR (S := S) Λ h = h 1 :=
  (rfl)

/-- A hermitian form on `R` is determined by its value at `1`, which is arbitrary. -/
theorem hermitianFormFunctorEvalSelf_bijective {Q : Type w} [AddCommGroup Q]
    (Λ : J.FormParameter Q) :
    Function.Bijective (hermitianFormFunctorEvalSelf hR (S := S) Λ) := by
  have h : ⇑(hermitianFormFunctorEvalSelf hR (S := S) Λ) = HermitianForm.selfEquiv Λ :=
    funext fun h ↦ (HermitianForm.selfEquiv_apply h).symm
  exact h ▸ (HermitianForm.selfEquiv Λ).bijective

/-- **Form parameters are quadratic functors.** On a class of finitely generated projective modules
which contains `R`, the quadratic functors with cross-effect the pairings with values in `J` are
equivalent to the form parameters for `J`. A functor `F` corresponds to the form parameter on
`F(R)`, and a form parameter to the functor of its hermitian forms. -/
@[expose]
noncomputable def equivalenceFormParameterCat (hS : S ≤ finiteProjectiveModules R) :
    QuadraticFunctor.{max u v w} J S ≌ FormParameterCat.{max u v w} J where
  functor := evalSelf hR
  inverse := ofFormParameterCat S
  unitIso := NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (toHermitianFormFunctor.{w} hR F)
      (isIso_toHermitianFormFunctor.{w} hR hS F)) fun {F G} α ↦ by
        ext P x
        exact QuadraticStructure.toHermitianForm_app hR α P.unop x
  counitIso := NatIso.ofComponents
    (fun Λ ↦ @asIso _ _ _ _
      (FormParameterCat.ofHom (hermitianFormFunctorEvalSelf hR (S := S) Λ.formParameter))
      ((ConcreteCategory.isIso_iff_bijective _).2
        (hermitianFormFunctorEvalSelf_bijective hR Λ.formParameter))) fun {Λ Λ'} f ↦ by
          ext h
          refine (ConcreteCategory.comp_apply _ _ h).trans
            (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ h).symm)
          exact (congrArg (fun x ↦ HermitianForm.toFun (P := R) x 1)
            (Hom.formParameter_apply hR ((ofFormParameterCat S).map f) h)).trans
              (HermitianForm.map_apply f.hom h 1)
  functor_unitIso_comp F := by
    ext x
    refine (ConcreteCategory.comp_apply _ _ x).trans
      (Eq.trans ?_ (ConcreteCategory.id_apply x).symm)
    exact (congrArg (fun y ↦ HermitianForm.toFun (P := R) y 1)
      (Hom.formParameter_apply hR (toHermitianFormFunctor.{w} hR F) x)).trans
        (F.str.toHermitianForm_self_apply_one hR x)

section equivalenceFormParameterCat

variable (hS : S ≤ finiteProjectiveModules R)

@[simp]
theorem equivalenceFormParameterCat_functor :
    (equivalenceFormParameterCat.{w} (J := J) hR hS).functor = evalSelf hR :=
  rfl

@[simp]
theorem equivalenceFormParameterCat_inverse :
    (equivalenceFormParameterCat.{w} (J := J) hR hS).inverse = ofFormParameterCat S :=
  rfl

@[simp]
theorem equivalenceFormParameterCat_unitIso_hom_app (F : QuadraticFunctor.{max u v w} J S) :
    (equivalenceFormParameterCat.{w} hR hS).unitIso.hom.app F =
      toHermitianFormFunctor.{w} hR F :=
  rfl

@[simp]
theorem equivalenceFormParameterCat_counitIso_hom_app (Λ : FormParameterCat.{max u v w} J) :
    (equivalenceFormParameterCat.{w} hR hS).counitIso.hom.app Λ =
      FormParameterCat.ofHom (hermitianFormFunctorEvalSelf hR Λ.formParameter) :=
  rfl

end equivalenceFormParameterCat

/-- **Extension from free to projective modules.** Restriction of quadratic functors from a class of
finitely generated projective modules to a smaller class which contains `R`, such as that of the
finitely generated free modules, is an equivalence. -/
theorem isEquivalence_restrict {S' : ObjectProperty (ModuleCat.{u} R)}
    (hS : S ≤ finiteProjectiveModules R) (h : S' ≤ S) (hR' : S' (ModuleCat.of R R)) :
    (restrict.{max u v w} (J := J) h).IsEquivalence := by
  have h₁ : (ofFormParameterCat.{max u v w} (J := J) S).IsEquivalence :=
    (equivalenceFormParameterCat.{w} (h _ hR') hS).isEquivalence_inverse
  have h₂ : (ofFormParameterCat.{max u v w} (J := J) S').IsEquivalence :=
    (equivalenceFormParameterCat.{w} hR' (h.trans hS)).isEquivalence_inverse
  -- The components are the identities of `FormParameter.restrict_obj_hermitianFormFunctor`.
  have e : ofFormParameterCat.{max u v w} (J := J) S ⋙ restrict h ≅ ofFormParameterCat S' :=
    Iso.refl _
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (ofFormParameterCat.{max u v w} S) _

end TauCeti.ModuleWithInvolution.QuadraticFunctor
