/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Decomposition
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.FormParameter
public import TauCeti.Algebra.Module.Involution.QuadraticFunctor.HermitianForm
import TauCeti.Algebra.Category.ModuleCat.OfHom
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.LinearAlgebra.Pi.Retract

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
  -- So the identity of `P` is a finite sum of maps which factor through `R`.
  let p (j : Fin n) : P ⟶ ⟨ModuleCat.of R R, hR⟩ :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj j ∘ₗ s))
  let q (j : Fin n) : ⟨ModuleCat.of R R, hR⟩ ⟶ P :=
    ObjectProperty.homMk (ModuleCat.ofHom (r ∘ₗ LinearMap.single R (fun _ ↦ R) j))
  have hsum : ∑ j, ModuleCat.ofHom (LinearMap.proj j ∘ₗ s) ≫
      ModuleCat.ofHom (r ∘ₗ LinearMap.single R (fun _ ↦ R) j) = 𝟙 (ModuleCat.of R P.obj) := by
    simp only [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_sum,
      LinearMap.sum_comp_eq_id_of_comp_eq_id hrs, ModuleCat.ofHom_id]
  have hpq : ∑ j, p j ≫ q j = 𝟙 P := by
    refine S.ι.map_injective ?_
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    -- By definition, `S.ι` sends `P` to `P.obj` and a morphism to its underlying morphism.
    exact hsum
  exact ⟨α.app_injective_of_sum_comp_eq_id hpq fun _ ↦ h.injective,
    α.app_surjective_of_sum_comp_eq_id hpq fun _ ↦ h.surjective⟩

/-- **Evaluation at `R`**: the functor which sends a quadratic functor `F` to the form parameter on
`F(R)`. Its body is exposed because the two sides of `evalSelf_map` have the same type only by
unfolding the values of this functor at objects. -/
@[expose]
noncomputable def evalSelf : QuadraticFunctor.{w} J S ⥤ FormParameterCat.{w} J where
  obj F := .of (F.str.formParameter hR)
  map α := FormParameterCat.ofHom (α.formParameter hR)
  map_id F := by
    ext x
    simp
  map_comp α β := by
    ext x
    simp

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
noncomputable def toHermitianFormFunctor (F : QuadraticFunctor.{max u v w} J S) :
    F ⟶ (F.str.formParameter hR).hermitianFormFunctor S where
  hom :=
    { app P := AddCommGrpCat.ofHom (F.str.toHermitianForm hR P.unop)
      naturality _ _ u := by
        ext x
        -- The value of a composite at `x` is the composite of the values, by definition. `simp`
        -- does not see that the values of `hermitianFormFunctor` are hermitian forms.
        exact F.str.toHermitianForm_map hR u.unop x }
  -- The next two fields use the definition of `hermitianFormFunctor`, and that by definition
  -- `AddCommGrpCat.ofHom f` has the values of `f`. Here `rw` fails for the reason given above.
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
      (toHermitianFormFunctor.{w} hR F).hom.app (op ⟨ModuleCat.of R R, hR⟩) x =
        (HermitianForm.selfEquiv (F.str.formParameter hR)).symm x :=
    (toHermitianFormFunctor_hom_app_apply hR F _ x).trans <| (AddEquiv.eq_symm_apply _).2 <|
      (HermitianForm.selfEquiv_apply _).trans (F.str.toHermitianForm_self_apply_one hR x)
  rw [funext h]
  exact AddEquiv.bijective _

/-! ### Evaluation of hermitian forms at `1`

The following lemmas compute the values at `1` of the operations of the form parameter on the
hermitian forms on `R`. They are stated for `Λ.HermitianForm R`. The value of the functor at `R` is
the type of hermitian forms on `ModuleCat.of R R`, which is equal to it by definition, but whose
module structure is not syntactically that of `R`. So `simp` and `rw` cannot pass from the one to
the other, and each proof first states the operation as an equation between hermitian forms on
`R`. -/

section selfEquiv

variable {Q : Type w} [AddCommGroup Q] (Λ : J.FormParameter Q)

private theorem selfEquiv_formParameter_action (r : R) (h : Λ.HermitianForm R) :
    HermitianForm.selfEquiv Λ (((Λ.hermitianFormFunctor S).str.formParameter hR).action r h) =
      Λ.action r (HermitianForm.selfEquiv Λ h) := by
  have e : ((Λ.hermitianFormFunctor S).str.formParameter hR).action r h =
      HermitianForm.comap (LinearMap.toSpanSingleton R R r) h :=
    ((Λ.hermitianFormFunctor S).str.formParameter_action_apply hR r h).trans <|
      congrArg (HermitianForm.comap · h)
        (ModuleCat.fullSubcategoryHomSelfAddEquiv_symm_apply_hom_hom hR
          (P := ⟨ModuleCat.of R R, hR⟩) r)
  rw [e]
  simp [← HermitianForm.apply_smul]

private theorem selfEquiv_formParameter_transfer (m : M) :
    HermitianForm.selfEquiv Λ (((Λ.hermitianFormFunctor S).str.formParameter hR).transfer m) =
      Λ.transfer m := by
  have e : ((Λ.hermitianFormFunctor S).str.formParameter hR).transfer m =
      HermitianForm.ofPairing Λ (J.pairingSelfEquiv m) :=
    (Λ.hermitianFormFunctor S).str.formParameter_transfer_apply hR m
  rw [e]
  simp

private theorem restriction_selfEquiv (h : Λ.HermitianForm R) :
    Λ.restriction (HermitianForm.selfEquiv Λ h) =
      ((Λ.hermitianFormFunctor S).str.formParameter hR).restriction h := by
  have e : ((Λ.hermitianFormFunctor S).str.formParameter hR).restriction h =
      J.pairingSelfEquiv.symm (HermitianForm.pairingHom Λ R h) :=
    (Λ.hermitianFormFunctor S).str.formParameter_restriction_apply hR h
  rw [e]
  simp

/-- The value at `1`, as a morphism to `Λ` from the form parameter on the hermitian forms on `R`
with values in `Λ`. -/
def hermitianFormFunctorEvalSelf : ((Λ.hermitianFormFunctor S).str.formParameter hR).Hom Λ where
  toAddMonoidHom := (HermitianForm.selfEquiv Λ).toAddMonoidHom
  map_action' := selfEquiv_formParameter_action hR Λ
  map_transfer' := selfEquiv_formParameter_transfer hR Λ
  restriction_map' := restriction_selfEquiv hR Λ

@[simp]
theorem hermitianFormFunctorEvalSelf_apply (h : Λ.HermitianForm R) :
    hermitianFormFunctorEvalSelf hR (S := S) Λ h = h 1 :=
  -- By the definition of `hermitianFormFunctorEvalSelf`, its map is `HermitianForm.selfEquiv Λ`.
  HermitianForm.selfEquiv_apply h

/-- A hermitian form on `R` is determined by its value at `1`, which is arbitrary. -/
theorem hermitianFormFunctorEvalSelf_bijective :
    Function.Bijective (hermitianFormFunctorEvalSelf hR (S := S) Λ) := by
  have e (h : Λ.HermitianForm R) :
      hermitianFormFunctorEvalSelf hR (S := S) Λ h = HermitianForm.selfEquiv Λ h := by
    rw [hermitianFormFunctorEvalSelf_apply, HermitianForm.selfEquiv_apply]
  rw [funext e]
  exact (HermitianForm.selfEquiv Λ).bijective

private theorem hermitianFormFunctorEvalSelf_formParameter_map {Λ Λ' : FormParameterCat.{w} J}
    (f : Λ ⟶ Λ') (h : Λ.formParameter.HermitianForm R) :
    hermitianFormFunctorEvalSelf hR Λ'.formParameter
        (((ofFormParameterCat S).map f).formParameter hR h) =
      f.hom (hermitianFormFunctorEvalSelf hR (S := S) Λ.formParameter h) := by
  have e : ((ofFormParameterCat S).map f).formParameter hR h = HermitianForm.map f.hom h :=
    Hom.formParameter_apply hR ((ofFormParameterCat S).map f) h
  rw [e]
  simp

/-- The value at `1` is natural in the form parameter. -/
private theorem hermitianFormFunctorEvalSelf_comp_formParameter {Λ Λ' : FormParameterCat.{w} J}
    (f : Λ ⟶ Λ') :
    (hermitianFormFunctorEvalSelf hR Λ'.formParameter).comp
        (((ofFormParameterCat S).map f).formParameter hR) =
      f.hom.comp (hermitianFormFunctorEvalSelf hR Λ.formParameter) :=
  FormParameter.Hom.ext fun h ↦ (FormParameter.Hom.comp_apply _ _ h).trans <|
    (hermitianFormFunctorEvalSelf_formParameter_map hR f h).trans
      (FormParameter.Hom.comp_apply _ _ h).symm

/-- The hermitian form on `R` of an element of `F(R)` has this element as its value at `1`. -/
private theorem hermitianFormFunctorEvalSelf_comp_toHermitianFormFunctor
    (F : QuadraticFunctor.{max u v w} J S) :
    (hermitianFormFunctorEvalSelf hR (F.str.formParameter hR)).comp
        ((toHermitianFormFunctor.{w} hR F).formParameter hR) = .id (F.str.formParameter hR) := by
  ext x
  simpa using F.str.toHermitianForm_self_apply_one hR x

end selfEquiv

/-! ### The equivalence -/

/-- **Form parameters are quadratic functors.** On a class of finitely generated projective modules
which contains `R`, the quadratic functors with cross-effect the pairings with values in `J` are
equivalent to the form parameters for `J`. A functor `F` corresponds to the form parameter on
`F(R)`, and a form parameter to the functor of its hermitian forms. Its body is exposed because the
two sides of `equivalenceFormParameterCat_unitIso_hom_app`, and those of
`equivalenceFormParameterCat_counitIso_hom_app`, have the same type only by unfolding the two
functors of the equivalence. -/
@[expose]
noncomputable def equivalenceFormParameterCat (hS : S ≤ finiteProjectiveModules R) :
    QuadraticFunctor.{max u v w} J S ≌ FormParameterCat.{max u v w} J where
  functor := evalSelf hR
  inverse := ofFormParameterCat S
  unitIso := NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (toHermitianFormFunctor.{w} hR F)
      (isIso_toHermitianFormFunctor.{w} hR hS F)) fun {F G} α ↦ by
        ext P x
        -- This uses the definitions of `asIso`, `evalSelf` and `ofFormParameterCat`. `simp` does
        -- not see that the values of `ofFormParameterCat` are functors of hermitian forms.
        exact QuadraticStructure.toHermitianForm_app hR α P.unop x
  counitIso := NatIso.ofComponents
    (fun Λ ↦ @asIso _ _ _ _
      (FormParameterCat.ofHom (hermitianFormFunctorEvalSelf hR (S := S) Λ.formParameter))
      ((ConcreteCategory.isIso_iff_bijective _).2
        (hermitianFormFunctorEvalSelf_bijective hR Λ.formParameter))) fun f ↦ by
          -- Both sides are `ofHom` of compositions, by `evalSelf_map`, `asIso_hom` and the
          -- definition of `≫`. Here `rw` and `simp` fail, because the objects `(evalSelf hR).obj F`
          -- and `.of (F.str.formParameter hR)` agree only after unfolding `evalSelf`.
          exact congrArg FormParameterCat.ofHom
            (hermitianFormFunctorEvalSelf_comp_formParameter hR f)
  functor_unitIso_comp F := by
    -- As for `counitIso`, with the components of the two isomorphisms from
    -- `NatIso.ofComponents_hom_app`.
    exact congrArg FormParameterCat.ofHom
      (hermitianFormFunctorEvalSelf_comp_toHermitianFormFunctor hR F)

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
  -- The components are identities, because the two sides of `restrict_obj_hermitianFormFunctor` are
  -- equal by definition. So naturality says that the two functors agree on morphisms.
  have e : ofFormParameterCat.{max u v w} (J := J) S ⋙ restrict h ≅ ofFormParameterCat S' :=
    NatIso.ofComponents (fun Λ ↦ eqToIso (restrict_obj_hermitianFormFunctor Λ.formParameter h))
      fun f ↦ (Category.comp_id _).trans <|
        (restrict_map_ofFormParameterCat_map h f).trans (Category.id_comp _).symm
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left (ofFormParameterCat.{max u v w} S) _

end TauCeti.ModuleWithInvolution.QuadraticFunctor
