/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monad.LiftedComparison
public import TauCeti.CategoryTheory.Monoidal.AdjunctionRetraction
public import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra
public import TauCeti.CategoryTheory.Monoidal.Functor.RightMod
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Reconstruction from the canonical right-module lift

An additive strong monoidal functor between abelian categories is monadic when its right
adjoint preserves finite colimits and every target object is a quotient of an image.  If the
source is right rigid, the projection formula identifies the resulting monad with tensoring by
the right adjoint's value at the unit.  Consequently the actual canonical lift to right modules
over that value is an equivalence.

For the centre forgetful functor, the scalar is the monoid underlying the canonical commutative
algebra `Center.rightAdjointCommMon`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalOpposite

universe v u u'

namespace CategoryTheory

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D]
  {F : C ⥤ D} {R : D ⥤ C}

/-- An additive right adjoint preserves finite colimits when the left adjoint preserves
projective objects and the source has enough projectives. -/
theorem Adjunction.rightAdjoint_preservesFiniteColimits [Abelian C] [Abelian D]
    [EnoughProjectives C] (adj : F ⊣ R) [F.PreservesProjectiveObjects] [F.Additive] :
    PreservesFiniteColimits R := by
  let : R.IsRightAdjoint := adj.isRightAdjoint
  let : R.Additive := adj.right_adjoint_additive
  let : R.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects adj
  let : R.PreservesHomology := R.preservesHomology_of_preservesEpis_and_kernels
  exact R.preservesFiniteColimits_of_preservesHomology

/-- If every projective is injective and is a subquotient of an image, every object is a quotient
of an image. -/
theorem Functor.quotientGeneration_of_projective_subquotients [EnoughProjectives D]
    (hInjective : ∀ P : D, Projective P → Injective P)
    (hDominant : ∀ P : D, Projective P →
      ∃ (X : C) (S : D) (i : S ⟶ F.obj X) (p : S ⟶ P), Mono i ∧ Epi p)
    (Y : D) : ∃ (X : C) (e : F.obj X ⟶ Y), Epi e := by
  obtain ⟨pres⟩ := EnoughProjectives.presentation Y
  obtain ⟨X, S, i, p, hi, hp⟩ := hDominant pres.p inferInstance
  let : Injective pres.p := hInjective pres.p inferInstance
  let : Mono i := hi
  let : Epi p := hp
  let extension := Injective.factorThru p i
  have he : Epi extension := epi_of_epi_fac (Injective.comp_factorThru p i)
  exact ⟨X, extension ≫ pres.f, epi_comp _ _⟩

/-- Quotients from the left adjoint's image make the adjunction monadic under the projective
exactness hypotheses. -/
theorem Adjunction.isEquivalence_comparison_of_projective_quotients [Abelian C] [Abelian D]
    [EnoughProjectives C] (adj : F ⊣ R) [F.PreservesProjectiveObjects] [F.Additive]
    (hquotient : ∀ Y : D, ∃ (X : C) (e : F.obj X ⟶ Y), Epi e) :
    (Monad.comparison adj).IsEquivalence := by
  let : ∀ Y, Epi (adj.counit.app Y) := by
    intro Y
    obtain ⟨X, e, he⟩ := hquotient Y
    have hf : F.map (adj.homEquiv X Y e) ≫ adj.counit.app Y = e := by
      simpa only [Adjunction.homEquiv_counit] using (adj.homEquiv X Y).symm_apply_apply e
    exact epi_of_epi_fac hf
  let : R.Faithful := adj.faithful_R_of_epi_counit_app
  let : PreservesFiniteColimits R := adj.rightAdjoint_preservesFiniteColimits
  let : Monad.HasCoequalizerOfIsSplitPair R := ⟨by intros; infer_instance⟩
  let : Monad.PreservesColimitOfIsSplitPair R := ⟨by intros; infer_instance⟩
  exact (Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms adj).eqv

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [R.LaxMonoidal]

/-- Transport the adjunction through the actual forgetful isomorphism of the canonical
right-module lift. -/
@[expose] noncomputable def rightModLiftAdjunction (adj : F ⊣ R) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    F ⊣ R.toRightModOfUnit ⋙ Mod.forget _ ⋙ unmopFunctor C := by
  letI := Functor.monObjObj (F := R) (𝟙_ D)
  exact adj.ofNatIsoRight R.toRightModOfUnitForgetIso.symm

/-- The lifted monad object has the original right adjoint's carrier. -/
theorem rightModLiftAdjunction_toMonad_obj (adj : F ⊣ R) (X : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    (rightModLiftAdjunction adj).toMonad.obj X = R.obj (F.obj X) := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  change (R.toRightModOfUnit.obj (F.obj X)).X.unmop = R.obj (F.obj X)
  exact congrArg MonoidalOpposite.unmop (R.toRightModOfUnit_obj_X (F.obj X))

/-- After the public carrier identifications, the lifted monad comparison is exactly the unit
followed by the right unit action. -/
theorem liftedMonadHom_rightModOfUnit_app (adj : F ⊣ R) (X : C) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    ((rightModLiftAdjunction adj).liftedMonadHom
        (TauCeti.freeRightModAdjunction (R.obj (𝟙_ D)))).app X ≫
      (eqToHom (R.toRightModOfUnit_obj_X (F.obj X))).unmop =
      adj.unit.app X ▷ R.obj (𝟙_ D) ≫ R.rightUnitAction (F.obj X) := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  let b := TauCeti.freeRightModAdjunction (R.obj (𝟙_ D))
  change ((rightModLiftAdjunction adj).liftedMonadHom b).app X ≫
    (eqToHom (R.toRightModOfUnit_obj_X (F.obj X))).unmop = _
  rw [Adjunction.liftedMonadHom_app, Adjunction.homEquiv_counit, Functor.map_comp]
  change ((rightModLiftAdjunction adj).unit.app X ▷ R.obj (𝟙_ D) ≫
    (b.counit.app (R.toRightModOfUnit.obj (F.obj X))).hom.unmop) ≫
      (eqToHom (R.toRightModOfUnit_obj_X (F.obj X))).unmop = _
  rw [TauCeti.freeRightModAdjunction_counit_app_hom]
  let p := R.toRightModOfUnit_obj_X (F.obj X)
  let d := (eqToHom (congrArg
    (fun T ↦ MonoidalOpposite.mop (R.obj (𝟙_ D)) ⊗ T) p.symm)).unmop
  have haction : d ≫ (R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop ≫
      (eqToHom p).unmop =
        R.rightUnitAction (F.obj X) := by
    simpa only [d, p, unmop_comp, Quiver.Hom.unmop_mop] using congrArg Quiver.Hom.unmop
      (R.toRightModOfUnit_obj_mod_smul (F.obj X))
  have hunit : (rightModLiftAdjunction adj).unit.app X ▷ R.obj (𝟙_ D) =
      adj.unit.app X ▷ R.obj (𝟙_ D) ≫ d := by
    have transport_tensor {T : Cᴹᵒᵖ} {Y : C} (q : T = MonoidalOpposite.mop Y) :
        (eqToHom q.symm).unmop ▷ R.obj (𝟙_ D) =
          (eqToHom (congrArg
            (fun S ↦ MonoidalOpposite.mop (R.obj (𝟙_ D)) ⊗ S) q.symm)).unmop := by
      subst T
      simp only [eqToHom_refl, unmop_id, MonoidalCategory.id_whiskerRight]
      change 𝟙 (Y ⊗ R.obj (𝟙_ D)) = 𝟙 (Y ⊗ R.obj (𝟙_ D))
      rfl
    have htransport : (eqToHom p.symm).unmop ▷ R.obj (𝟙_ D) = d :=
      transport_tensor p
    change (adj.unit.app X ≫ R.toRightModOfUnitForgetIso.inv.app (F.obj X)) ▷
      R.obj (𝟙_ D) = _
    rw [comp_whiskerRight, Functor.toRightModOfUnitForgetIso_inv_app]
    exact congrArg (fun f ↦ adj.unit.app X ▷ R.obj (𝟙_ D) ≫ f) htransport
  calc
    ((rightModLiftAdjunction adj).unit.app X ▷ R.obj (𝟙_ D) ≫
        (R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop) ≫ (eqToHom p).unmop =
      (rightModLiftAdjunction adj).unit.app X ▷ R.obj (𝟙_ D) ≫
        ((R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop ≫
          (eqToHom p).unmop) := Category.assoc _ _ _
    _ = (adj.unit.app X ▷ R.obj (𝟙_ D) ≫ d) ≫
        ((R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop ≫
          (eqToHom p).unmop) := congrArg (fun f ↦ f ≫
            ((R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop ≫
              (eqToHom p).unmop)) hunit
    _ = adj.unit.app X ▷ R.obj (𝟙_ D) ≫
        (d ≫ (R.toRightModOfUnit.obj (F.obj X)).mod.smul.unmop ≫
          (eqToHom p).unmop) := by simp only [Category.assoc]
    _ = _ := by rw [haction]

/-- If the projection comparison is invertible, the canonical right-module lift is an
equivalence. -/
theorem Adjunction.isEquivalence_toRightModOfUnit_of_quotients [Abelian C] [Abelian D]
    [EnoughProjectives C] (adj : F ⊣ R) [F.PreservesProjectiveObjects] [F.Additive]
    (hquotient : ∀ Y : D, ∃ (X : C) (e : F.obj X ⟶ Y), Epi e)
    (hprojection : ∀ X : C,
      IsIso (adj.unit.app X ▷ R.obj (𝟙_ D) ≫ R.rightUnitAction (F.obj X))) :
    letI := Functor.monObjObj (F := R) (𝟙_ D)
    R.toRightModOfUnit.IsEquivalence := by
  let := Functor.monObjObj (F := R) (𝟙_ D)
  let a := rightModLiftAdjunction adj
  let b := TauCeti.freeRightModAdjunction (R.obj (𝟙_ D))
  let : (Monad.comparison a).IsEquivalence :=
    a.isEquivalence_comparison_of_projective_quotients hquotient
  let : ∀ X : C, IsIso ((a.liftedMonadHom b).app X) := by
    intro X
    let e₂ := (eqToHom (R.toRightModOfUnit_obj_X (F.obj X))).unmop
    have hcomp : IsIso ((a.liftedMonadHom b).app X ≫ e₂) :=
      (liftedMonadHom_rightModOfUnit_app adj X).symm ▸ hprojection X
    have he₂ : IsIso e₂ := by
      dsimp only [e₂]
      infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ e₂ he₂ hcomp
  exact a.isEquivalence_of_isIso_liftedMonadHom_app b

end Monoidal

section Rigid

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [RightRigidCategory C]

/-- For the lax monoidal structure induced by the adjunction, the projection comparison is the
rigid tensor identity followed by the right unitor. -/
theorem Adjunction.tensorUnitComparison_eq_tensorIdentityIso (adj : F ⊣ R) (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    adj.tensorUnitComparison X =
      (adj.tensorIdentityIso X Xᘁ).hom.app (𝟙_ D) ≫ R.map (ρ_ (F.obj X)).hom := by
  let := adj.rightAdjointLaxMonoidal
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_right_symm]
  change (adj.homEquiv (X ⊗ R.obj (𝟙_ D)) (F.obj X)).symm
      (adj.tensorUnitComparison X) =
    (adj.homEquiv (X ⊗ R.obj (𝟙_ D)) (F.obj X ⊗ 𝟙_ D)).symm
      ((adj.tensorIdentityIso X Xᘁ).hom.app (𝟙_ D)) ≫ (ρ_ (F.obj X)).hom
  rw [adj.homEquiv_symm_tensorIdentityIso_hom_app]
  simp only [Adjunction.tensorUnitComparison_def, Functor.rightUnitAction_def,
    Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [adj.counit_naturality, adj.map_μ_comp_counit_app_tensor_assoc]
  change F.map (adj.unit.app X ▷ R.obj (𝟙_ D)) ≫
      Functor.OplaxMonoidal.δ F ((F ⋙ R).obj X) (R.obj (𝟙_ D)) ≫
        (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (𝟙_ D)) ≫
          (ρ_ (F.obj X)).hom = _
  have hn := (Functor.OplaxMonoidal.δ_natural_left F (adj.unit.app X)
    (R.obj (𝟙_ D))).symm
  calc
    _ = (Functor.OplaxMonoidal.δ F ((𝟭 C).obj X) (R.obj (𝟙_ D)) ≫
          F.map (adj.unit.app X) ▷ F.obj (R.obj (𝟙_ D))) ≫
        (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (𝟙_ D)) ≫
          (ρ_ (F.obj X)).hom := by
            simpa only [Category.assoc] using congrArg (fun f ↦ f ≫
              (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (𝟙_ D)) ≫
                (ρ_ (F.obj X)).hom) hn
    _ = _ := by
      simp only [Category.assoc, MonoidalCategory.tensorHom_def,
        ← MonoidalCategory.comp_whiskerRight_assoc]
      have htri : (F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X)) ▷
          F.obj (R.obj (𝟙_ D)) = 𝟙 (F.obj X ⊗ F.obj (R.obj (𝟙_ D))) := by
        calc
          _ = 𝟙 (F.obj X) ▷ F.obj (R.obj (𝟙_ D)) := congrArg
            (fun f ↦ f ▷ F.obj (R.obj (𝟙_ D))) (adj.left_triangle_components X)
          _ = _ := MonoidalCategory.id_whiskerRight _ _
      rw [htri]
      change Functor.OplaxMonoidal.δ F X (R.obj (𝟙_ D)) ≫
        𝟙 (F.obj X ⊗ F.obj (R.obj (𝟙_ D))) ≫
          F.obj X ◁ adj.counit.app (𝟙_ D) ≫ (ρ_ (F.obj X)).hom = _
      rw [Category.id_comp]

/-- In a right rigid source, every canonical projection comparison for the induced right-adjoint
lax monoidal structure is invertible. -/
theorem Adjunction.isIso_tensorUnitComparison (adj : F ⊣ R) (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    IsIso (adj.tensorUnitComparison X) := by
  let := adj.rightAdjointLaxMonoidal
  rw [adj.tensorUnitComparison_eq_tensorIdentityIso X]
  infer_instance

/-- Projective subquotient dominance reconstructs the source as canonical right modules over the
right adjoint's value at the tensor unit. -/
theorem Adjunction.isEquivalence_toRightModOfUnit_of_projective_subquotients
    [Abelian C] [Abelian D] [EnoughProjectives C] [EnoughProjectives D]
    (adj : F ⊣ R) [F.PreservesProjectiveObjects] [F.Additive]
    (hInjective : ∀ P : D, Projective P → Injective P)
    (hDominant : ∀ P : D, Projective P →
      ∃ (X : C) (S : D) (i : S ⟶ F.obj X) (p : S ⟶ P), Mono i ∧ Epi p) :
    letI := adj.rightAdjointLaxMonoidal
    R.toRightModOfUnit.IsEquivalence := by
  let := adj.rightAdjointLaxMonoidal
  apply adj.isEquivalence_toRightModOfUnit_of_quotients
    (F.quotientGeneration_of_projective_subquotients hInjective hDominant)
  intro X
  rw [← adj.tensorUnitComparison_def X]
  exact adj.isIso_tensorUnitComparison X

end Rigid

end CategoryTheory
