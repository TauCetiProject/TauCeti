/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Tensor products under pushforward along a left adjoint of sites

Let `F : C ⥤ D` and `G : D ⥤ C` be continuous functors with `F ⊣ G`. Let `φ : S ⟶ F_* R` and
`ψ : R ⟶ G_* S` be maps of sheaves of rings. For the inclusion of an open subset, `F` sends
an open in the subset to the corresponding open of the ambient space, and pushforward along
the canonical `φ` restricts module sheaves to the subset.

The tensor comparison `φ_* M ⊗ φ_* N ⟶ φ_* (M ⊗ N)` is invertible as soon as `φ` and `ψ`
are compatible with the counit of the site adjunction
(`CategoryTheory.Adjunction.isIso_pushforward_μ`). This identity makes the transpose of `ψ`
a section of `φ`. More generally, `SheafOfModules.isIso_pushforward_μ_of_surjective` applies to
any continuous and cocontinuous functor with a sectionwise surjective coefficient map.

When both coefficient identities hold, `SheafOfModules.pushforwardPushforwardAdj` gives
`φ_* ⊣ ψ_*` on module sheaves. Its unit and counit respect the canonical tensor comparisons
(`CategoryTheory.Adjunction.pushforwardPushforwardAdj_unit_app_tensor` and
`CategoryTheory.Adjunction.pushforwardPushforwardAdj_counit_app_tensor`). The inverse of the
tensor comparison for `φ_*` is then the mate of the comparison for `ψ_*`
(`CategoryTheory.Adjunction.inv_pushforward_μ`).

## References

* G. M. Kelly, *Doctrinal adjunction*, Lecture Notes in Mathematics 420 (1974).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open SheafOfModules (pushforward pushforwardCompHom pushforwardIdHom pushforwardPushforwardAdj
  pushforward_μ_app_tmul)
open TauCeti.SheafOfModules (ringCatSheaf tensor_hom_ext presheafPushforward
  sheafificationForgetAdjunction_unit_app forget_μ)

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}

namespace SheafOfModules

variable (φ : ringCatSheaf S ⟶
    (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
  (hφ : ∀ U, Function.Surjective (φ.hom.app U))

include hφ

/-- A sectionwise surjective coefficient map makes the tensor comparison of the underlying
presheaf pushforward invertible. -/
theorem isIso_presheafPushforward_μ_of_surjective
    (M N : PresheafOfModules.{u} (ringCatSheaf R).obj) :
    IsIso (μ (presheafPushforward.{u} φ) M N) := by
  let P := presheafPushforward.{u} (R := R) (S := S) φ
  have hμ (U : Cᵒᵖ) : IsIso ((μ P M N).app U) := by
    let f : S.obj.obj U →+* R.obj.obj (F.op.obj U) := (φ.hom.app U).hom
    let := f.toAlgebra
    let X := M.obj (F.op.obj U)
    let Y := N.obj (F.op.obj U)
    -- The actions by S on the two factors are defined by composition with f.
    let : Module (S.obj.obj U) X := Module.compHom X f
    let : Module (S.obj.obj U) Y := Module.compHom Y f
    have : IsScalarTower (S.obj.obj U) (R.obj.obj (F.op.obj U)) X :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower (S.obj.obj U) (R.obj.obj (F.op.obj U)) Y :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : TensorProduct.CompatibleSMul (S.obj.obj U) (R.obj.obj (F.op.obj U)) X Y :=
      .of_algebraMap_surjective X Y (hφ U)
    let e := TensorProduct.equivOfCompatibleSMul (S.obj.obj U) (R.obj.obj (F.op.obj U))
      (S.obj.obj U) X Y
    -- On pure tensors the inverse equivalence and the comparison both keep the two factors.
    have h : ((μ P M N).app U).hom = e.symm.toLinearMap := by
      refine TensorProduct.ext' (h := e.symm.toLinearMap) ?_
      intro x y
      exact presheafPushforward_μ_app_tmul φ M N U x y
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    -- Expose the linear map behind the concrete morphism to apply the equality above.
    change Function.Bijective ((μ P M N).app U).hom
    rw [h]
    exact e.symm.bijective
  exact (PresheafOfModules.isoMk (fun U ↦ asIso ((μ P M N).app U))
    (fun _ _ f ↦ (μ P M N).naturality f)).isIso_hom

/-- A continuous and cocontinuous functor with sectionwise surjective coefficient map
preserves tensor products of module sheaves under pushforward. -/
theorem isIso_pushforward_μ_of_surjective [F.IsCocontinuous J K]
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso (μ (pushforward φ) M N) := by
  let P := presheafPushforward.{u} (R := R) (S := S) φ
  have hi : IsIso (μ P M.val N.val) := isIso_presheafPushforward_μ_of_surjective φ hφ M.val N.val
  let L := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf S).obj)
  let T := M.val ⊗ N.val
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app T
  have hη : IsIso (L.map (P.map η)) := by
    -- Sheafification inverts the maps locally bijective on underlying additive presheaves.
    change ((MorphismProperty.isomorphisms _).inverseImage L) (P.map η)
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    -- On additive presheaves the scalar restriction disappears, leaving precomposition.
    change J.W (Functor.whiskerLeft F.op ((PresheafOfModules.toPresheaf _).map η))
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (J.W_iff_isLocallyBijective _).mpr
      ⟨Presheaf.isLocallyInjective_whisker J K F (toSheafify K T.presheaf),
        Presheaf.isLocallySurjective_whisker J K F (toSheafify K T.presheaf)⟩
  -- The pushforward of an underlying presheaf and the underlying presheaf of a pushforward
  -- agree after unfolding the forgetful functor, so use `erw` across that identification.
  erw [pushforward_μ φ, forget_μ R M N, sheafificationForgetAdjunction_unit_app R T,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]
  have h₁ : IsIso (L.map (μ P M.val N.val)) := by infer_instance
  have h₂ : IsIso (L.map (P.map ((SheafOfModules.forget (ringCatSheaf R)).map
      (M.tensorUnderlyingIso N).inv))) := by infer_instance
  exact IsIso.comp_isIso' (Iso.isIso_hom _)
    (IsIso.comp_isIso' (IsIso.comp_isIso' h₁ (IsIso.comp_isIso' hη h₂)) (Iso.isIso_hom _))

end SheafOfModules

namespace CategoryTheory.Adjunction

variable {G : D ⥤ C} [G.IsContinuous K J] (adj : F ⊣ G)
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))
  (ψ : ringCatSheaf R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj (ringCatSheaf S))

variable (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom (ringCatSheaf R) ≫
        (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app (ringCatSheaf R) =
      pushforwardCompHom ψ φ)

include H₁ in
/-- Pushforward along a left adjoint of sites commutes with tensor products when the coefficient
maps satisfy the counit identity. -/
theorem isIso_pushforward_μ (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    IsIso (μ (pushforward φ) M N) := by
  have : F.IsCocontinuous J K :=
    (adj.isCocontinuous_iff_coverPreserving J K).2 (.of_isContinuous G K J)
  have hφ (U : Cᵒᵖ) : Function.Surjective (φ.hom.app U) := by
    let a := adj.sheafPushforwardContinuous (E := RingCat.{u}) J K
    have h : (a.homEquiv _ _).symm ψ ≫ φ = 𝟙 _ := by
      apply (a.homEquiv _ _).injective
      rw [homEquiv_naturality_right, Equiv.apply_symm_apply, homEquiv_id]
      exact H₁.symm
    exact fun x ↦ ⟨_, ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.app U) h) x⟩
  exact SheafOfModules.isIso_pushforward_μ_of_surjective φ hφ M N

variable (H₂ : haveI := Functor.isContinuous_comp F G J K J
    pushforwardCompHom φ ψ ≫
        (Functor.sheafPushforwardContinuousNatTrans adj.unit _ _ _).app (ringCatSheaf S) =
      pushforwardIdHom (ringCatSheaf S))

/-- The unit `M ⟶ ψ_* φ_* M` of the adjunction between pushforwards is compatible with the tensor
maps of the two pushforwards. On sections both sides send `m ⊗ n` to its restriction. -/
theorem pushforwardPushforwardAdj_unit_app_tensor
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app (M ⊗ N) =
      ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app M ⊗ₘ
          (pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app N) ≫
        μ (pushforward ψ) _ _ ≫ (pushforward ψ).map (μ (pushforward φ) M N) := by
  apply tensor_hom_ext
  rw [Functor.map_comp, ← μ_natural_assoc]
  ext V : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  set η := (pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit
  have hψ := pushforward_μ_app_tmul ψ ((pushforward φ).obj M)
    ((pushforward φ).obj N) V ((η.app M).val.app V m)
      ((η.app N).val.app V n)
  have hφ := pushforward_μ_app_tmul φ M N (G.op.obj V)
    ((η.app M).val.app V m) ((η.app N).val.app V n)
  -- On sections the unit restricts along the counit `F (G V) ⟶ V`. Naturality moves this
  -- restriction past the tensor map of `forget`.
  refine (PresheafOfModules.naturality_apply
    (μ (SheafOfModules.forget (ringCatSheaf R)) M N) (adj.counit.app V.unop).op
      (m ⊗ₜ[R.obj.obj V] n)).symm.trans ?_
  exact hφ.symm.trans (congrArg (((SheafOfModules.forget (ringCatSheaf S)).map
    (μ (pushforward φ) M N)).app (G.op.obj V)) hψ.symm)

/-- The counit `φ_* ψ_* A ⟶ A` of the adjunction between pushforwards is compatible with the
tensor maps of the two pushforwards. On sections both sides send `a ⊗ b` to its restriction. -/
theorem pushforwardPushforwardAdj_counit_app_tensor
    (A B : SheafOfModules.{u} (ringCatSheaf S)) :
    μ (pushforward φ) ((pushforward ψ).obj A) ((pushforward ψ).obj B) ≫
      (pushforward φ).map (μ (pushforward ψ) A B) ≫
        (pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app (A ⊗ B) =
      ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app A ⊗ₘ
        (pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app B) := by
  apply tensor_hom_ext
  rw [← μ_natural]
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  set ε := (pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit
  have hφ := pushforward_μ_app_tmul φ ((pushforward ψ).obj A)
    ((pushforward ψ).obj B) U a b
  have hψ := pushforward_μ_app_tmul ψ A B (F.op.obj U) a b
  -- After the two tensor maps the counit restricts along the unit `U ⟶ G (F U)`.
  -- Naturality moves this restriction past the tensor map of `forget`.
  refine Eq.trans (congrArg (((SheafOfModules.forget (ringCatSheaf S)).map
    ((pushforward φ).map (μ (pushforward ψ) A B) ≫
      ε.app (A ⊗ B))).app U) hφ) ?_
  refine Eq.trans (congrArg (((SheafOfModules.forget (ringCatSheaf S)).map
      (ε.app (A ⊗ B))).app U) hψ) ?_
  exact (PresheafOfModules.naturality_apply
    (μ (SheafOfModules.forget (ringCatSheaf S)) A B) (adj.unit.app U.unop).op
      (a ⊗ₜ[S.obj.obj (G.op.obj (F.op.obj U))] b)).symm

/-- The inverse of the tensor map of the pushforward along a left adjoint is the mate, under the
adjunction between pushforwards, of the tensor map of the right adjoint. -/
theorem inv_pushforward_μ (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    letI := adj.isIso_pushforward_μ φ ψ H₁ M N
    inv (μ (pushforward φ) M N) =
      ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).homEquiv _ _).symm
        (((pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app M ⊗ₘ
          (pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app N) ≫
            μ (pushforward ψ) _ _) :=
  have := adj.isIso_pushforward_μ φ ψ H₁ M N
  (pushforwardPushforwardAdj adj φ ψ H₁ H₂).inv_μ_eq_homEquiv_symm
    (adj.pushforwardPushforwardAdj_counit_app_tensor φ ψ H₁ H₂) M N

end CategoryTheory.Adjunction
