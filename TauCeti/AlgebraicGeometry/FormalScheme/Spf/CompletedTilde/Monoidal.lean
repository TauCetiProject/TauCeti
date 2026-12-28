/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# The functor `M ↦ i^* M~` on a formal spectrum is monoidal

Let `A` be an adic ring and `i : Spf A ⟶ Spec A` the canonical morphism. The functor `M ↦ i^* M~`
from `A`-modules to `𝒪`-modules on `Spf A` (`TauCeti.FormalScheme.Spf.pullbackTilde`) is the
composite of `M ↦ M~` and the inverse image along `i`. Both are braided monoidal and send free
modules to free modules, hence so does the composite.

## Main declarations

* `TauCeti.FormalScheme.Spf.pullbackTildeBraided`: `M ↦ i^* M~` is a braided monoidal functor.
* `TauCeti.FormalScheme.Spf.pullbackTilde_ε`, `TauCeti.FormalScheme.Spf.pullbackTilde_η`: its unit
  comparisons are the identification `A^Δ ≅ 𝒪`.
* `TauCeti.FormalScheme.Spf.sectionsFunctor_map_pullbackTilde_μ_toGlobalSections`: its tensor
  comparison on global sections.
* `TauCeti.FormalScheme.Spf.preservesFiniteLimits_tensorLeft_pullbackTilde_free`: the sheaves
  associated with free modules are flat.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Functor.LaxMonoidal
  Functor.OplaxMonoidal
open scoped TensorProduct

namespace TauCeti.FormalScheme.Spf

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The functor `M ↦ i^* M~` is braided monoidal, as a composite of such functors. -/
@[no_expose] instance pullbackTildeBraided : (pullbackTilde A).Braided :=
  letI := TauCeti.AlgebraicGeometry.tildeBraided (R := .of A)
  -- modules on the scheme `Spec A` and on it as a formal scheme are the same by definition
  letI : (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.Braided :=
    inferInstanceAs (𝟭 (Spec (.of A)).Modules).Braided
  letI : (Modules.pullback (ofSpfToSpec A)).Braided :=
    SheafOfModules.pullbackBraided (toRingCatSheafHom (ofSpfToSpec A))
  inferInstanceAs (tilde.functor (.of A) ⋙ (Spec (.of A)).toFormalSchemeModulesEquiv.inverse ⋙
    Modules.pullback (ofSpfToSpec A)).Braided

/-- The unit comparison `i^* A~ ⟶ 𝒪` of `M ↦ i^* M~` is the identification `A^Δ ≅ 𝒪`. -/
@[simp]
theorem pullbackTilde_η : η (pullbackTilde A) = (pullbackTildeSelfIso A).hom := by
  let P := SheafOfModules.pullback (toRingCatSheafHom (ofSpfToSpec A))
  rw [pullbackTildeSelfIso_hom, Modules.pullbackObjUnitIso_hom]
  -- the unit comparison of a composite is the composite of the unit comparisons; the one of the
  -- equivalence of modules on `Spec A` with modules on it as a formal scheme is the identity
  refine (congrArg₂ (fun a b ↦ P.map a ≫ P.map (𝟙 _) ≫ b)
    (TauCeti.AlgebraicGeometry.tilde_η (R := .of A)) (SheafOfModules.pullback_η _)).trans ?_
  exact congrArg (P.map _ ≫ ·)
    ((congrArg (· ≫ _) (P.map_id _)).trans (Category.id_comp _))

/-- The unit comparison `𝒪 ⟶ i^* A~` of `M ↦ i^* M~` is the identification `𝒪 ≅ A^Δ`. -/
@[simp]
theorem pullbackTilde_ε : ε (pullbackTilde A) = (pullbackTildeSelfIso A).inv := by
  refine Iso.inv_ext' ?_
  rw [← pullbackTilde_η]
  exact Functor.Monoidal.η_ε _

variable {A} in
/-- The tensor comparison `i^* M~ ⊗ i^* N~ ⟶ i^* (M ⊗ N)~` sends the tensor product of the global
sections given by `m` and `n` to the one given by `m ⊗ₜ n`. By `pullbackTilde.hom_ext` this
determines the isomorphism. -/
theorem sectionsFunctor_map_pullbackTilde_μ_toGlobalSections (M N : ModuleCat.{u} A) (m : M)
    (n : N) :
    (Modules.sectionsFunctor (ofSpf A) ⊤).map (μ (pullbackTilde A) M N)
        (μ (SheafOfModules.openSectionsFunctor (ofSpf A).sheaf ⊤) _ _
          (pullbackTilde.toGlobalSections M m ⊗ₜ[(ofSpf A).sheaf.obj.obj (.op ⊤)]
            pullbackTilde.toGlobalSections N n)) =
      pullbackTilde.toGlobalSections (M ⊗ N) (m ⊗ₜ n) := by
  let φ := toRingCatSheafHom (ofSpfToSpec A)
  let G (M : ModuleCat.{u} A) := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj
    (tilde (R := .of A) M)
  let g : G M ⊗ G N ⟶ G (M ⊗ N) :=
    letI := TauCeti.AlgebraicGeometry.tildeBraided (R := .of A)
    μ (C := ModuleCat (CommRingCat.of A)) (tilde.functor (.of A)) M N
  -- the tensor comparison of a composite is the composite of the tensor comparisons; the one of the
  -- equivalence of modules on `Spec A` with modules on it as a formal scheme is the identity
  have hμ : μ (pullbackTilde A) M N =
      μ (SheafOfModules.pullback φ) (G M) (G N) ≫ (SheafOfModules.pullback φ).map g :=
    (show _ = (μ (SheafOfModules.pullback φ) (G M) (G N) ≫ (SheafOfModules.pullback φ).map (𝟙 _)) ≫
      (SheafOfModules.pullback φ).map g from rfl).trans
        (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  rw [hμ]
  have hs (M : ModuleCat.{u} A) (m : M) : pullbackTilde.toGlobalSections M m =
      TauCeti.SheafOfModules.pullbackUnitApp φ (G M) ⊤ (tilde.toOpen (R := .of A) M ⊤ m) :=
    (pullbackTilde.toGlobalSections_apply M m).trans (pullbackTilde.unitApp_apply M ⊤ _)
  let Γ := SheafOfModules.openSectionsFunctor (ofSpf A).sheaf ⊤
  have hP : Γ.map (μ (SheafOfModules.pullback φ) (G M) (G N))
      (μ Γ _ _ (TauCeti.SheafOfModules.pullbackUnitApp φ (G M) ⊤ (tilde.toOpen (R := .of A) M ⊤ m)
        ⊗ₜ[(ofSpf A).sheaf.obj.obj (.op ⊤)]
          TauCeti.SheafOfModules.pullbackUnitApp φ (G N) ⊤ (tilde.toOpen (R := .of A) N ⊤ n))) =
      _ :=
    -- `pullbackUnitApp` is by definition a component of the unit of the adjunction of inverse and
    -- direct image, and the preimage of `⊤` under `i` is `⊤` by definition
    (SheafOfModules.openSectionsFunctor_map_apply (U := ⊤) _ _).trans
      ((congrArg _ (SheafOfModules.openSectionsFunctor_μ_tmul _ _)).trans
        (SheafOfModules.pullback_μ_app_tmul_unit φ (G M) (G N) (.op ⊤) _ _))
  rw [hs, hs]
  refine (ConcreteCategory.congr_hom (Γ.map_comp (μ (SheafOfModules.pullback φ) (G M) (G N))
    ((SheafOfModules.pullback φ).map g)) _).trans ?_
  refine (ModuleCat.comp_apply _ _ _).trans ((congrArg (Γ.map _) hP).trans ?_)
  refine (SheafOfModules.openSectionsFunctor_map_apply (U := ⊤) _ _).trans ?_
  refine (TauCeti.SheafOfModules.pullback_map_val_app_pullbackUnitApp φ g ⊤ _).trans ?_
  exact (congrArg (TauCeti.SheafOfModules.pullbackUnitApp φ (G (M ⊗ N)) ⊤)
    (TauCeti.AlgebraicGeometry.tilde_μ_app_top_toOpen (R := .of A) M N m n)).trans
      (hs (M ⊗ N) (m ⊗ₜ n)).symm

/-- The sheaves associated with free modules are flat. -/
instance preservesFiniteLimits_tensorLeft_pullbackTilde_free (I : Type u) :
    PreservesFiniteLimits
      (tensorLeft ((pullbackTilde A).obj ((ModuleCat.free A).obj I))) :=
  -- `M ↦ i^* M~` sends free modules to free modules, and `M~` is by definition the same module on
  -- the scheme `Spec A` and on it as a formal scheme
  letI e : (pullbackTilde A).obj ((ModuleCat.free A).obj I) ≅ SheafOfModules.free I :=
    (Modules.pullback (ofSpfToSpec A)).mapIso (tildeFinsupp (R := .of A) I) ≪≫
      SheafOfModules.pullbackObjFreeIso _ I
  preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso e.symm)

end TauCeti.FormalScheme.Spf
