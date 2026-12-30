/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Evaluation
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The sheaf associated with a tensor product of modules

For a commutative ring `R`, the functor `M ↦ M~` from `R`-modules to `𝒪_{Spec R}`-modules is
strong monoidal: `(M ⊗_R N)~ ≅ M~ ⊗ N~` naturally in `M` and `N`, and `R~ = 𝒪_{Spec R}`.

The comparison maps come from adjunction. Taking global sections is lax monoidal: it is taking
sections over `⊤` of the underlying presheaf of modules, whose tensor product is computed
sectionwise, followed by restriction of scalars along `R ≅ Γ(Spec R, ⊤)`. Its left adjoint
`M ↦ M~` is therefore oplax monoidal. Its unit comparison is the identification of `R~` with
`𝒪_{Spec R}`. For a fixed `M`, the tensor comparison
`(M ⊗_R N)~ ⟶ M~ ⊗ N~` is a natural transformation between functors of `N` which preserve
colimits, since `M ↦ M~` and both tensor products are left adjoints. By unitality it is invertible
at `N = R`, hence everywhere (`TauCeti.ModuleCat.isIso_of_isIso_app_self`).

## Main declarations

* `TauCeti.AlgebraicGeometry.tildeMonoidal`: the functor `M ↦ M~` is monoidal;
* `TauCeti.AlgebraicGeometry.tilde_ε` and `TauCeti.AlgebraicGeometry.tilde_η`: its unit
  comparisons are the identification `AlgebraicGeometry.tildeSelf` of `R~` with `𝒪_{Spec R}`;
* `TauCeti.AlgebraicGeometry.tilde_μ_app_top_toOpen`: on global sections, the tensor comparison
  sends the product of the sections `m` and `n` to the section `m ⊗ₜ n`.

* `tildeBraided` and `moduleSpecΓFunctorLaxBraided` equip sheafification and global sections
  with braided structures, and `tildeBraidedOf` is the former for an unbundled ring.
* `TauCeti.AlgebraicGeometry.isMonoidal_toTildeΓNatIso_hom`: the adjunction unit is monoidal.
* `ModuleCat.flat_of_preservesFiniteLimits_tensorLeft_tilde`: `M` is flat if tensoring with `M~` is
  exact.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 (b)
-/

public section

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {R : CommRingCat.{u}}

/-- The inclusion of `𝒪_{Spec R}`-modules into presheaves of modules, with its target written as
presheaves of modules over the presheaf of commutative rings of `Spec R`. -/
private def forgetSpec :
    (Spec R).Modules ⥤ PresheafOfModulesOfCommRing.{u} (Spec R).presheaf :=
  _root_.SheafOfModules.forget _

private instance : (forgetSpec (R := R)).LaxBraided :=
  SheafOfModules.forgetLaxBraided (Spec R).sheaf

/-- Global sections of `𝒪_{Spec R}`-modules, as a composite of lax monoidal functors: sections
over `⊤` of the underlying presheaf of modules, with scalars restricted along `R ≅ Γ(Spec R, ⊤)`.
-/
private def globalSections : (Spec R).Modules ⥤ ModuleCat.{u} R :=
  forgetSpec ⋙ PresheafOfModulesOfCommRing.evaluation (R := (Spec R).presheaf) (.op ⊤) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom

private instance : (globalSections (R := R)).LaxBraided := by
  unfold globalSections
  infer_instance

private lemma forgetSpec_map_app'_apply {A B : (Spec R).Modules} (f : A ⟶ B)
    (U : (Spec R).Opens) (x : (forgetSpec.obj A).obj (.op U)) :
    (forgetSpec.map f).app' (.op U) x = f.app U x :=
  -- `forgetSpec` forgets to `f.val`, whose `U`-component acts as `f.app U` on sections.
  rfl

private lemma globalSections_map_apply {A B : (Spec R).Modules} (f : A ⟶ B)
    (x : globalSections.obj A) :
    globalSections.map f x = f.app ⊤ x :=
  -- `globalSections` evaluates on `⊤` and restricts scalars, leaving `f.app ⊤` unchanged.
  rfl

private lemma globalSections_ε_apply (r : R) :
    ε (globalSections (R := R)) r = (Scheme.ΓSpecIso R).inv r := by
  have h : ε (forgetSpec (R := R)) = 𝟙 _ := SheafOfModules.forget_ε (Spec R).sheaf
  dsimp only [globalSections]
  simp only [Functor.LaxMonoidal.comp_ε, h]
  exact ModuleCat.restrictScalars_η (Scheme.ΓSpecIso R).inv.hom r

private instance : IsIso (ε (globalSections (R := R))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have h := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
  exact ⟨fun a b hab ↦ h.1 (by rwa [globalSections_ε_apply, globalSections_ε_apply] at hab),
    fun y ↦ (h.2 y).imp fun a ha ↦ (globalSections_ε_apply a).trans ha⟩

/-- Mathlib's global sections functor agrees with `globalSections`: both are the sections over
`⊤`, with the same action of `R`. -/
private def moduleSpecΓFunctorIso : moduleSpecΓFunctor (R := R) ≅ globalSections :=
  NatIso.ofComponents
    (fun M ↦ (M.moduleSpecΓAddEquiv.toLinearEquiv M.moduleSpecΓAddEquiv_smul).toModuleIso)
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext f.moduleSpecΓAddEquiv_naturality

/-- The tilde--global sections adjunction, with right adjoint the lax monoidal `globalSections`. -/
private def tildeAdjunction : tilde.functor R ⊣ globalSections :=
  tilde.adjunction.ofNatIsoRight moduleSpecΓFunctorIso

private lemma tildeAdjunction_unit_apply (M : ModuleCat.{u} R) (m : M) :
    tildeAdjunction.unit.app M m = tilde.toOpen M ⊤ m := by
  simp only [tildeAdjunction, moduleSpecΓFunctorIso, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
  exact Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top M m

private lemma isIso_η :
    letI := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
    IsIso (η (tilde.functor R)) := by
  let := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
  rw [Adjunction.leftAdjointOplaxMonoidal_η, tildeAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Adjunction.homEquiv_counit]
  have : IsIso (tilde.adjunction.counit.app (𝟙_ (Spec R).Modules)) :=
    inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (_root_.SheafOfModules.unit _)))
  infer_instance

private lemma isIso_δ (M N : ModuleCat.{u} R) :
    letI := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
    IsIso (δ (tilde.functor R) M N) := by
  let := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
  have := isIso_η (R := R)
  -- By unitality, the comparison is invertible when the second factor is the unit `R`.
  have hunit (M : ModuleCat.{u} R) : IsIso (δ (tilde.functor R) M (𝟙_ _)) := by
    have : IsIso (δ (tilde.functor R) M (𝟙_ _) ≫
        (tilde.functor R).obj M ◁ η (tilde.functor R) ≫ (ρ_ _).hom) := by
      rw [Functor.OplaxMonoidal.right_unitality_hom]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((tilde.functor R).obj M ◁ η (tilde.functor R) ≫ (ρ_ _).hom)
  -- As a transformation of colimit-preserving functors of the second factor, it is invertible.
  let α : tensorLeft M ⋙ tilde.functor R ⟶
      tilde.functor R ⋙ tensorLeft ((tilde.functor R).obj M) :=
    { app N := δ (tilde.functor R) M N
      naturality _ _ g := (δ_natural_right (tilde.functor R) M g).symm }
  have : IsIso (α.app (ModuleCat.of R R)) := hunit M
  have := ModuleCat.isIso_of_isIso_app_self α
  exact NatIso.isIso_app_of_isIso α N

/-- The functor `M ↦ M~` from `R`-modules to `𝒪_{Spec R}`-modules is monoidal:
`(M ⊗_R N)~ ≅ M~ ⊗ N~` and `R~ = 𝒪_{Spec R}`. Its inverse comparison maps are the mates, under
the tilde--global sections adjunction, of the lax monoidal structure of global sections. -/
-- A definition rather than an `instance`, whose body would be exported, so that its body may use
-- the private adjunction `tildeAdjunction`.
@[instance_reducible]
def tildeMonoidal : (tilde.functor R).Monoidal :=
  letI := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
  haveI := isIso_η (R := R)
  haveI := isIso_δ (R := R)
  Functor.Monoidal.ofOplaxMonoidal _

/-- The functor `M ↦ M~` preserves the symmetric braiding, as the left adjoint of the lax
braided global-sections functor. -/
@[instance_reducible]
def tildeBraided : (tilde.functor R).Braided :=
  letI := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
  letI := tildeMonoidal (R := R)
  (tildeAdjunction (R := R)).leftAdjointBraided

attribute [instance] tildeBraided

/-- `tildeBraided` for an unbundled ring `R`. Instance search does not find the bundled form at
`CommRingCat.of R`, since the module categories agree only after unfolding `CommRingCat.of`. -/
instance tildeBraidedOf (R : Type u) [CommRing R] : (tilde.functor (.of R)).Braided :=
  tildeBraided (R := .of R)

/-- The global sections functor on `𝒪_{Spec R}`-modules is lax braided, as the right adjoint of
the braided strong monoidal associated-sheaf functor. -/
instance moduleSpecΓFunctorLaxBraided : (moduleSpecΓFunctor (R := R)).LaxBraided :=
  letI := (tilde.adjunction (R := R)).rightAdjointLaxMonoidal
  (tilde.adjunction (R := R)).rightAdjointLaxBraided

/-- The canonical identification with sections of the associated sheaf is monoidal. -/
instance isMonoidal_toTildeΓNatIso_hom :
    NatTrans.IsMonoidal (tilde.toTildeΓNatIso (R := R)).hom := by
  rw [← tilde_adjunction_unit]
  infer_instance

/-- The inverse unit comparison `R~ ⟶ 𝒪_{Spec R}` of `M ↦ M~` is the identification
`AlgebraicGeometry.tildeSelf` of `R~` with `𝒪_{Spec R}`. -/
@[simp]
theorem tilde_η : η (tilde.functor R) = (tildeSelf (R := R)).hom := by
  -- By construction, `η` is the mate of the unit map of `globalSections`.
  apply (tildeAdjunction.homEquiv _ _).injective
  rw [show η (tilde.functor R) = (tildeAdjunction.homEquiv _ _).symm (ε globalSections) from rfl,
    Equiv.apply_symm_apply]
  ext
  rw [globalSections_ε_apply]
  refine Eq.symm <| (ConcreteCategory.congr_hom
    (tildeAdjunction.homEquiv_unit _ _ (tildeSelf (R := R)).hom) (1 : R)).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <|
    (globalSections_map_apply (tildeSelf (R := R)).hom _).trans <|
    (congrArg (Scheme.Modules.Hom.app (tildeSelf (R := R)).hom ⊤)
      (tildeAdjunction_unit_apply (ModuleCat.of R R) (1 : R))).trans ?_
  -- Both sides are the image of `1` in `Γ(Spec R, ⊤)`.
  rfl

/-- The unit comparison `𝒪_{Spec R} ⟶ R~` of `M ↦ M~` is the identification
`AlgebraicGeometry.tildeSelf` of `R~` with `𝒪_{Spec R}`. -/
@[simp]
theorem tilde_ε : ε (tilde.functor R) = (tildeSelf (R := R)).inv := by
  refine Iso.inv_ext' ?_
  rw [← tilde_η]
  exact Functor.Monoidal.η_ε _

private lemma globalSections_μ_apply (A B : (Spec R).Modules) (a : globalSections.obj A)
    (b : globalSections.obj B) :
    μ globalSections A B (a ⊗ₜ b) =
      (μ forgetSpec A B).app' (.op ⊤) ((show A.val.obj (.op ⊤) from a) ⊗ₜ
        (show B.val.obj (.op ⊤) from b)) := by
  -- The tensor map of `globalSections` is that of restriction of scalars, which is the identity
  -- on pure tensors, followed by the tensor map of `forgetSpec` on sections over `⊤`.
  exact congrArg (fun x ↦ (μ forgetSpec A B).app' (.op ⊤) x)
    (ModuleCat.restrictScalars_μ_tmul (Scheme.ΓSpecIso R).inv.hom _ _ a b)

private instance : (tildeAdjunction (R := R)).IsMonoidal := by
  let := (tildeAdjunction (R := R)).leftAdjointOplaxMonoidal
  infer_instance

private instance : NatTrans.IsMonoidal (moduleSpecΓFunctorIso (R := R)).hom :=
  by
    have : (tilde.adjunction.ofNatIsoRight (moduleSpecΓFunctorIso (R := R))).IsMonoidal :=
      inferInstanceAs (tildeAdjunction (R := R)).IsMonoidal
    exact NatTrans.IsMonoidal.of_isMonoidal_ofNatIsoRight tilde.adjunction moduleSpecΓFunctorIso

private theorem moduleSpecΓFunctorIso_apply (A : (Spec R).Modules) (a : moduleSpecΓFunctor.obj A) :
    moduleSpecΓFunctorIso.hom.app A a = a :=
  Scheme.Modules.moduleSpecΓAddEquiv_apply A a

/-- On sections the unit comparison is the structure map from the base ring. -/
@[simp] theorem moduleSpecΓFunctor_ε_apply (r : R) :
    ε moduleSpecΓFunctor r =
      (Scheme.ΓSpecIso R).inv r := by
  have h := NatTrans.IsMonoidal.unit (τ := (moduleSpecΓFunctorIso (R := R)).hom)
  have he := ConcreteCategory.congr_hom h r
  rw [ConcreteCategory.comp_apply, moduleSpecΓFunctorIso_apply] at he
  exact he.trans (globalSections_ε_apply r)

/-- On pure tensors the comparison takes the sectionwise tensor product. -/
@[simp] theorem moduleSpecΓFunctor_μ_tmul (A B : (Spec R).Modules)
    (a : moduleSpecΓFunctor.obj A) (b : moduleSpecΓFunctor.obj B) :
    μ moduleSpecΓFunctor A B (a ⊗ₜ b) =
      (μ (_root_.SheafOfModules.forget (Spec R).ringCatSheaf) A B).app' (.op ⊤)
        (a ⊗ₜ b) := by
  have h := NatTrans.IsMonoidal.tensor (τ := moduleSpecΓFunctorIso.hom) A B
  have he := ConcreteCategory.congr_hom h (a ⊗ₜ b)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, globalSections_μ_apply,
    moduleSpecΓFunctorIso_apply, moduleSpecΓFunctorIso_apply, moduleSpecΓFunctorIso_apply] at he
  exact he

/-- On global sections, the tensor comparison `M~ ⊗ N~ ⟶ (M ⊗_R N)~` of `M ↦ M~` sends the
product of the sections `m` and `n` to the section `m ⊗ₜ n`. Here the product of two sections is
their image under the tensor map of the inclusion of sheaves of modules into presheaves of modules,
whose tensor product is computed sectionwise. -/
theorem tilde_μ_app_top_toOpen (M N : ModuleCat.{u} R) (m : M) (n : N) :
    letI F : (Spec R).Modules ⥤ PresheafOfModulesOfCommRing.{u} (Spec R).presheaf :=
      _root_.SheafOfModules.forget _
    letI : F.LaxMonoidal := SheafOfModules.forgetLaxMonoidal (Spec R).sheaf
    (F.map (μ (tilde.functor R) M N)).app' (.op ⊤) ((μ F (tilde M) (tilde N)).app' (.op ⊤)
        (tilde.toOpen M ⊤ m ⊗ₜ tilde.toOpen N ⊤ n)) =
      tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ n) := by
  -- The inverse comparison `δ` is the mate of the tensor map of `globalSections`.
  have h : tildeAdjunction.unit.app (M ⊗ N) ≫ globalSections.map (δ (tilde.functor R) M N) =
      (tildeAdjunction.unit.app M ⊗ₘ tildeAdjunction.unit.app N) ≫ μ globalSections _ _ :=
    (tildeAdjunction.homEquiv_unit _ _ _).symm.trans
      ((tildeAdjunction.homEquiv _ _).apply_symm_apply _)
  have htmul : (tildeAdjunction.unit.app M ⊗ₘ tildeAdjunction.unit.app N) (m ⊗ₜ n) =
      tilde.toOpen M ⊤ m ⊗ₜ[R] tilde.toOpen N ⊤ n :=
    (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ m n).trans
      (congrArg₂ (· ⊗ₜ[R] ·) (tildeAdjunction_unit_apply M m) (tildeAdjunction_unit_apply N n))
  have key : globalSections.map (δ (tilde.functor R) M N) (tildeAdjunction.unit.app (M ⊗ N)
      (m ⊗ₜ n)) =
      (μ forgetSpec (tilde M) (tilde N)).app' (.op ⊤)
        (tilde.toOpen M ⊤ m ⊗ₜ tilde.toOpen N ⊤ n) := by
    have hA := ConcreteCategory.congr_hom h (m ⊗ₜ n)
    simp only [ConcreteCategory.comp_apply] at hA
    exact hA.trans ((congrArg (μ globalSections (tilde M) (tilde N)) htmul).trans
      (globalSections_μ_apply (tilde M) (tilde N) (tilde.toOpen M ⊤ m) (tilde.toOpen N ⊤ n)))
  -- `μ` undoes `δ`, and the unit of `tildeAdjunction` is `tilde.toOpen`.
  have hδμ : (μ (tilde.functor R) M N).app ⊤
      (globalSections.map (δ (tilde.functor R) M N) (tildeAdjunction.unit.app (M ⊗ N) (m ⊗ₜ n))) =
      tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ n) := by
    rw [← globalSections_map_apply, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp, Functor.Monoidal.δ_μ,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, tildeAdjunction_unit_apply]
  -- The goal binds `SheafOfModules.forget` (with `forgetLaxMonoidal`) via `letI`, which is
  -- `forgetSpec` (`rw` cannot reach inside the `letI` or across `μ`'s functor-dependent
  -- `LaxMonoidal` instance).
  change (forgetSpec.map (μ (tilde.functor R) M N)).app' (.op ⊤)
    ((μ forgetSpec (tilde M) (tilde N)).app' (.op ⊤)
      (tilde.toOpen M ⊤ m ⊗ₜ tilde.toOpen N ⊤ n)) = _
  rw [← key]
  exact (forgetSpec_map_app'_apply (μ (tilde.functor R) M N) ⊤ _).trans hδμ

/-- On global sections, the inverse tensor comparison sends the section of `m ⊗ₜ n` to
the product of the sections of `m` and `n`. -/
theorem tilde_δ_app_top_toOpen (M N : ModuleCat.{u} R)
    (m : M) (n : N) :
    (δ (tilde.functor R) M N).app ⊤ (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ n)) =
      (μ (_root_.SheafOfModules.forget (Spec R).ringCatSheaf) (tilde M) (tilde N)).app' (.op ⊤)
        (tilde.toOpen M ⊤ m ⊗ₜ tilde.toOpen N ⊤ n) := by
  rw [← tilde_μ_app_top_toOpen M N m n]
  have h := congrArg (fun φ ↦ φ.app ⊤) (Functor.Monoidal.μ_δ (tilde.functor R) M N)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
  exact ConcreteCategory.congr_hom h _

end

/-- The associated sheaf of an arbitrarily generated free module is flat. -/
instance preservesFiniteLimits_tensorLeft_tilde_free (R : CommRingCat.{u}) (I : Type u) :
    PreservesFiniteLimits
      (tensorLeft ((tilde.functor R).obj ((ModuleCat.free R).obj I))) := by
  have : PreservesFiniteLimits
      (tensorLeft (C := (Spec R).Modules) (_root_.SheafOfModules.free I)) := inferInstance
  -- Expose Mathlib's Finsupp comparison at the free-functor interface once.
  let e : (tilde.functor R).obj ((ModuleCat.free R).obj I) ≅
      (show (Spec R).Modules from _root_.SheafOfModules.free I) := tildeFinsupp I
  exact preservesFiniteLimits_of_natIso ((curriedTensor (Spec R).Modules).mapIso e.symm)

/-- An `R`-module `M` is flat if the associated sheaf `M~` on `Spec R` is flat, because
`N ↦ N~` is exact, faithful and monoidal. -/
theorem _root_.ModuleCat.flat_of_preservesFiniteLimits_tensorLeft_tilde {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) [PreservesFiniteLimits (tensorLeft (tilde M))] : Module.Flat R M := by
  have : PreservesFiniteLimits (tensorLeft ((tilde.functor R).obj M)) := by
    rwa [tilde.functor_obj]
  have : PreservesFiniteLimits (tensorLeft M ⋙ tilde.functor R) :=
    preservesFiniteLimits_of_natIso (F := tilde.functor R ⋙ tensorLeft ((tilde.functor R).obj M))
      (Functor.Monoidal.commTensorLeft (tilde.functor R) M)
  exact (Module.Flat.iff_preservesFiniteLimits_tensorLeft M).2
    (preservesFiniteLimits_of_reflects_of_preserves _ (tilde.functor R))

end AlgebraicGeometry

end TauCeti
