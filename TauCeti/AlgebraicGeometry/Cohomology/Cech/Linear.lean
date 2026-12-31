/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

/-!
# Čech cohomology of quasi-coherent sheaves as modules over the base ring

Let `X` be a scheme over a commutative ring `S` and let `M` be a sheaf of modules on `X`. Its
sections over every open are `S`-modules, through the global functions `Γ(X, ⊤)`, and the
restriction maps are `S`-linear; this is the presheaf of `S`-modules
`(Scheme.Modules.sectionsBasePresheafFunctor S).obj M` of
`TauCeti.AlgebraicGeometry.Modules.Sections`. Its Čech complex for a family of opens is
therefore a complex of `S`-modules, and so is its cohomology.

Let `X` be a scheme, `M` quasi-coherent and `U` a family of opens covering `X` whose
nonempty finite intersections are affine. Leray's theorem identifies the Čech cohomology of
`M` for `U` with the cohomology `Hⁿ(X, M)` as abelian groups
(`Scheme.Modules.homologyCechComplexIsoCohomology`). This file shows that the identification is
`S`-linear (`Scheme.Modules.homologyCechComplexLinearEquiv`): the Čech complex of the presheaf of
`S`-modules computes `Hⁿ(X, M)` as an `S`-module. Linear-algebraic operations on the Čech complex,
such as extension of scalars along a flat ring map, thus become available for cohomology.

The underlying complex of abelian groups of the Čech complex of a presheaf of modules is the Čech
complex of the underlying presheaf of abelian groups
(`TauCeti.CategoryTheory.cechComplexFunctorMapIso`), and forgetting the module structure preserves
homology. The action of `s : S` on the Čech cohomology is induced by multiplication by `s` on the
presheaf, which is the endomorphism of `M` given by multiplication by the global function `s`, and
Leray's comparison is natural in the coefficient sheaf.

In degree zero no hypothesis on `M` or on the intersections is needed: for an arbitrary sheaf of
modules `M` and an arbitrary open cover, `H⁰(X, M)` is the `S`-module of Čech cocycles of degree
zero, by the sheaf condition (`Scheme.Modules.cohomologyZeroEquivCocycles`).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.homologyCechComplexLinearEquiv`: the `S`-linear equivalence
  between the Čech cohomology of this presheaf for a cover with affine intersections and
  `Hⁿ(X, M)`.
* `AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquivCocycles`: the `S`-linear equivalence between
  `H⁰(X, M)` and the degree-zero Čech cocycles of an arbitrary sheaf of modules for an arbitrary
  open cover.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.homologyCechComplexLinearEquiv_apply`: its underlying map is
  Leray's comparison `homologyCechComplexIsoCohomology`.
* `AlgebraicGeometry.Scheme.Modules.homologyCechComplexLinearEquiv_naturality`: it is natural in
  the quasi-coherent sheaf.
* `AlgebraicGeometry.Scheme.Modules.coe_cohomologyZeroEquivCocycles`: the cocycle of a class is the
  image of its global section under the Čech augmentation.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.4.5.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Type u} [CommRing S] {X : Scheme.{u}} [X.Over (Spec (.of S))] {ι : Type u}
  (U : ι → X.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)

/-- After forgetting scalars, the Čech complex of modules of sections is the Čech complex
of the underlying abelian sheaf. -/
def cechForgetIso (M : X.Modules) :
    ((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex (.up ℕ)).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)) ≅
      (cechComplexFunctor U).obj M.presheaf :=
  (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).app
      ((sectionsBasePresheafFunctor S).obj M) ≪≫
    (cechComplexFunctor U).mapIso (sectionsBasePresheafCompForget₂Iso S M)

/-- The underlying abelian Čech comparison commutes with projection onto each tuple of sections. -/
@[reassoc]
lemma cechForgetIso_hom_f_π (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechForgetIso U M).hom.f n ≫
      Pi.π (fun a : Fin (n + 1) → ι ↦ M.presheaf.obj (op (∏ᶜ fun j ↦ U (a j)))) a =
    (forget₂ (ModuleCat.{u} S) Ab).map (Pi.π (fun a : Fin (n + 1) → ι ↦
      ((sectionsBasePresheafFunctor S).obj M).obj (op (∏ᶜ fun j ↦ U (a j)))) a) ≫
        (sectionsBasePresheafCompForget₂Iso S M).hom.app (op (∏ᶜ fun j ↦ U (a j))) := by
  let P := (sectionsBasePresheafFunctor S).obj M
  let F := forget₂ (ModuleCat.{u} S) Ab
  have h := cechComplexFunctor_map_f_π U (P ⋙ F) (sectionsBasePresheafCompForget₂Iso S M).hom n a
  have e := cechComplexFunctorMap_app_f_π U F P n a
  simp only [cechForgetIso, Iso.trans_hom, HomologicalComplex.comp_f, Iso.app_hom,
    Functor.mapIso_hom, cechComplexFunctorMapIso_hom]
  exact (_ ≫= h).trans <| (Category.assoc _ _ _).symm.trans (e =≫ _)

/-- The underlying abelian Čech comparison preserves each tuple of sections. -/
@[simp↓]
lemma cechForgetIso_hom_f_π_apply (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).X n) :
    (Pi.π (fun a : Fin (n + 1) → ι ↦ M.presheaf.obj (op (∏ᶜ fun j ↦ U (a j)))) a)
        ((cechForgetIso U M).hom.f n x) =
      (Pi.π (fun a : Fin (n + 1) → ι ↦
        ((sectionsBasePresheafFunctor S).obj M).obj (op (∏ᶜ fun j ↦ U (a j)))) a) x := by
  exact (ConcreteCategory.congr_hom (cechForgetIso_hom_f_π U M n a) x).trans
    (sectionsBasePresheafCompForget₂Iso_hom_app_apply S M _ _)

/-- Forgetting the module structure commutes with taking cohomology. -/
private def homologyCechIso₁ (M : X.Modules) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) ≅
      (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M))).homology n :=
  ((((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).sc n).mapHomologyIso
    (forget₂ (ModuleCat.{u} S) Ab)).symm

/-- Forgetting the module structure commutes with forming Čech complexes. -/
private def homologyCechIso₂ (M : X.Modules) (n : ℕ) :
    (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M))).homology n ≅
      ((cechComplexFunctor U).obj M.presheaf).homology n :=
  HomologicalComplex.homologyMapIso
    (cechForgetIso U M) n

/-- `homologyCechIso₁` is natural. -/
@[reassoc]
private lemma homologyCechIso₁_hom_naturality {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n) ≫
        (homologyCechIso₁ U N n).hom =
      (homologyCechIso₁ U M n).hom ≫ HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f))) n :=
  ShortComplex.mapHomologyIso_inv_naturality _ _

/-- Forgetting scalars on the Čech complex commutes with maps of coefficient sheaves. -/
@[reassoc]
theorem cechForgetIso_hom_naturality {M N : X.Modules} (f : M ⟶ N) :
    ((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
      ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) ≫
      (cechForgetIso U N).hom =
      (cechForgetIso U M).hom ≫
        (cechComplexFunctor U).map f.mapPresheaf := by
  rw [cechForgetIso, cechForgetIso, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.comp_map (cechComplexFunctor U) (Functor.mapHomologicalComplex _ _),
    (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{u} S) Ab)).hom.naturality,
    Category.assoc, Functor.comp_map]
  have h : ((Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} S) Ab)).map
        ((sectionsBasePresheafFunctor S).map f) ≫ (sectionsBasePresheafCompForget₂Iso S N).hom =
      (sectionsBasePresheafCompForget₂Iso S M).hom ≫ f.mapPresheaf :=
    sectionsBasePresheafCompForget₂Iso_hom_naturality S f
  rw [← Functor.map_comp (cechComplexFunctor U), h, Functor.map_comp]
  simp only [Category.assoc]

/-- `homologyCechIso₂` is natural. -/
@[reassoc]
private lemma homologyCechIso₂_hom_naturality {M N : X.Modules} (f : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{u} S) Ab).mapHomologicalComplex _).map
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f))) n ≫
        (homologyCechIso₂ U N n).hom =
      (homologyCechIso₂ U M n).hom ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map f.mapPresheaf) n := by
  simp only [homologyCechIso₂, HomologicalComplex.homologyMapIso_hom]
  rw [← HomologicalComplex.homologyMap_comp, cechForgetIso_hom_naturality,
    HomologicalComplex.homologyMap_comp]

/-- Leray's comparison of the Čech cohomology of the presheaf of `S`-modules of sections with the
cohomology of `M`, as abelian groups: forget the module structure, which commutes with taking
homology and with forming Čech complexes, and apply `homologyCechComplexIsoCohomology`. -/
private def homologyCechComplexAddIso (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  homologyCechIso₁ U M n ≪≫ homologyCechIso₂ U M n ≪≫
    homologyCechComplexIsoCohomology U hU hcover M n

/-- `homologyCechComplexAddIso` is the composite of its three steps. -/
private lemma homologyCechComplexAddIso_hom (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (homologyCechComplexAddIso (S := S) U hU hcover M n).hom =
      (homologyCechIso₁ (S := S) U M n).hom ≫ (homologyCechIso₂ (S := S) U M n).hom ≫
        (homologyCechComplexIsoCohomology U hU hcover M n).hom :=
  rfl

/-- `homologyCechComplexAddIso` is natural in the quasi-coherent sheaf. -/
private lemma homologyCechComplexAddIso_hom_naturality {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (f : M ⟶ N) (n : ℕ) :
    (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n) ≫
        (homologyCechComplexAddIso U hU hcover N n).hom =
      (homologyCechComplexAddIso U hU hcover M n).hom ≫ (cohomologyFunctor X n).map f := by
  rw [homologyCechComplexAddIso_hom, homologyCechComplexAddIso_hom]
  -- The goal mentions the abelian sheaf of `M` through two defeq presentations of the ring
  -- sheaf, so the naturality squares are composed as terms rather than by rewriting.
  exact ((homologyCechIso₁_hom_naturality_assoc U f n _).trans (congrArg (_ ≫ ·)
    ((homologyCechIso₂_hom_naturality_assoc U f n _).trans (congrArg (_ ≫ ·)
      (homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU hcover f n))))).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- **Čech cohomology computes cohomology, linearly over the base ring.** Let `X` be a scheme over
`S`, `M` a quasi-coherent sheaf of modules on `X` and `U` a family of opens covering `X`
whose nonempty finite intersections are affine. Then the cohomology of the Čech
complex of the presheaf of `S`-modules of sections of `M` for `U` is `S`-linearly equivalent to
`Hⁿ(X, M)`, for every `n`. The underlying additive equivalence is Leray's comparison
`homologyCechComplexIsoCohomology`. -/
def homologyCechComplexLinearEquiv (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n ≃ₗ[S]
      Cohomology M n where
  toAddEquiv := (homologyCechComplexAddIso U hU hcover M n).addCommGroupIsoToAddEquiv
  map_smul' s x := by
    have h := ConcreteCategory.congr_hom (homologyCechComplexAddIso_hom_naturality U hU hcover
      (M.globalSectionsSmul (baseRingToGlobalSections S X s)) n) x
    have hx : (forget₂ (ModuleCat.{u} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map
          (M.globalSectionsSmul (baseRingToGlobalSections S X s)))) n) x = s • x := by
      rw [sectionsBasePresheafFunctor_map_globalSectionsSmul, Functor.map_smul,
        CategoryTheory.Functor.map_id,
        HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]
      rfl
    -- The additive equivalence applies the homomorphism of the isomorphism.
    change (homologyCechComplexAddIso U hU hcover M n).hom (s • x) =
      s • (homologyCechComplexAddIso U hU hcover M n).hom x
    rw [base_smul_cohomology, cohomology_smul, ← hx]
    exact h

/-- The underlying map of `homologyCechComplexLinearEquiv` is Leray's comparison
`homologyCechComplexIsoCohomology`, after forgetting the module structure, which commutes with
taking homology and with forming Čech complexes. -/
lemma homologyCechComplexLinearEquiv_apply (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) :
    homologyCechComplexLinearEquiv U hU hcover M n x =
      (homologyCechComplexIsoCohomology U hU hcover M n).hom
        (HomologicalComplex.homologyMap
          (cechForgetIso U M).hom n
          (((((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).sc
              n).mapHomologyIso (forget₂ (ModuleCat.{u} S) Ab)).inv x)) := by
  unfold homologyCechComplexLinearEquiv
  rfl

/-- `homologyCechComplexLinearEquiv` is natural in the quasi-coherent sheaf. -/
lemma homologyCechComplexLinearEquiv_naturality {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (f : M ⟶ N) (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) :
    homologyCechComplexLinearEquiv U hU hcover N n
        (HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n x) =
      (cohomologyFunctor X n).map f (homologyCechComplexLinearEquiv U hU hcover M n x) :=
  ConcreteCategory.congr_hom (homologyCechComplexAddIso_hom_naturality U hU hcover f n) x

section DegreeZero

variable (M : X.Modules)

/-- **Degree-zero cohomology is the module of Čech cocycles.** For an arbitrary open cover `U` of a
scheme `X` over `S` and an arbitrary sheaf of modules `M` on `X`, the module `H⁰(X, M)` is
`S`-linearly equivalent to the kernel of the first differential of the Čech complex of `M` for `U`,
by `isIso_kernelLift_cechAugmentation₀_of_coversTop`. -/
def cohomologyZeroEquivCocycles :
    Cohomology M 0 ≃ₗ[S]
      LinearMap.ker
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).d 0 1).hom :=
  have := isIso_kernelLift_cechAugmentation₀_of_coversTop U isTerminalTop
    ((Opens.coversTop_iff X U).2 hcover) ⟨_, isSheaf_sectionsBasePresheafFunctor_obj S M⟩
  cohomologyZeroBaseLinearEquiv S X M ≪≫ₗ globalSectionsLinearEquivSectionsBaseTop S M ≪≫ₗ
    (asIso (kernel.lift _ _ (cechAugmentation₀_comp_d U isTerminalTop
      ((sectionsBasePresheafFunctor S).obj M))) ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv

/-- The Čech cocycle of a cohomology class of degree zero is the image under the Čech augmentation
of the corresponding global section. -/
@[simp]
lemma coe_cohomologyZeroEquivCocycles (x : Cohomology M 0) :
    (cohomologyZeroEquivCocycles (S := S) U hcover M x :
      ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).X 0) =
      cechAugmentation₀ U isTerminalTop ((sectionsBasePresheafFunctor S).obj M)
        (globalSectionsLinearEquivSectionsBaseTop S M (cohomologyZeroBaseLinearEquiv S X M x)) := by
  have hd := cechAugmentation₀_comp_d U isTerminalTop ((sectionsBasePresheafFunctor S).obj M)
  have h : (kernel.lift _ _ hd ≫ (ModuleCat.kernelIsoKer _).hom) ≫
      ModuleCat.ofHom (LinearMap.ker _).subtype = cechAugmentation₀ U isTerminalTop _ := by
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.lift_ι]
  exact ConcreteCategory.congr_hom h _

end DegreeZero

end AlgebraicGeometry.Scheme.Modules
