/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Products
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Sections of the pullback of `M~`

Let `R` be a commutative ring, `M` an `R`-module and `f : X ⟶ Spec R` a morphism of schemes. The
sections of `X` over an open `U` are an `R`-algebra through `f`
(`AlgebraicGeometry.Scheme.Hom.sectionsAlgebra`), and the sections of the pullback `f^* M~` over
`U` an `R`-module by restriction of scalars
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsModule`). Pulling back the global sections of
`M~` gives an `R`-linear map `M → Γ(f^* M~, U)`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSections`), and over an affine open `U` it exhibits
`Γ(f^* M~, U)` as the base change `Γ(X, U) ⊗[R] M`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackTildeSections`): this composes the
identification `M ≅ Γ(M~, ⊤)` (`AlgebraicGeometry.isBaseChange_tildeToTop`) with the base change
of sections along `f` over affine opens
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`).

The `R`-algebra and `R`-module structures depend on `f`, so they are not global instances; the
statements below install them with `letI`, as for `AlgebraicGeometry.Scheme.Hom.resₐ`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSections f M U`: the `R`-linear map
  `M → Γ(f^* M~, U)` pulling back global sections of `M~`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeToSections f M U`: the canonical
  map `Γ(X, U) ⊗[R] M → Γ(f^* M~, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv f M hU`: over an affine open `U`, the
  `Γ(X, U)`-linear identification `Γ(X, U) ⊗[R] M ≃ Γ(f^* M~, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildePiSectionsEquiv f ι U`: for `M = R^ι` with `ι` finite,
  the coordinates `Γ(X, U)^ι ≃ Γ(f^* (R^ι)~, U)` of the sections over any open `U`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSections_naturality`: the maps `M → Γ(f^* M~, U)` are
  natural in `M`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeToSections_naturality`: the canonical maps
  `Γ(X, U) ⊗[R] M → Γ(f^* M~, U)` are natural in `M`.
* `AlgebraicGeometry.Scheme.Hom.map_pullbackTildeToSections`: the canonical maps commute with
  restriction between arbitrary opens.
* `AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackTildeSections`: over an affine open `U`,
  `Γ(f^* M~, U)` is the base change of `M` along `R → Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv_toLinearMap`:
  on an affine open the canonical map is the identification above.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv_rTensor`: the identifications are
  compatible with restriction between affine opens.
* `AlgebraicGeometry.Scheme.Hom.bijective_pullbackTildeToSections_pi`: for `M = R^ι` with `ι`
  finite, the canonical map is bijective over every open.
* `AlgebraicGeometry.Scheme.Hom.map_pullbackTildePiSectionsEquiv`: sections of `f^* (R^ι)~` are
  restricted coordinatewise.
* `AlgebraicGeometry.Scheme.Hom.pullbackSectionsLE_equiv_cancelBaseChange_symm`: the
  identification is the composite of the base changes `M ≅ Γ(M~, ⊤)` and
  `Γ(X, U) ⊗ Γ(M~, ⊤) ≅ Γ(f^* M~, U)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv_naturality`: the identifications are
  natural in `M`.
* `AlgebraicGeometry.Scheme.Hom.pullbackCompIsoOfEq_hom_app_pullbackTildeSectionsEquiv`: in terms
  of the identifications, `g^* π^* M~ ≅ π'^* M~` sends the pullback of `a ⊗ m` to `g^* a ⊗ m`.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) (M : ModuleCat.{u} R)

/-- The `R`-module structure on the sections of `f^* M~` over an open `U`, by restriction of scalars
along the `R`-algebra structure `R → Γ(X, U)` induced by `f`. Install this structure locally. -/
@[instance_reducible]
def pullbackTildeSectionsModule (U : X.Opens) :
    Module R Γ((Modules.pullback f).obj (tilde M), U) :=
  Module.compHom _ (@algebraMap R Γ(X, U) _ _ (f.sectionsAlgebra U))

/-- The scalar actions of `R` and of `Γ(X, U)` on the sections of `f^* M~` over `U` are
compatible. -/
theorem isScalarTower_pullbackTildeSections (U : X.Opens) :
    letI := f.sectionsAlgebra U
    letI := f.pullbackTildeSectionsModule M U
    IsScalarTower R Γ(X, U) Γ((Modules.pullback f).obj (tilde M), U) :=
  letI := f.sectionsAlgebra U
  IsScalarTower.of_compHom _ _ _

/-- The `R`-linear map `M → Γ(f^* M~, U)` pulling back the global section `m` of `M~` along `f` to
an open `U` of `X`. Over an affine open `U` it exhibits `Γ(f^* M~, U)` as the base change of `M`
along `R → Γ(X, U)` (`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackTildeSections`). -/
def pullbackTildeSections (U : X.Opens) :
    letI := f.pullbackTildeSectionsModule M U
    M →ₗ[R] Γ((Modules.pullback f).obj (tilde M), U) :=
  letI := f.sectionsAlgebra U
  letI := f.pullbackTildeSectionsModule M U
  { toFun m := f.pullbackSectionsLE (tilde M) ⊤ U le_top (tildeToTop M m)
    map_add' m m' := by rw [map_add, map_add]
    map_smul' r m := by
      rw [map_smul, ← algebraMap_smul Γ(Spec R, ⊤) r (tildeToTop M m), map_smulₛₗ]
      exact congrArg (· • _) (RingHom.congr_fun (f.algebraMap_sections U) r).symm }

/-- `pullbackTildeSections` pulls back global sections of `M~`. -/
theorem pullbackTildeSections_apply (U : X.Opens) (m : M) :
    f.pullbackTildeSections M U m = f.pullbackSectionsLE (tilde M) ⊤ U le_top (tildeToTop M m) :=
  (rfl)

/-- Pulling back global sections of `M~` commutes with restriction of sections of `f^* M~`. -/
@[simp]
theorem map_pullbackTildeSections {U V : X.Opens} (h : V ≤ U) (m : M) :
    ((Modules.pullback f).obj (tilde M)).presheaf.map (homOfLE h).op
        (f.pullbackTildeSections M U m) =
      f.pullbackTildeSections M V m :=
  presheaf_map_pullbackSectionsLE _ _ _ _ _ _ _

variable {M} in
/-- The map `M → Γ(f^* M~, U)` is natural in `M`: for `φ : M ⟶ N`, the pullback of `φ~` sends the
pullback of `m` to the pullback of `φ m`. -/
@[simp]
theorem pullbackTildeSections_naturality {N : ModuleCat.{u} R} (φ : M ⟶ N) (U : X.Opens) (m : M) :
    ((Modules.pullback f).map (tilde.map φ)).app U (f.pullbackTildeSections M U m) =
      f.pullbackTildeSections N U (φ m) := by
  rw [pullbackTildeSections_apply, pullbackTildeSections_apply]
  exact (f.pullbackSectionsLE_naturality (tilde M) ⊤ U le_top (tilde.map φ) _).trans
    (congrArg _ (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen φ ⊤ m))

/-- The canonical map `Γ(X, U) ⊗[R] M → Γ(f^* M~, U)`, which sends `a ⊗ m` to `a` times the
pullback of the global section of `M~` given by `m`. It is bijective when `U` is affine
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv_toLinearMap`). -/
def pullbackTildeToSections (U : X.Opens) :
    letI := f.sectionsAlgebra U
    Γ(X, U) ⊗[R] M →ₗ[Γ(X, U)] Γ((Modules.pullback f).obj (tilde M), U) :=
  letI := f.sectionsAlgebra U
  letI := f.pullbackTildeSectionsModule M U
  haveI := f.isScalarTower_pullbackTildeSections M U
  (f.pullbackTildeSections M U).liftBaseChange Γ(X, U)

/-- The canonical map sends `a ⊗ m` to `a` times the pullback of `m`. -/
@[simp]
theorem pullbackTildeToSections_tmul (U : X.Opens) (a : Γ(X, U)) (m : M) :
    letI := f.sectionsAlgebra U
    f.pullbackTildeToSections M U (a ⊗ₜ m) = a • f.pullbackTildeSections M U m :=
  letI := f.sectionsAlgebra U
  letI := f.pullbackTildeSectionsModule M U
  haveI := f.isScalarTower_pullbackTildeSections M U
  LinearMap.liftBaseChange_tmul ..

/-- The canonical maps `Γ(X, U) ⊗[R] M → Γ(f^* M~, U)` commute with restriction to a smaller
open. -/
theorem map_pullbackTildeToSections {U V : X.Opens} (h : V ≤ U)
    (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    ((Modules.pullback f).obj (tilde M)).presheaf.map (homOfLE h).op
        (f.pullbackTildeToSections M U x) =
      f.pullbackTildeToSections M V ((f.resₐ h).toLinearMap.rTensor M x) := by
  let := f.sectionsAlgebra U
  let := f.sectionsAlgebra V
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, pullbackTildeToSections_tmul, pullbackTildeToSections_tmul,
      Modules.map_smul, map_pullbackTildeSections]
    exact congrArg (· • _) (RingHom.congr_fun (f.resₐ_toRingHom h) a).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {M} in
/-- The canonical map `Γ(X, U) ⊗[R] M → Γ(f^* M~, U)` is natural in `M`: for `φ : M ⟶ N`, the
pullback of `φ~` acts on sections through the base change of `φ` to `Γ(X, U)`. -/
@[simp]
theorem pullbackTildeToSections_naturality {N : ModuleCat.{u} R} (φ : M ⟶ N) (U : X.Opens)
    (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := f.sectionsAlgebra U
    ((Modules.pullback f).map (tilde.map φ)).app U (f.pullbackTildeToSections M U x) =
      f.pullbackTildeToSections N U (φ.hom.baseChange Γ(X, U) x) := by
  let := f.sectionsAlgebra U
  rw [← Modules.Hom.appₗ_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
  exact LinearMap.congr_fun
    ((TensorProduct.isBaseChange R M Γ(X, U)).algHom_ext _ _ fun m ↦ by simp) x

/-- **Sections of `f^* M~` over an affine open are a base change of `M`.** Over an affine open `U`
of `X`, pulling back global sections of `M~` exhibits `Γ(f^* M~, U)` as `Γ(X, U) ⊗[R] M`. -/
theorem isBaseChange_pullbackTildeSections {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    letI := f.pullbackTildeSectionsModule M U
    letI := f.isScalarTower_pullbackTildeSections M U
    IsBaseChange Γ(X, U) (f.pullbackTildeSections M U) := by
  let := f.sectionsAlgebra U
  let := f.pullbackTildeSectionsModule M U
  have := f.isScalarTower_pullbackTildeSections M U
  -- the algebra and module structures over `Γ(Spec R, ⊤)` induced by `f`
  let : Algebra Γ(Spec R, ⊤) Γ(X, U) := (f.appLE ⊤ U le_top).hom.toAlgebra
  let : Module Γ(Spec R, ⊤) Γ((Modules.pullback f).obj (tilde M), U) :=
    Module.compHom _ (algebraMap Γ(Spec R, ⊤) Γ(X, U))
  have : IsScalarTower Γ(Spec R, ⊤) Γ(X, U) Γ((Modules.pullback f).obj (tilde M), U) :=
    IsScalarTower.of_compHom _ _ _
  have : IsScalarTower R Γ(Spec R, ⊤) Γ(X, U) := .of_algebraMap_eq' (f.algebraMap_sections U)
  have : IsScalarTower R Γ(Spec R, ⊤) Γ((Modules.pullback f).obj (tilde M), U) :=
    .of_algebraMap_smul fun r x ↦
      congrArg (· • x) (RingHom.congr_fun (f.algebraMap_sections U) r).symm
  -- pulling back sections of `M~` from `⊤` to `U`, as a `Γ(Spec R, ⊤)`-linear map
  let φ : Γ(tilde M, ⊤) →ₗ[Γ(Spec R, ⊤)] Γ((Modules.pullback f).obj (tilde M), U) :=
    { toFun := f.pullbackSectionsLE (tilde M) ⊤ U le_top
      map_add' := map_add _
      map_smul' := fun r s ↦ (f.pullbackSectionsLE (tilde M) ⊤ U le_top).map_smulₛₗ r s }
  -- The algebra map of `Γ(X, U)` over `Γ(Spec R, ⊤)` is `f.appLE` and `φ` is
  -- `pullbackSectionsLE`, both by construction, hence the two `rfl` side conditions. The composite
  -- `φ ∘ tildeToTop M` is `pullbackTildeSections f M U` by its definition, with the `R`-module
  -- structure induced through `Γ(Spec R, ⊤)` agreeing definitionally with the one by restriction
  -- of scalars along `f.sectionsAlgebra U`.
  have h := (isBaseChange_tildeToTop M).comp
    (f.isBaseChange_pullbackSectionsLE (tilde M) (isAffineOpen_top _) hU le_top (fun _ ↦ rfl) φ
      (fun _ ↦ rfl))
  exact h

/-- The identification `Γ(X, U) ⊗[R] M ≃ Γ(f^* M~, U)` over an affine open `U`, sending `a ⊗ m` to
`a` times the pullback of the global section `m` of `M~`. -/
def pullbackTildeSectionsEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Γ(X, U) ⊗[R] M ≃ₗ[Γ(X, U)] Γ((Modules.pullback f).obj (tilde M), U) :=
  letI := f.sectionsAlgebra U
  letI := f.pullbackTildeSectionsModule M U
  letI := f.isScalarTower_pullbackTildeSections M U
  (f.isBaseChange_pullbackTildeSections M hU).equiv

/-- `pullbackTildeSectionsEquiv` sends `a ⊗ m` to `a` times the pullback of `m`. -/
@[simp]
theorem pullbackTildeSectionsEquiv_tmul {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U))
    (m : M) :
    letI := f.sectionsAlgebra U
    f.pullbackTildeSectionsEquiv M hU (a ⊗ₜ m) = a • f.pullbackTildeSections M U m :=
  letI := f.sectionsAlgebra U
  letI := f.pullbackTildeSectionsModule M U
  letI := f.isScalarTower_pullbackTildeSections M U
  IsBaseChange.equiv_tmul _ _ _

/-- On an affine open the canonical map is the identification
`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv` of `Γ(X, U) ⊗[R] M` with
`Γ(f^* M~, U)`. -/
theorem pullbackTildeSectionsEquiv_toLinearMap {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    (f.pullbackTildeSectionsEquiv M hU).toLinearMap = f.pullbackTildeToSections M U := by
  let := f.sectionsAlgebra U
  let := f.pullbackTildeSectionsModule M U
  have := f.isScalarTower_pullbackTildeSections M U
  ext m
  simp

variable {M} in
/-- `pullbackTildeSectionsEquiv` is natural in `M`: for `φ : M ⟶ N`, the pullback of `φ~` acts on
sections over an affine open `U` through the base change of `φ` to `Γ(X, U)`. -/
@[simp]
theorem pullbackTildeSectionsEquiv_naturality {N : ModuleCat.{u} R} (φ : M ⟶ N) {U : X.Opens}
    (hU : IsAffineOpen U) (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := f.sectionsAlgebra U
    ((Modules.pullback f).map (tilde.map φ)).app U (f.pullbackTildeSectionsEquiv M hU x) =
      f.pullbackTildeSectionsEquiv N hU (φ.hom.baseChange Γ(X, U) x) := by
  let := f.sectionsAlgebra U
  rw [← LinearEquiv.coe_toLinearMap, ← LinearEquiv.coe_toLinearMap,
    pullbackTildeSectionsEquiv_toLinearMap, pullbackTildeSectionsEquiv_toLinearMap]
  exact f.pullbackTildeToSections_naturality φ U x

/-- `pullbackTildeSectionsEquiv` commutes with restriction to a smaller affine open. -/
theorem pullbackTildeSectionsEquiv_rTensor {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    f.pullbackTildeSectionsEquiv M hV ((f.resₐ h).toLinearMap.rTensor M x) =
      ((Modules.pullback f).obj (tilde M)).presheaf.map (homOfLE h).op
        (f.pullbackTildeSectionsEquiv M hU x) := by
  let := f.sectionsAlgebra U
  let := f.sectionsAlgebra V
  rw [← LinearEquiv.coe_toLinearMap, ← LinearEquiv.coe_toLinearMap,
    pullbackTildeSectionsEquiv_toLinearMap, pullbackTildeSectionsEquiv_toLinearMap,
    map_pullbackTildeToSections]

section Pi

/-- For a finite type `ι`, the canonical map `Γ(X, U) ⊗[R] R^ι → Γ(f^* (R^ι)~, U)` is bijective over
every open `U`, affine or not. -/
theorem bijective_pullbackTildeToSections_pi (ι : Type) [Finite ι] (U : X.Opens) :
    Function.Bijective (f.pullbackTildeToSections (ModuleCat.of R (ι → R)) U) := by
  classical
  have := Fintype.ofFinite ι
  let E := (Modules.pullback f).obj (tilde (ModuleCat.of R (ι → R)))
  -- The basis of `R^ι` gives global sections of `E`, hence a map `g` from `⨁ i, 𝒪_X` to `E`.
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let g : (⨁ fun _ : ι ↦ O) ⟶ E := Limits.biproduct.desc fun i ↦
    E.unitHomEquivTop.symm (f.pullbackTildeSections (ModuleCat.of R (ι → R)) ⊤ (Pi.single i 1))
  -- By definition the sections of `𝒪_X`, as a module over itself, are the functions.
  let b (V : X.Opens) : Γ(⨁ fun _ : ι ↦ O, V) ≃ₗ[Γ(X, V)] (ι → Γ(X, V)) :=
    Modules.sectionsLinearEquivPi (Limits.biproduct.isBilimit fun _ : ι ↦ O) V
  -- On sections `g` is the canonical map, in coordinates.
  have hg (V : X.Opens) (x : letI := f.sectionsAlgebra V; Γ(X, V) ⊗[R] (ι → R)) :
      letI := f.sectionsAlgebra V
      g.app V ((b V).symm (piScalarRight R Γ(X, V) Γ(X, V) ι x)) =
        f.pullbackTildeToSections (ModuleCat.of R (ι → R)) V x := by
    let := f.sectionsAlgebra V
    obtain ⟨v, rfl⟩ := (piScalarRight R Γ(X, V) Γ(X, V) ι).symm.surjective x
    rw [LinearEquiv.apply_symm_apply]
    induction v using Pi.single_induction with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single i a =>
      have hb : (b V).symm (Pi.single i a) = (Limits.biproduct.ι (fun _ : ι ↦ O) i).app V a := by
        refine (Modules.sectionsLinearEquivPi_symm_apply _ V _).trans
          ((Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_)
        · rw [Pi.single_eq_of_ne hj]; exact map_zero _
        · rw [Pi.single_eq_same]
      rw [piScalarRight_symm_single, pullbackTildeToSections_tmul, hb]
      let t : O ⟶ E := E.unitHomEquivTop.symm
        (f.pullbackTildeSections (ModuleCat.of R (ι → R)) ⊤ (Pi.single i 1))
      have hι : Limits.biproduct.ι (fun _ : ι ↦ O) i ≫ g = t := Limits.biproduct.ι_desc _ _
      have ht (s : Γ(O, V)) :
          g.app V ((Limits.biproduct.ι (fun _ : ι ↦ O) i).app V s) = t.app V s := by
        rw [← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app, hι]
      -- As for `b`, the function `a` is a section of `𝒪_X` by definition, so `rw [ht]` does not
      -- apply.
      refine (ht a).trans ((E.unitHomEquivTop_symm_val_app _ V a).trans (congrArg (a • ·) ?_))
      exact f.map_pullbackTildeSections _ le_top _
  have hbij (V : X.Opens) : Function.Bijective (g.app V) ↔
      Function.Bijective (f.pullbackTildeToSections (ModuleCat.of R (ι → R)) V) := by
    let := f.sectionsAlgebra V
    rw [← funext (hg V)]
    exact (Function.Bijective.of_comp_iff _
      ((piScalarRight R Γ(X, V) Γ(X, V) ι).trans (b V).symm).bijective).symm
  have : IsIso g := Modules.Hom.isIso_of_isBasis g X.isBasis_range_affineOpens fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2 <| (hbij V).2 <| by
      rw [← f.pullbackTildeSectionsEquiv_toLinearMap _ V.property]
      exact LinearEquiv.bijective _
  exact (hbij U).1 ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance)

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The coordinates of the sections of the pullback of `R^ι` over an open `U`, for a finite type
`ι`: the identification `Γ(X, U)^ι ≃ Γ(f^* (R^ι)~, U)`. -/
def pullbackTildePiSectionsEquiv (U : X.Opens) :
    (ι → Γ(X, U)) ≃ₗ[Γ(X, U)]
      Γ((Modules.pullback f).obj (tilde (ModuleCat.of R (ι → R))), U) :=
  letI := f.sectionsAlgebra U
  (piScalarRight R Γ(X, U) Γ(X, U) ι).symm.trans
    (.ofBijective _ (f.bijective_pullbackTildeToSections_pi ι U))

/-- `pullbackTildePiSectionsEquiv` is the canonical map `pullbackTildeToSections` for `M = R^ι`,
preceded by the identification of `Γ(X, U)^ι` with `Γ(X, U) ⊗[R] R^ι`. -/
theorem pullbackTildePiSectionsEquiv_apply (U : X.Opens) (v : ι → Γ(X, U)) :
    letI := f.sectionsAlgebra U
    f.pullbackTildePiSectionsEquiv ι U v = f.pullbackTildeToSections
      (ModuleCat.of R (ι → R)) U ((piScalarRight R Γ(X, U) Γ(X, U) ι).symm v) :=
  (rfl)

/-- Over an affine open, `pullbackTildePiSectionsEquiv` is `pullbackTildeSectionsEquiv` for
`M = R^ι`, in coordinates. -/
theorem pullbackTildePiSectionsEquiv_apply_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    (v : ι → Γ(X, U)) :
    letI := f.sectionsAlgebra U
    f.pullbackTildePiSectionsEquiv ι U v = f.pullbackTildeSectionsEquiv
      (ModuleCat.of R (ι → R)) hU ((piScalarRight R Γ(X, U) Γ(X, U) ι).symm v) := by
  let := f.sectionsAlgebra U
  rw [pullbackTildePiSectionsEquiv_apply, ← pullbackTildeSectionsEquiv_toLinearMap _ _ hU,
    LinearEquiv.coe_toLinearMap]

/-- The section with the single coordinate `a`, at `i`, is `a` times the pullback of the `i`-th
basis vector of `R^ι`. -/
@[simp]
theorem pullbackTildePiSectionsEquiv_single (U : X.Opens) (i : ι) (a : Γ(X, U)) :
    f.pullbackTildePiSectionsEquiv ι U (Pi.single i a) =
      a • f.pullbackTildeSections (ModuleCat.of R (ι → R)) U (Pi.single i 1) := by
  let := f.sectionsAlgebra U
  rw [pullbackTildePiSectionsEquiv_apply, piScalarRight_symm_single, pullbackTildeToSections_tmul]

/-- `pullbackTildePiSectionsEquiv` commutes with restriction to a smaller open: sections of
`f^* (R^ι)~` are restricted coordinatewise. -/
@[simp]
theorem map_pullbackTildePiSectionsEquiv {U V : X.Opens} (h : V ≤ U) (v : ι → Γ(X, U)) :
    ((Modules.pullback f).obj (tilde (ModuleCat.of R (ι → R)))).presheaf.map (homOfLE h).op
        (f.pullbackTildePiSectionsEquiv ι U v) =
      f.pullbackTildePiSectionsEquiv ι V fun i ↦ X.presheaf.map (homOfLE h).op (v i) := by
  let := f.sectionsAlgebra U
  let := f.sectionsAlgebra V
  rw [pullbackTildePiSectionsEquiv_apply, map_pullbackTildeToSections,
    pullbackTildePiSectionsEquiv_apply]
  refine congrArg _ ((LinearEquiv.eq_symm_apply _).2 ((piScalarRight_rTensor Γ(X, U) _ _).trans ?_))
  rw [LinearEquiv.apply_symm_apply]
  exact funext fun i ↦ RingHom.congr_fun (f.resₐ_toRingHom h) (v i)

end Pi

/-- `pullbackTildeSectionsEquiv` is obtained in two steps: from the base change along
`R → Γ(Spec R, ⊤)` which identifies `M` with the global sections of `M~`, and from the base change
of sections along `f`. -/
theorem pullbackSectionsLE_equiv_cancelBaseChange_symm {U : X.Opens} (hU : IsAffineOpen U)
    (x : letI := f.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := f.sectionsAlgebra U
    letI := (f.appLE ⊤ U le_top).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj (tilde M), U) (f.appLE ⊤ U le_top).hom
    haveI := IsScalarTower.of_compHom Γ(Spec R, ⊤) Γ(X, U) Γ((Modules.pullback f).obj (tilde M), U)
    haveI : IsScalarTower R Γ(Spec R, ⊤) Γ(X, U) := .of_algebraMap_eq' (f.algebraMap_sections U)
    (f.isBaseChange_pullbackSectionsLE_appLE (tilde M) (isAffineOpen_top _) hU le_top).equiv
        (((isBaseChange_tildeToTop M).cancelBaseChange Γ(X, U) Γ(X, U)).symm x) =
      f.pullbackTildeSectionsEquiv M hU x := by
  let := f.sectionsAlgebra U
  let := (f.appLE ⊤ U le_top).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj (tilde M), U) (f.appLE ⊤ U le_top).hom
  have := IsScalarTower.of_compHom Γ(Spec R, ⊤) Γ(X, U) Γ((Modules.pullback f).obj (tilde M), U)
  have : IsScalarTower R Γ(Spec R, ⊤) Γ(X, U) := .of_algebraMap_eq' (f.algebraMap_sections U)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [IsBaseChange.cancelBaseChange_symm_tmul, IsBaseChange.equiv_tmul,
      LinearMap.coe_toLinearMapOfCompHom, pullbackTildeSectionsEquiv_tmul,
      pullbackTildeSections_apply]

section Comp

variable {Y : Scheme.{u}} (g : Y ⟶ X) {π : X ⟶ Spec R} {π' : Y ⟶ Spec R} (hπ : g ≫ π = π')

/-- The canonical isomorphism `g^* π^* M~ ≅ π'^* M~` sends the pullback of a section `a ⊗ m` over an
affine open `U` to the section `g^* a ⊗ m` over an affine open `V ≤ g⁻¹ U`. -/
theorem pullbackCompIsoOfEq_hom_app_pullbackTildeSectionsEquiv {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (x : letI := π.sectionsAlgebra U; Γ(X, U) ⊗[R] M) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    ((Modules.pullbackCompIsoOfEq hπ).hom.app (tilde M)).app V
        (g.pullbackSectionsLE _ U V hVU (π.pullbackTildeSectionsEquiv M hU x)) =
      π'.pullbackTildeSectionsEquiv M hV
        ((Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor M x) := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, pullbackTildeSectionsEquiv_tmul, pullbackTildeSectionsEquiv_tmul,
      map_smulₛₗ, Modules.Hom.app_smul, pullbackTildeSections_apply, pullbackTildeSections_apply,
      AlgHom.toLinearMap_apply, appLEₐ_apply]
    exact congrArg (_ • ·) (Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE hπ (tilde M) ⊤ U
      le_top V hVU _)

end Comp

end AlgebraicGeometry.Scheme.Hom
