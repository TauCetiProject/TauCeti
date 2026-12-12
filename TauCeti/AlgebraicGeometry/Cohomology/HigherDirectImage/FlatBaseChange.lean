/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Comparison
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Flat base change for higher direct images

Consider a cartesian square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

with `f` quasi-compact and quasi-separated and `g` flat. This file proves that for every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`TauCeti.AlgebraicGeometry.higherDirectImageBaseChange : g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an
isomorphism (`CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`). No hypothesis on
`Y` or `Y'` is needed.

A morphism of sheaves is an isomorphism once it is bijective on the sections over the members of a
basis of opens. The affine opens `V` of `Y'` whose image lies in an affine open `U` of `Y` form a
basis, so it suffices to show that the map is bijective on the sections over such a `V`. Write
`A = Γ(Y, U)`, `B = Γ(Y', V)`, and `X_U = f⁻¹ U` and `W = f'⁻¹ V` for the open subschemes, so that
`W ⟶ X_U`, the restriction of `g'`, is the base change of `X_U` along the flat
`Spec B ⟶ Spec A`. On the source, the sections of `g^* R^q f_* M` over `V` are
`B ⊗_A Γ(U, R^q f_* M)` (`Scheme.Hom.isBaseChange_pullbackSectionsLE`), and
`Γ(U, R^q f_* M) = H^q(f⁻¹ U, M) = H^q(X_U, M|_{X_U})`, `A`-linearly
(`Scheme.Hom.higherDirectImageSectionsAddEquiv`, `Scheme.Opens.cohomologyOnPullbackι` and
`Scheme.Hom.cohomologyOnPullbackι_higherDirectImageSectionsAddEquiv_symm_smul`). On the target,
the sections of `R^q f'_* g'^* M` over `V` are `H^q(W, g'^* M)`, which maps injectively and
`B`-linearly into the cohomology of the open subscheme `W` with coefficients in the restriction of
`g'^* M`. Composed with this embedding, the base change map is pullback on cohomology along
`W ⟶ X_U` (`higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv` and
`Scheme.Hom.cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι`), extended `B`-linearly,
which is the flat base change isomorphism `B ⊗_A H^q(X_U, M|_{X_U}) ≅ H^q(W, M|_W)` of
`TauCeti.AlgebraicGeometry.bijective_cohomologyOnBaseChange`.

## Main declarations

* `cohomologyOnBaseChangeResLE`: the cohomology comparison for the restricted square.
* `bijective_higherDirectImageBaseChange_app_app_of_bijective_cohomologyOnBaseChange`:
  the affine-open criterion.
* `isIso_higherDirectImageBaseChange_app_of_bijective_cohomologyBaseChange`: the affine-base
  criterion over the original coefficient rings.
* `CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`: **flat base change**, the base
  change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism for a cartesian square with
  flat `g`, quasi-compact quasi-separated `f` and quasi-coherent `M`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
* The base change map over an arbitrary base, on which the statement here rests, follows the
  approach of the Tau Ceti pull request
  [#45755](https://github.com/TauCetiProject/TauCeti/pull/45755) by Axel Delaval, Jie Xu and
  Shitan Xu (see `TauCeti.AlgebraicGeometry.higherDirectImageBaseChange`).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

section FlatBaseChange

variable (H : IsPullback g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- The preimage of an affine open is a scheme over the spectrum of its section ring. -/
abbrev affinePreimageOverSpec {U : Y.Opens} (hU : IsAffineOpen U) :
    (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(Y, U))) :=
  ⟨f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom⟩

/-- Cohomology base change for the cartesian square over affine opens `V ≤ g⁻¹ U`. -/
abbrev cohomologyOnBaseChangeResLE {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :=
  let hle : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
    (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  let := affinePreimageOverSpec (f := f) hU
  let := affinePreimageOverSpec (f := f') hV
  cohomologyOnBaseChange (H.isPullback_resLE_preimage hU hV hVU hle)
    ((pullback (f ⁻¹ᵁ U).ι).obj M) q ⊤

/-- On affine opens `V ≤ g⁻¹ U`, bijectivity of the cohomology comparison for the
restricted cartesian square implies bijectivity of the higher direct image comparison. -/
theorem bijective_higherDirectImageBaseChange_app_app_of_bijective_cohomologyOnBaseChange
    {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (hBC : Function.Bijective (cohomologyOnBaseChangeResLE H q M hU hV hVU)) :
    Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) := by
  -- Outline: identify the source with `Γ(Y', V) ⊗ H^q(f⁻¹ U, M)` and embed the target in the
  -- cohomology of `f'⁻¹ V`; the composite is the base change map of the open subscheme
  -- `f⁻¹ U` over `Spec Γ(Y, U)` (`hcomm`), which is bijective.
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  have hle : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
    (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  let N := (f.higherDirectImage q).obj M
  let φ := (higherDirectImageBaseChange H.w q).app M
  -- `f'⁻¹ V ⟶ f⁻¹ U` is the base change of `f⁻¹ U` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  let := affinePreimageOverSpec (f := f) hU
  let := affinePreimageOverSpec (f := f') hV
  have H₀ : IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle)
      ((f' ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(Y', V))) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(Y, U)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(Y', V)))) :=
    H.isPullback_resLE_preimage hU hV hVU hle
  -- The source: sections of `g^* N` over `V` are `Γ(Y', V) ⊗ Γ(U, N)`.
  let : Module Γ(Y, U) Γ((pullback g).obj N, V) := Module.compHom _ (algebraMap Γ(Y, U) Γ(Y', V))
  have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let ψ₀ : Γ(N, U) →ₗ[Γ(Y, U)] Γ((pullback g).obj N, V) :=
    { toFun := g.pullbackSectionsLE N U V hVU
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N U V hVU).map_smulₛₗ }
  have hψ₀ : IsBaseChange Γ(Y', V) ψ₀ :=
    g.isBaseChange_pullbackSectionsLE N hU hV hVU (fun _ ↦ rfl) ψ₀ (fun _ ↦ rfl)
  let φV : Γ((pullback g).obj N, V) →ₗ[Γ(Y', V)]
      Γ((f'.higherDirectImage q).obj ((pullback g').obj M), V) :=
    φ.appₗ V
  -- Sections of higher direct images over `U` and `V` are cohomology of the open subschemes.
  let e := f.higherDirectImageSectionsLinearEquiv M q hU
  let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
  -- Through `e` and `κ`, the base change map is the base change map on the cohomology of
  -- `f⁻¹ U`, up to the bijective `Γ(Y', V)`-linear transport of coefficients.
  let ψ :=
    { toFun := g'.cohomologyResLETransport M q hle
      map_add' := map_add _
      map_smul' := fun a z ↦
        cohomologyResLETransport_smul g' M q hle (R := Γ(Y', V)) a z : _ →ₗ[_] _ }
  let b := ψ.comp ((cohomologyOnBaseChange H₀ _ q ⊤).comp
    (LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _ e).toLinearMap)
  have hcomm (s : Γ(N, U)) :
      κ (φV (hψ₀.equiv (1 ⊗ₜ s))) = b (1 ⊗ₜ s) := by
    obtain ⟨c, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M q hU).surjective s
    simp only [b, ψ, LinearMap.comp_apply, LinearMap.coe_mk, IsBaseChange.equiv_tmul,
      one_smul, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
      cohomologyOnBaseChange_tmul, e,
      higherDirectImageSectionsLinearEquiv_higherDirectImageSectionsAddEquiv]
    exact (congrArg κ (φ.appₗ_apply V _)).trans
      (higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app H.w q M hU hV hVU
        hle c)
  have hb : Function.Bijective b :=
    (g'.bijective_cohomologyResLETransport M q hle).comp (hBC.comp (LinearEquiv.bijective _))
  rw [← φ.coe_appₗ V]
  have hφ : Function.Bijective (κ ∘ φV) :=
    TensorProduct.bijective_of_tensor_comparison hψ₀.equiv (κ.toLinearMap.comp φV) b hb hcomm
  exact hφ.of_comp_left κ.injective

/-- **Flat base change for higher direct images.** Let `g' ≫ f = f' ≫ g` be a cartesian square of
schemes with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated. For every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app [Flat g] :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  refine Scheme.Modules.Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_higherDirectImageBaseChange_app_app_of_bijective_cohomologyOnBaseChange H q M
        V.val.2.property V.val.1.property V.property ?_)
  let U := V.val.2.val
  let W := V.val.1.val
  let : Algebra Γ(Y, U) Γ(Y', W) := (g.appLE U W V.property).hom.toAlgebra
  let := affinePreimageOverSpec (f := f) V.val.2.property
  let := affinePreimageOverSpec (f := f') V.val.1.property
  have : Module.Flat Γ(Y, U) Γ(Y', W) :=
    HasRingHomProperty.appLE @Flat g ‹_› V.val.2 V.val.1 V.property
  have : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.1 (f.isCompact_preimage V.val.2.property.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ U) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U).isOpen).1
      (f.isQuasiSeparated_preimage V.val.2.property.isQuasiSeparated)
  unfold cohomologyOnBaseChangeResLE
  exact bijective_cohomologyOnBaseChange _ _ isCompact_univ isQuasiSeparated_univ q

end FlatBaseChange

section AffineBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [X.Over (Spec (.of R))] [X'.Over (Spec (.of S))]

local notation "f₀" => X ↘ Spec (CommRingCat.of R)
local notation "f₁" => X' ↘ Spec (CommRingCat.of S)
local notation "g₀" => Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- Pullback of global sections over a spectrum exhibits extension of scalars. -/
private theorem exists_globalSections_pullback_equiv
    (N : (Spec (.of R)).Modules) [N.IsQuasicoherent] :
    let P := (pullback g₀).obj N
    ∃ e : S ⊗[R] Γ(N, ⊤) ≃ₗ[S] Γ(P, ⊤),
      ∀ x : Γ(N, ⊤), e (1 ⊗ₜ x) = Scheme.Hom.pullbackSections g₀ N ⊤ x := by
  let gRS := g₀
  let P := (pullback gRS).obj N
  let : Algebra R Γ(Spec (.of R), ⊤) :=
    (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun r x ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul R _ N r x).symm
  let : Algebra S Γ(Spec (.of S), gRS ⁻¹ᵁ ⊤) :=
    (((Spec (.of S)).baseRingToStructurePresheaf S).app (op (gRS ⁻¹ᵁ ⊤))).hom.toAlgebra
  let := sectionsBaseModule S P (gRS ⁻¹ᵁ ⊤)
  have : IsScalarTower S Γ(Spec (.of S), gRS ⁻¹ᵁ ⊤) Γ(P, gRS ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R Γ(P, gRS ⁻¹ᵁ ⊤) := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S Γ(P, gRS ⁻¹ᵁ ⊤) := IsScalarTower.of_compHom R S Γ(P, _)
  have Hg : IsPullback gRS (Spec (.of S) ↘ Spec (.of S))
      (Spec (.of R) ↘ Spec (.of R)) g₀ := by
    simpa only [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      using (IsPullback.id_horiz gRS).flip
  have hσ := gRS.isBaseChange_pullbackSections N ⊤ Hg (isAffineOpen_top _)
  refine ⟨hσ.equiv.trans (globalSectionsLinearEquivSectionsBaseTop S P).symm, fun x ↦ ?_⟩
  have hx := hσ.equiv_tmul (1 : S) x
  rw [one_smul] at hx
  exact (globalSectionsLinearEquivSectionsBaseTop_symm_apply S P _).trans
    (hx.trans (gRS.pullbackSectionsBaseLinear_apply N ⊤ Hg.toCommSq x))

/-- Over affine bases, the higher direct image comparison sends the pullback of the
section defined by `x` to the section defined by base change of `1 ⊗ₜ x`. -/
private theorem higherDirectImageBaseChange_app_top_pullbackSections
    (H : IsPullback g' f₁ f₀ g₀) (M : X.Modules) [M.IsQuasicoherent]
    [QuasiCompact f₀] [QuasiSeparated f₀] [QuasiCompact f₁] [QuasiSeparated f₁]
    [(f₀).IsOver (Spec (.of R))] [(f₁).IsOver (Spec (.of S))] (q : ℕ)
    (x : Cohomology M q) :
    ((higherDirectImageBaseChange H.w q).app M).app ⊤
        ((g₀).pullbackSections _ ⊤
          ((f₀).cohomologyHigherDirectImageGlobalSectionsLinearEquiv M q R x)) =
      (f₁).cohomologyHigherDirectImageGlobalSectionsLinearEquiv ((pullback g').obj M) q S
        (cohomologyBaseChange H M q (1 ⊗ₜ x)) := by
  rw [cohomologyBaseChange_tmul, one_smul,
    cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply,
    cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply,
    ← Scheme.Hom.pullbackSectionsLE_top]
  refine (higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv H.w q M
    (isAffineOpen_top _) (isAffineOpen_top _) (g₀).preimage_top.ge _).trans ?_
  let M' := (pullback g').obj M
  apply congrArg ((f₁).higherDirectImageSectionsAddEquiv M' q (isAffineOpen_top _))
  let z := g'.cohomologyOnPullback M q ⊤ ((cohomologyOnTopBaseLinearEquiv M R q).symm x)
  exact (congrArg (fun k ↦ k z) (cohomologyOnRes_refl M' q ⊤)).trans
    (g'.cohomologyOnPullback_cohomologyOnTopBaseLinearEquiv_symm M R S q x)

/-- The higher direct image comparison over affine bases is an isomorphism whenever the
canonical scalar extension map on cohomology is bijective. -/
theorem isIso_higherDirectImageBaseChange_app_of_bijective_cohomologyBaseChange
    (H : IsPullback g' f₁ f₀ g₀) (M : X.Modules) [M.IsQuasicoherent]
    [QuasiCompact f₀] [QuasiSeparated f₀] (q : ℕ)
    (h : Function.Bijective (cohomologyBaseChange H M q)) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  have : QuasiCompact f₁ := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f₁ := MorphismProperty.of_isPullback H inferInstance
  let fR := f₀
  let fS := f₁
  let N := (fR.higherDirectImage q).obj M
  let N' := (fS.higherDirectImage q).obj ((pullback g').obj M)
  let P := (pullback g₀).obj N
  let φ : P ⟶ N' := (higherDirectImageBaseChange H.w q).app M
  let : Algebra S Γ(Spec (.of S), ⊤) :=
    (((Spec (.of S)).baseRingToStructurePresheaf S).app (op ⊤)).hom.toAlgebra
  have : IsScalarTower S Γ(Spec (.of S), ⊤) Γ(P, ⊤) :=
    .of_algebraMap_smul fun s x ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S _ P s x).symm
  have : IsScalarTower S Γ(Spec (.of S), ⊤) Γ(N', ⊤) :=
    .of_algebraMap_smul fun s x ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S _ N' s x).symm
  have : fR.IsOver (Spec (.of R)) := ⟨by simp [fR, specOverSpec_over]⟩
  have : fS.IsOver (Spec (.of S)) := ⟨by simp [fS, specOverSpec_over]⟩
  -- Identify the global sections of the pullback with the scalar extension of `Γ(N, ⊤)`.
  obtain ⟨σ, hσ⟩ := exists_globalSections_pullback_equiv (S := S) N
  -- Express the comparison between the two cohomology modules as a map on global sections.
  let e := fR.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M q R
  let e' := fS.cohomologyHigherDirectImageGlobalSectionsLinearEquiv ((pullback g').obj M) q S
  let φS := (φ.appₗ ⊤).restrictScalars S
  let b := e'.toLinearMap.comp ((cohomologyBaseChange H M q).comp
    (e.symm.baseChange R S _ _).toLinearMap)
  -- An equality on unit tensors identifies the two maps out of the scalar extension.
  have hgen (s : Γ(N, ⊤)) : φS (σ (1 ⊗ₜ s)) = b (1 ⊗ₜ s) := by
    obtain ⟨x, rfl⟩ := e.surjective s
    simp only [hσ, φS, b, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
    refine ((LinearMap.restrictScalars_apply S (φ.appₗ ⊤) _).trans
      (φ.appₗ_apply ⊤ _)).trans (higherDirectImageBaseChange_app_top_pullbackSections H M q x)
  have hb : Function.Bijective b :=
    e'.bijective.comp (h.comp (LinearEquiv.bijective _))
  have hbij : Function.Bijective φS :=
    TensorProduct.bijective_of_tensor_comparison σ φS b hb hgen
  -- On an affine scheme the global sections functor detects isomorphisms.
  apply Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top φ
  have hφ : (fun x : Γ(P, ⊤) ↦ ((Scheme.Modules.sectionsFunctor ⊤).map φ).hom x) =
      (fun x : Γ(P, ⊤) ↦ φS x) :=
    funext fun x ↦ (sectionsFunctor_map_hom_apply ⊤ φ x).trans
      ((LinearMap.restrictScalars_apply S (φ.appₗ ⊤) x).trans (φ.appₗ_apply ⊤ x)).symm
  exact (congrArg Function.Bijective hφ).mpr hbij

end AffineBaseChange

end TauCeti.AlgebraicGeometry
