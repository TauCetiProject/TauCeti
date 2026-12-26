/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Stalk
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.FormalGlueing.Torsion
import TauCeti.RingTheory.IsTensorProduct.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# The sections of the module `M^Δ` on a formal spectrum

Let `A` be a noetherian adic ring with ideal of definition `I`, let `M` be an `A`-module, and let
`i^* M~` be the associated module on `Spf A` (`TauCeti.FormalScheme.Spf.pullbackTilde`), where
`i : Spf A ⟶ Spec A` is the canonical morphism. For `M` finite this is the coherent module `M^Δ`
(`TauCeti.FormalScheme.Spf.completedTilde`). This file computes its sections (EGA I, Ch. I,
10.10.2, for `M` finite):

`Γ(D(f), i^* M~) ≃ A_{f} ⊗_A M` for `f ∈ A`, and `Γ(Spf A, i^* M~) ≃ M`,

where `A_{f}` is the completed localisation, the ring of functions on `D(f)`.

The proof has three steps.

* If `M` is `I`-power torsion, that is, every element of `M` is killed by a power of `I`, then `M~`
  is supported on the closed subset `V(I)`, which is the image of `i`, and its stalks there agree
  with those of `i^* M~`. So `M~ ⟶ i_* i^* M~` is an isomorphism, `Γ(D(f), i^* M~)` is the
  localisation `M_f`, and `M_f = A_{f} ⊗_A M` because `A_f` and `A_{f}` agree modulo the powers of
  `I`. This step does not need `A` to be noetherian.
* If `M` is finite, then `A_{f} ⊗_A M` is complete for the `I`-adic topology, being finite over the
  noetherian complete ring `A_{f}`. The kernels of `Γ(D(f), M^Δ) → Γ(D(f), (M ⧸ Iⁿ M)^Δ)` form a
  filtration with zero intersection, as one sees on stalks. By the first step the canonical map
  `A_{f} ⊗_A M → Γ(D(f), M^Δ)` is bijective modulo the `n`-th steps of the two filtrations for
  every `n`, so it is bijective by successive approximation
  (`TauCeti.IsCompleteFiltration.surjOn`).
* In general every section over the quasi-compact open `D(f)` comes from a finite submodule of `M`,
  because `M ↦ i^* M~` is exact.

## Main definitions and results

* `TauCeti.FormalScheme.Spf.pullbackTilde.basicOpenComparison M f`: the canonical map
  `A_{f} ⊗_A M → Γ(D(f), i^* M~)`. It is natural in `M` (`basicOpenComparison_naturality`) and
  compatible with restriction (`basicOpenRes_basicOpenComparison`). On germs it is the isomorphism
  `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭` after `A_{f} → 𝒪_{Spf A, 𝔭}` (`germ_basicOpenComparison`).
* `TauCeti.FormalScheme.Spf.pullbackTilde.basicOpenSectionsEquiv M f`: it is an isomorphism for `A`
  noetherian. Equivalently, `M → Γ(D(f), i^* M~)` is a base change along `A → A_{f}`
  (`isBaseChange_toBasicOpenSections`).
* `TauCeti.FormalScheme.Spf.pullbackTilde.globalSectionsEquiv M`: the isomorphism
  `M ≃ Γ(Spf A, i^* M~)`, for `A` noetherian.
* `TauCeti.FormalScheme.Spf.pullbackTilde.fullyFaithful`: the functor `M ↦ i^* M~` is fully
  faithful, for `A` noetherian. Hence so is `M ↦ M^Δ`.
* `TauCeti.FormalScheme.Spf.pullbackTilde.isZero_obj_iff`,
  `TauCeti.FormalScheme.Spf.isZero_completedTilde_obj_iff`: `i^* M~ = 0` if and only if `M = 0`,
  for `A` noetherian.
* `TauCeti.FormalScheme.Spf.pullbackTilde.isIso_unit_app_of_primaryComponent_eq_top`,
  `TauCeti.FormalScheme.Spf.pullbackTilde.basicOpenComparison_bijective_of_primaryComponent_eq_top`:
  if `M` is `I`-power torsion, then `M~ ≅ i_* i^* M~`, and
  `A_{f} ⊗_A M ≃ Γ(D(f), i^* M~)` without `A` being noetherian.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.8.8 and
  10.10.1–10.10.2.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct

namespace TauCeti.FormalScheme.Spf

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

namespace pullbackTilde

variable (M : ModuleCat.{u} A)

open AdicRing

/-- If every element of `M` is killed by a power of the ideal of definition `I`, then the unit
`M~ ⟶ i_* i^* M~` for the canonical morphism `i : Spf A ⟶ Spec A` is an isomorphism: both sides are
supported on `V(I)`, the image of `i`, and have the same stalks there. -/
theorem isIso_unit_app_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction
      (toRingCatSheafHom (ofSpfToSpec A))).unit.app
        ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M))) := by
  let φ := toRingCatSheafHom (ofSpfToSpec A)
  let G := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)
  let F := (SheafOfModules.toSheaf _).obj ((SheafOfModules.pullback φ).obj G)
  -- By definition, the stalks of `G` are those of `M~`, the presheaf of groups underlying `i^* M~`
  -- is `F.obj`, and that underlying `i_* i^* M~` is its direct image. So the goal is that the map
  -- `(M~)_y → (i_* F)_y` induced by the unit is bijective.
  refine (SheafOfModules.isIso_iff_forall_bijective_stalkMap _).mpr fun y ↦ ?_
  by_cases hy : y ∈ Set.range (ofSpfToSpec A).hom.base
  · obtain ⟨p, rfl⟩ := hy
    have h1 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u}
      isClosedEmbedding_ofSpfToSpec.isInducing F.obj p
    have h3 := (ConcreteCategory.isIso_iff_bijective _).mp h1
    have h4 := toPullbackStalk_bijective_of_primaryComponent_eq_top p M hM
    -- `(M~)_{i(p)} → (i^* M~)_p` is the stalk map of the unit followed by `(i_* F)_{i(p)} → F_p`
    rw [← funext (TauCeti.SheafOfModules.stalkPushforward_stalkFunctor_map_unit φ G p)] at h4
    exact (Function.Bijective.of_comp_iff' h3 _).mp h4
  · -- both stalks vanish
    have h1 := AddCommGrpCat.subsingleton_of_isZero
      (TauCeti.Topology.isZero_stalk_pushforward_of_notMem_closure_range
      (ofSpfToSpec A).hom.base F (y := y)
      (by rwa [isClosedEmbedding_ofSpfToSpec.isClosed_range.closure_eq]))
    have h2 := tilde.subsingleton_stalk_of_primaryComponent_eq_top (R := .of A) M y hM fun h ↦ hy
      ⟨⟨y, (mem_carrier_iff_le (IsAdicRing.ideal_spec A).2.1).mpr h⟩, ofSpfToSpec_base_apply _⟩
    exact ⟨fun _ _ _ ↦ h2.elim _ _, fun t ↦ ⟨0, h1.elim _ _⟩⟩

/-- If `M` is `I`-power torsion, then `Γ(U, M~) → Γ(i⁻¹ U, i^* M~)` is bijective for every
open `U` of `Spec A`, since `M~ ⟶ i_* i^* M~` is an isomorphism. -/
theorem unitApp_bijective_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) (U : (Spec (.of A)).Opens) :
    Function.Bijective (unitApp M U) := by
  let S := Modules.sectionsFunctor (Spec (.of A)).toFormalScheme U
  let η := (SheafOfModules.pullbackPushforwardAdjunction
    (toRingCatSheafHom (ofSpfToSpec A))).unit.app
      ((Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M))
  have : IsIso η := isIso_unit_app_of_primaryComponent_eq_top M hM
  have h := (ConcreteCategory.isIso_iff_bijective _).mp (Functor.map_isIso S η)
  rw [show ⇑(S.map η) = _ from funext (SheafOfModules.openSectionsFunctor_map_apply η)] at h
  rw [show ⇑(unitApp M U) = _ from funext (unitApp_apply M U)]
  -- sections of `i_* i^* M~` over `U` are by definition sections of `i^* M~` over `i⁻¹ U`
  exact h

variable (f : A)

/-- The canonical `A`-linear map `M → Γ(D(f), i^* M~)`: the map `M → Γ(Spf A, i^* M~)` followed by
restriction to `D(f)`. -/
noncomputable def toBasicOpenSections :
    M →ₗ[A] (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M) where
  -- restriction of scalars does not change the underlying group of sections over `D(f)`
  toFun m := SheafOfModules.res ((pullbackTilde A).obj M) (U := basicOpen f) (V := ⊤) le_top
    (toGlobalSections M m)
  map_add' a b := (congrArg _ (map_add _ a b)).trans (map_add _ _ _)
  map_smul' a m := by
    refine (congrArg _ (map_smul (toGlobalSections M).hom a m)).trans ?_
    -- `A` acts on `Γ(Spf A, i^* M~)`, by restriction of scalars, as the global function `a`
    exact (congrArg _ (ModuleCat.restrictScalars.smul_def' (topSectionsIso A).inv.hom a _)).trans
      ((map_smulₛₗ (SheafOfModules.res _ _) _ _).trans
        ((basicOpenSectionsFunctor_algebraMap_smul _ f a _).symm.trans (algebraMap_smul _ a _)))

/-- The canonical map `M → Γ(D(f), i^* M~)` is `toGlobalSections` followed by restriction. As a
`simp` lemma it is used from right to left, since the other lemmas are stated for
`toBasicOpenSections`. -/
@[simp ←]
theorem toBasicOpenSections_apply (m : M) :
    toBasicOpenSections M f m =
      SheafOfModules.res ((pullbackTilde A).obj M) (U := basicOpen f) (V := ⊤) le_top
        (toGlobalSections M m) := (rfl)

/-- The restriction maps `basicOpenRes` are compatible with the canonical maps
`M → Γ(D(f), i^* M~)`. -/
@[simp]
theorem basicOpenRes_toBasicOpenSections {f g : A} (h : basicOpen g ≤ basicOpen f) (m : M) :
    basicOpenRes ((pullbackTilde A).obj M) h (toBasicOpenSections M f m) =
      toBasicOpenSections M g m := by
  rw [basicOpenRes_apply, toBasicOpenSections_apply, toBasicOpenSections_apply]
  exact SheafOfModules.res_res _ h le_top _

/-- The germ of the section over `D(f)` given by `m` is that of the global section given by `m`. -/
@[simp]
theorem germ_toBasicOpenSections {p : carrier A} (hp : p ∈ basicOpen f) (m : M) :
    SheafOfModules.germ ((pullbackTilde A).obj M) hp (toBasicOpenSections M f m) =
      SheafOfModules.germ ((pullbackTilde A).obj M) (U := ⊤) trivial (toGlobalSections M m) := by
  rw [toBasicOpenSections_apply]
  exact SheafOfModules.germ_res _ le_top hp _

/-- The canonical maps `M → Γ(D(f), i^* M~)` are natural in `M`. -/
@[simp]
theorem basicOpenSectionsFunctor_map_toBasicOpenSections {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (m : M) : (basicOpenSectionsFunctor A f).map ((pullbackTilde A).map g)
      (toBasicOpenSections M f m) = toBasicOpenSections N f (g m) := by
  rw [basicOpenSectionsFunctor_map_apply, toBasicOpenSections_apply, toBasicOpenSections_apply,
    ← sectionsFunctor_map_toGlobalSections]
  exact SheafOfModules.openSectionsFunctor_map_res _ _ _

/-- The canonical `A_{f}`-linear map `A_{f} ⊗_A M → Γ(D(f), i^* M~)`, for any `A`-module `M`. -/
noncomputable def basicOpenComparison :
    CompletedAway A f ⊗[A] M →ₗ[CompletedAway A f]
      (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M) :=
  (toBasicOpenSections M f).liftBaseChange (CompletedAway A f)

/-- The canonical map sends `r ⊗ m` to `r` times the section over `D(f)` given by `m`. -/
@[simp]
theorem basicOpenComparison_tmul (r : CompletedAway A f) (m : M) :
    basicOpenComparison M f (r ⊗ₜ m) =
      r • (toBasicOpenSections M f m : (basicOpenSectionsFunctor A f).obj _) :=
  LinearMap.liftBaseChange_tmul (CompletedAway A f) (toBasicOpenSections M f) r m

/-- The canonical map `A_{f} ⊗_A M → Γ(D(f), i^* M~)` is natural in `M`. -/
@[simp]
theorem basicOpenComparison_naturality {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (t : CompletedAway A f ⊗[A] M) :
    (basicOpenSectionsFunctor A f).map ((pullbackTilde A).map g) (basicOpenComparison M f t) =
      basicOpenComparison N f (g.hom.lTensor _ t) := by
  have h : toBasicOpenSections N f ∘ₗ g.hom =
      ((basicOpenSectionsFunctor A f).map ((pullbackTilde A).map g)).hom.restrictScalars A ∘ₗ
        toBasicOpenSections M f :=
    LinearMap.ext fun m ↦ (basicOpenSectionsFunctor_map_toBasicOpenSections f g m).symm
  rw [← LinearMap.baseChange_eq_lTensor]
  exact (LinearMap.congr_fun (LinearMap.liftBaseChange_comp_baseChange (CompletedAway A f) h)
    t).symm

/-- The germ at `𝔭 ∈ D(f)` of the section over `D(f)` given by `t ∈ A_{f} ⊗_A M` corresponds, under
the isomorphism `𝒪_{Spf A, 𝔭} ⊗_A M ≃ (i^* M~)_𝔭`, to the image of `t` under
`A_{f} → 𝒪_{Spf A, 𝔭}`. -/
@[simp]
theorem germ_basicOpenComparison {p : carrier A} (hp : p ∈ basicOpen f)
    (t : CompletedAway A f ⊗[A] M) :
    SheafOfModules.germ ((pullbackTilde A).obj M) hp (basicOpenComparison M f t) =
      stalkEquiv p M ((germAway p ⟨f, mem_basicOpen.mp hp⟩).toLinearMap.rTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    rw [basicOpenComparison_tmul, germ_basicOpenSectionsFunctor_smul, germ_toBasicOpenSections]
    exact (stalkEquiv_tmul p M _ m).symm
  | add x y hx hy =>
    -- `simp` cannot use `map_add` here: it does not see that restriction of scalars keeps the group
    -- of sections over `D(f)`, on which `germ` is additive
    refine (congrArg _ (map_add _ x y)).trans ((map_add (SheafOfModules.germ _ hp) _ _).trans ?_)
    rw [hx, hy]
    exact ((congrArg _ (map_add _ x y)).trans (map_add (stalkEquiv p M) _ _)).symm

/-- The canonical maps `A_{f} ⊗_A M → Γ(D(f), i^* M~)` are compatible with restriction to smaller
basic opens, where `A_{f} → A_{g}` is the restriction map of completed localisations. -/
@[simp]
theorem basicOpenRes_basicOpenComparison {f g : A} (h : basicOpen g ≤ basicOpen f)
    (t : CompletedAway A f ⊗[A] M) :
    basicOpenRes ((pullbackTilde A).obj M) h (basicOpenComparison M f t) =
      basicOpenComparison M g ((CompletedAway.restrict
        ((basicOpen_le_basicOpen_iff (IsAdicRing.ideal_spec A).2.1).mp h)).toLinearMap.rTensor M
          t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r m =>
    rw [basicOpenComparison_tmul, LinearMap.rTensor_tmul, basicOpenComparison_tmul,
      ← basicOpenRes_toBasicOpenSections M h]
    exact map_smulₛₗ (basicOpenRes ((pullbackTilde A).obj M) h) r _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `M` is `I`-power torsion, then `Γ(D(f), i^* M~)` is the localisation `M_f`: it is
`Γ(D(f), M~)`, since `M~ ⟶ i_* i^* M~` is an isomorphism. -/
theorem isLocalizedModule_toBasicOpenSections_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) :
    IsLocalizedModule.Away f (toBasicOpenSections M f) := by
  let D := PrimeSpectrum.basicOpen f
  let N := (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)
  let L := (modulesSpecToSheaf.obj (tilde (R := .of A) M)).presheaf.obj (op D)
  have hD : basicOpen f = (Opens.map (ofSpfToSpec A).hom.base).obj D :=
    (opensMap_ofSpfToSpec_basicOpen f).symm
  -- the unit `Γ(D(f), M~) → Γ(D(f), i^* M~)`, as an `A`-linear map
  let ψ : L →ₗ[A] N :=
    { toFun := fun x ↦ SheafOfModules.res ((pullbackTilde A).obj M) hD.le (unitApp M D x)
      map_add' := fun x y ↦ (congrArg _ (map_add _ x y)).trans (map_add _ _ _)
      map_smul' := fun a x ↦ by
        refine (congrArg _ (unitApp_smul M D a x)).trans
          ((map_smulₛₗ (SheafOfModules.res _ _) _ _).trans ?_)
        exact (basicOpenSectionsFunctor_smul ((pullbackTilde A).obj M)
          ((ConcreteCategory.congr_hom (algebraMap_comp_basicOpenSectionsIso_inv f) a).trans
            (ConcreteCategory.congr_hom ((ofSpf A).presheaf.map_comp _ _) _)) _).symm.trans
              (algebraMap_smul _ a _) }
  have hψ : Function.Bijective ψ := (SheafOfModules.res_bijective _ hD.le hD.ge).comp
    (unitApp_bijective_of_primaryComponent_eq_top M hM D)
  have hl : toBasicOpenSections M f = ψ ∘ₗ (tilde.toOpen (R := .of A) M D).hom := by
    refine LinearMap.ext fun m ↦ ?_
    -- the section of `M~` over `D(f)` given by `m` is the restriction of the global one
    have hm : unitApp M D _ = unitApp M D (tilde.toOpen (R := .of A) M D m) := congrArg _
      (ConcreteCategory.congr_hom (tilde.toOpen_res (R := .of A) M ⊤ D (homOfLE le_top)) m)
    refine Eq.trans ?_ (congrArg (SheafOfModules.res _ hD.le)
      ((res_unitApp M (le_top : D ≤ ⊤) (tilde.toOpen (R := .of A) M ⊤ m)).trans hm))
    exact (toBasicOpenSections_apply M f m).trans
      ((congrArg _ (toGlobalSections_apply M m)).trans (SheafOfModules.res_res _ _ _ _).symm)
  -- instance search finds this over a variable ring `B : CommRingCat`, but not over `.of A`, where
  -- the type of `f` is `A` and not the carrier of a `CommRingCat`
  have h (B : CommRingCat.{u}) (P : ModuleCat.{u} B) (b : B) :
      IsLocalizedModule.Away b (tilde.toOpen P (PrimeSpectrum.basicOpen b)).hom := inferInstance
  have := h (.of A) M f
  rw [hl]
  exact .of_linearEquiv (.powers f) (tilde.toOpen (R := .of A) M D).hom (.ofBijective ψ hψ)

/-- The canonical map `A_{f} ⊗_A M → Γ(D(f), i^* M~)` is bijective exactly when
`M → Γ(D(f), i^* M~)` is a base change along `A → A_{f}`. -/
theorem basicOpenComparison_bijective_iff : Function.Bijective (basicOpenComparison M f) ↔
    IsBaseChange (CompletedAway A f) (toBasicOpenSections M f) :=
  (TensorProduct.isBaseChange A M (CompletedAway A f)).bijective_iff_of_comp_eq _ fun m ↦
    (basicOpenComparison_tmul M f 1 m).trans (one_smul _ _)

/-- If `M` is `I`-power torsion, then `M → Γ(D(f), i^* M~)` is a base change along `A → A_{f}`. -/
theorem isBaseChange_toBasicOpenSections_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) :
    IsBaseChange (CompletedAway A f) (toBasicOpenSections M f) := by
  let R := Localization.Away f
  let S := CompletedAway A f
  let J := (IsAdicRing.ideal A).map (algebraMap A R)
  let N := (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)
  have : IsScalarTower A S N := isScalarTower_basicOpenSections _ f
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A R N := .to₁₂₄ A R S N
  let l : M →ₗ[A] N := toBasicOpenSections M f
  have hl : IsLocalizedModule.Away f l :=
    isLocalizedModule_toBasicOpenSections_of_primaryComponent_eq_top M f hM
  have h1 : IsBaseChange R l := (isLocalizedModule_iff_isBaseChange (.powers f) R l).mp hl
  -- `A_f → A_{f}` is surjective modulo `I`, so the `I`-power torsion module `N` is its own base
  -- change to `A_{f}`
  have h2 : IsBaseChange S ((LinearMap.id : N →ₗ[S] N).restrictScalars R) :=
    isBaseChange_restrictScalars_id_of_tensorProduct_mk_surjective <|
      tensorProduct_mk_surjective_of_primaryComponent_eq_top
        (CompletedAway.quotientMap_algebraMap_bijective_of_pow_le (n := 1) (pow_one J).le).2
        (h1.primaryComponent_map_eq_top hM)
  have h3 := h1.comp h2
  rwa [LinearMap.restrictScalars_id, LinearMap.restrictScalars_id, LinearMap.id_comp] at h3

/-- The canonical map `A_{f} ⊗_A M → Γ(D(f), i^* M~)` is bijective if `M` is `I`-power torsion. -/
theorem basicOpenComparison_bijective_of_primaryComponent_eq_top
    (hM : (IsAdicRing.ideal A).primaryComponent M = ⊤) :
    Function.Bijective (basicOpenComparison M f) :=
  (basicOpenComparison_bijective_iff M f).mpr
    (isBaseChange_toBasicOpenSections_of_primaryComponent_eq_top M f hM)

/-- A section of `M^Δ` over `D(f)` is zero if its images in the sections of `(M ⧸ Iⁿ M)^Δ` are. -/
private theorem eq_zero_of_forall_map [IsNoetherianRing A] [Module.Finite A M]
    (s : (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M))
    (hs : ∀ n : ℕ, (basicOpenSectionsFunctor A f).map ((pullbackTilde A).map
      (ModuleCat.ofHom (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M).mkQ)) s = 0) : s = 0 := by
  refine SheafOfModules.eq_zero_of_forall_germ_eq_zero s fun p hp ↦
    eq_zero_of_forall_stalkFunctor_map_eq_zero p M _ fun n ↦ ?_
  exact (germ_basicOpenSectionsFunctor_map _ f hp s).symm.trans
    ((congrArg (SheafOfModules.germ _ hp) (hs n)).trans (map_zero _))

/-- The comparison map for `M ⧸ Iⁿ M` is bijective: this module is killed by `Iⁿ`. -/
private theorem basicOpenComparison_bijective_quotient (n : ℕ) :
    Function.Bijective (basicOpenComparison
      (.of A (M ⧸ (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M))) f) :=
  basicOpenComparison_bijective_of_primaryComponent_eq_top _ f <|
    Ideal.primaryComponent_eq_top_of_le_annihilator _ <|
      (Module.isTorsionBySet_iff_subset_annihilator _ _).mp <|
        Module.isTorsionBySet_quotient_ideal_smul M _

/-- The sections of `M^Δ` over `D(f)` whose image in the sections of `(M ⧸ Iⁿ M)^Δ` is zero. -/
private noncomputable def reductionKer (n : ℕ) :
    Submodule (CompletedAway A f) ((basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)) :=
  LinearMap.ker ((basicOpenSectionsFunctor A f).map ((pullbackTilde A).map
    (ModuleCat.ofHom (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M).mkQ))).hom

/-- For submodules `N ≤ N'` of `M`, the reduction of a section of `i^* M~` modulo `N'` is the image
of its reduction modulo `N`. -/
private theorem map_mkQ_of_le {N N' : Submodule A M} (h : N ≤ N')
    (s : (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)) :
    (basicOpenSectionsFunctor A f).map ((pullbackTilde A).map (ModuleCat.ofHom N'.mkQ)) s =
      (basicOpenSectionsFunctor A f).map ((pullbackTilde A).map
        (ModuleCat.ofHom (Submodule.factor h) : ModuleCat.of A (M ⧸ N) ⟶ .of A (M ⧸ N')))
        ((basicOpenSectionsFunctor A f).map ((pullbackTilde A).map (ModuleCat.ofHom N.mkQ)) s) := by
  have h1 : (ModuleCat.ofHom N'.mkQ : M ⟶ .of A (M ⧸ N')) = ModuleCat.ofHom N.mkQ ≫
      (ModuleCat.ofHom (Submodule.factor h) : ModuleCat.of A (M ⧸ N) ⟶ .of A (M ⧸ N')) :=
    ModuleCat.hom_ext (Submodule.factor_comp_mk h).symm
  rw [h1, Functor.map_comp, Functor.map_comp]
  exact ConcreteCategory.comp_apply _ _ s

/-- The kernels of reduction modulo `Iⁿ` decrease with `n`. -/
private theorem reductionKer_succ_le (n : ℕ) : reductionKer M f (n + 1) ≤ reductionKer M f n :=
  fun s hs ↦ LinearMap.mem_ker.mpr <|
    (map_mkQ_of_le M f (Submodule.pow_smul_top_le _ M n.le_succ) s).trans
      ((congrArg _ (LinearMap.mem_ker.mp hs)).trans
        (map_zero ((basicOpenSectionsFunctor A f).map ((pullbackTilde A).map _)).hom))

/-- The comparison map pulls the kernel of reduction modulo `Iⁿ` back to `Iⁿ (A_{f} ⊗_A M)`. -/
private theorem basicOpenComparison_mem_reductionKer_iff (n : ℕ)
    (t : CompletedAway A f ⊗[A] M) : basicOpenComparison M f t ∈ reductionKer M f n ↔
      t ∈ (IsAdicRing.ideal A).map (algebraMap A (CompletedAway A f)) ^ n •
        (⊤ : Submodule (CompletedAway A f) (CompletedAway A f ⊗[A] M)) := by
  rw [← Ideal.map_pow]
  refine Iff.trans ?_ (Submodule.lTensor_mkQ_smul_top_eq_zero_iff _ t)
  refine Iff.trans (Eq.congr_left (basicOpenComparison_naturality f (ModuleCat.ofHom
    (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M).mkQ) t)) ?_
  exact map_eq_zero_iff _ (basicOpenComparison_bijective_quotient M f n).1

/-- The comparison map is surjective modulo the kernel of reduction modulo `Iⁿ`. -/
private theorem exists_sub_basicOpenComparison_mem (n : ℕ)
    (s : (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)) :
    ∃ t, s - basicOpenComparison M f t ∈ reductionKer M f n := by
  let π := ModuleCat.ofHom (IsAdicRing.ideal A ^ n • ⊤ : Submodule A M).mkQ
  obtain ⟨t', ht'⟩ := (basicOpenComparison_bijective_quotient M f n).2
    ((basicOpenSectionsFunctor A f).map ((pullbackTilde A).map π) s)
  obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective (CompletedAway A f)
    (Submodule.mkQ_surjective _) t'
  refine ⟨t, LinearMap.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr ?_))⟩
  exact ht'.symm.trans (basicOpenComparison_naturality f π t).symm

/-- The case of a finite module of `basicOpenComparison_bijective`. -/
private theorem basicOpenComparison_bijective_of_finite [IsNoetherianRing A] [Module.Finite A M] :
    Function.Bijective (basicOpenComparison M f) := by
  let S := CompletedAway A f
  let J := (IsAdicRing.ideal A).map (algebraMap A S)
  let c := basicOpenComparison M f
  have : IsAdicComplete J S := (CompletedAway.isAdic A f).isAdicComplete
  have : IsAdicComplete J (S ⊗[A] M) := .of_finite _ _
  -- `A_{f} ⊗_A M` is complete, and the kernels of reduction on the target are separated
  have hF : IsCompleteFiltration fun n ↦ J ^ n • (⊤ : Submodule S (S ⊗[A] M)) :=
    isCompleteFiltration_pow_smul_top J
  have hc := basicOpenComparison_mem_reductionKer_iff M f
  refine ⟨(injective_iff_map_eq_zero c).mpr fun t ht ↦ hF.eq_zero_of_forall_mem t fun n ↦
    (hc n t).mp (ht ▸ zero_mem _), fun s ↦ ?_⟩
  -- successive approximation, one power of `I` at a time
  have hs : s ∈ reductionKer M f 0 := by
    obtain ⟨t, ht⟩ := exists_sub_basicOpenComparison_mem M f 0 s
    exact sub_add_cancel s (c t) ▸ add_mem ht ((hc 0 t).mpr (by simp))
  obtain ⟨t, -, ht⟩ := hF.surjOn (G := reductionKer M f) (eq_zero_of_forall_map M f) c
    (fun n ↦ Submodule.map_le_iff_le_comap.mpr fun t ht ↦ (hc n t).mpr ht)
    (fun n s hs ↦ by
      obtain ⟨t, ht⟩ := exists_sub_basicOpenComparison_mem M f (n + 1) s
      exact ⟨t, (hc n t).mp
        (sub_sub_cancel s (c t) ▸ sub_mem hs (reductionKer_succ_le M f n ht)), ht⟩) hs
  exact ⟨t, ht⟩

/-- A section of `i^* M~` over `D(f)` comes from a finitely generated submodule `N` of `M`: its
image in the sections of `i^* (M ⧸ N)~` is zero. Near each point this holds since the stalk is
`𝒪_{Spf A, 𝔭} ⊗_A M`, and `D(f)` is quasi-compact. -/
private theorem exists_finite_submodule_map_mkQ_eq_zero
    (s : (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M)) :
    ∃ N : Submodule A M, Module.Finite A N ∧ (basicOpenSectionsFunctor A f).map
      ((pullbackTilde A).map (ModuleCat.ofHom N.mkQ)) s = 0 := by
  let σ (N : Submodule A M) := (basicOpenSectionsFunctor A f).map
    ((pullbackTilde A).map (ModuleCat.ofHom N.mkQ)) s
  let P (Z : Set (carrier A)) : Prop := ∃ N : Submodule A M, Module.Finite A N ∧
    ∀ q, ∀ hq : q ∈ basicOpen f, q ∈ Z →
      SheafOfModules.germ ((pullbackTilde A).obj (.of A (M ⧸ N))) hq (σ N) = 0
  -- the condition persists when `N` grows
  have hσ {N N' : Submodule A M} (h : N ≤ N') {q : carrier A} (hq : q ∈ basicOpen f)
      (hN : SheafOfModules.germ ((pullbackTilde A).obj (.of A (M ⧸ N))) hq (σ N) = 0) :
      SheafOfModules.germ ((pullbackTilde A).obj (.of A (M ⧸ N'))) hq (σ N') = 0 := by
    rw [show σ N' = _ from map_mkQ_of_le M f h s]
    exact (germ_basicOpenSectionsFunctor_map _ f hq (σ N)).trans
      ((congrArg _ hN).trans (map_zero ((Modules.stalkFunctor (ofSpf A) q).map _).hom))
  suffices P (basicOpen f) by
    obtain ⟨N, hN, h⟩ := this
    exact ⟨N, hN, SheafOfModules.eq_zero_of_forall_germ_eq_zero _ fun q hq ↦ h q hq hq⟩
  refine (isCompact_basicOpen (IsAdicRing.ideal_spec A).2.1 f).induction_on (p := P)
    ⟨⊥, inferInstance, fun _ _ h ↦ h.elim⟩
    (fun Z Z' h ⟨N, hN, hZ⟩ ↦ ⟨N, hN, fun q hq hqZ ↦ hZ q hq (h hqZ)⟩) ?_ fun p hp ↦ ?_
  · rintro Z Z' ⟨N, hN, hZ⟩ ⟨N', hN', hZ'⟩
    refine ⟨N ⊔ N', inferInstance, fun q hq hqZ ↦ hqZ.elim (fun h ↦ ?_) fun h ↦ ?_⟩
    · exact hσ le_sup_left hq (hZ q hq h)
    · exact hσ le_sup_right hq (hZ' q hq h)
  · obtain ⟨t, ht⟩ := (stalkEquiv p M).surjective
      (SheafOfModules.germ ((pullbackTilde A).obj M) hp s)
    obtain ⟨N, _, hN⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {t}
      (Set.finite_singleton t)
    obtain ⟨t', rfl⟩ := hN rfl
    have h0 : N.mkQ.lTensor _ (N.subtype.lTensor ((ofSpf A).presheaf.stalk p) t') = 0 :=
      LinearMap.mem_ker.mp ((lTensor_mkQ _ N).ge ⟨t', rfl⟩)
    have hz : SheafOfModules.germ ((pullbackTilde A).obj (.of A (M ⧸ N))) hp (σ N) = 0 :=
      (germ_basicOpenSectionsFunctor_map _ f hp s).trans ((congrArg _ ht.symm).trans
        ((stalkEquiv_naturality p (ModuleCat.ofHom N.mkQ) _).trans
          ((congrArg (stalkEquiv p _) h0).trans (map_zero _))))
    obtain ⟨(W : Opens (ofSpf A).toTopCat), hW, hpW, hres⟩ :=
      SheafOfModules.exists_res_eq_zero_of_germ_eq_zero hz
    refine ⟨(W : Set (ofSpf A).toTopCat), mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hpW),
      N, ‹_›, fun q _ hqW ↦ ?_⟩
    exact (SheafOfModules.germ_res _ hW hqW (σ N)).symm.trans ((congrArg _ hres).trans (map_zero _))

/-- For a module `M` over a noetherian adic ring `A`, the canonical map
`A_{f} ⊗_A M → Γ(D(f), i^* M~)` is bijective. -/
theorem basicOpenComparison_bijective [IsNoetherianRing A] :
    Function.Bijective (basicOpenComparison M f) := by
  let F := pullbackTilde A ⋙ basicOpenSectionsFunctor A f
  have : PreservesFiniteLimits F := comp_preservesFiniteLimits _ _
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_, fun s ↦ ?_⟩
  · -- `t` comes from a finite submodule `N`, and `Γ(D(f), i^* N~) → Γ(D(f), i^* M~)` is injective
    obtain ⟨N, _, hN⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {t}
      (Set.finite_singleton t)
    obtain ⟨t', rfl⟩ := hN rfl
    let j : ModuleCat.of A N ⟶ M := ModuleCat.ofHom N.subtype
    have : Mono j := ModuleCat.mono_as_hom'_subtype N
    have h1 : F.map j (basicOpenComparison (.of A N) f t') = 0 :=
      (basicOpenComparison_naturality f j t').trans ht
    have h2 := (map_eq_zero_iff _
      ((ModuleCat.mono_iff_injective (F.map j)).mp inferInstance)).mp h1
    rw [(map_eq_zero_iff _ (basicOpenComparison_bijective_of_finite (.of A N) f).1).mp h2, map_zero]
  · -- `s` comes from a finite submodule `N`, by left exactness
    obtain ⟨N, _, hN⟩ := exists_finite_submodule_map_mkQ_eq_zero M f s
    have hS := N.shortExact_quotientShortComplex
    obtain ⟨s', rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance) s hN
    obtain ⟨t', rfl⟩ := (basicOpenComparison_bijective_of_finite (.of A N) f).2 s'
    exact ⟨N.subtype.lTensor _ t',
      (basicOpenComparison_naturality f N.quotientShortComplex.f t').symm⟩

/-- For a module `M` over a noetherian adic ring `A`, the canonical map `M → Γ(D(f), i^* M~)`
exhibits the sections over `D(f)` as the base change of `M` along `A → A_{f}`. -/
theorem isBaseChange_toBasicOpenSections [IsNoetherianRing A] :
    IsBaseChange (CompletedAway A f) (toBasicOpenSections M f) :=
  (basicOpenComparison_bijective_iff M f).mp (basicOpenComparison_bijective M f)

/-- **The sections of `M^Δ` over a basic open.** For a module `M` over a noetherian adic ring `A`
and `f ∈ A`, the sections of `i^* M~` over `D(f)` are `A_{f} ⊗_A M` (EGA I, Ch. I, 10.10.2, for `M`
finite). -/
noncomputable def basicOpenSectionsEquiv [IsNoetherianRing A] :
    CompletedAway A f ⊗[A] M ≃ₗ[CompletedAway A f]
      (basicOpenSectionsFunctor A f).obj ((pullbackTilde A).obj M) :=
  .ofBijective (basicOpenComparison M f) (basicOpenComparison_bijective M f)

/-- The isomorphism `A_{f} ⊗_A M ≃ Γ(D(f), i^* M~)` is the canonical map `basicOpenComparison`. -/
@[simp]
theorem basicOpenSectionsEquiv_apply [IsNoetherianRing A]
    (t : CompletedAway A f ⊗[A] M) :
    basicOpenSectionsEquiv M f t = basicOpenComparison M f t :=
  (rfl)

/-- The inverse of `A_{f} ⊗_A M ≃ Γ(D(f), i^* M~)` cancels the canonical map
`basicOpenComparison`. -/
@[simp]
theorem basicOpenSectionsEquiv_symm_basicOpenComparison [IsNoetherianRing A]
    (t : CompletedAway A f ⊗[A] M) :
    (basicOpenSectionsEquiv M f).symm (basicOpenComparison M f t) = t :=
  (basicOpenSectionsEquiv M f).symm_apply_apply t

/-- The inverse of `A_{f} ⊗_A M ≃ Γ(D(f), i^* M~)` sends the section given by `m` to `1 ⊗ m`. -/
@[simp]
theorem basicOpenSectionsEquiv_symm_toBasicOpenSections [IsNoetherianRing A] (m : M) :
    (basicOpenSectionsEquiv M f).symm (toBasicOpenSections M f m) = 1 ⊗ₜ m :=
  (LinearEquiv.symm_apply_eq _).mpr ((basicOpenComparison_tmul M f 1 m).trans (one_smul _ _)).symm

/-- For a module `M` over a noetherian adic ring `A`, the canonical map `M → Γ(Spf A, i^* M~)` is
bijective. -/
theorem toGlobalSections_bijective [IsNoetherianRing A] :
    Function.Bijective (toGlobalSections M) := by
  -- `Spf A` is the basic open `D(1)`
  have h1 : (⊤ : Opens (carrier A)) ≤ basicOpen (1 : A) := basicOpen_one.ge
  have hA := CompletedAway.algebraMap_bijective_of_isUnit (isUnit_one (M := A))
  have hM : Function.Bijective (TensorProduct.mk A (CompletedAway A 1) M 1) :=
    mk_one_bijective_of_ker_le_annihilator hA.2
      (((RingHom.injective_iff_ker_eq_bot _).mp hA.1).trans_le bot_le)
  have h : basicOpenComparison M 1 ∘ TensorProduct.mk A (CompletedAway A 1) M 1 =
      toBasicOpenSections M 1 :=
    funext fun m ↦ (basicOpenComparison_tmul M 1 1 m).trans (one_smul _ _)
  have h2 := (basicOpenComparison_bijective M 1).comp hM
  rw [h, show ⇑(toBasicOpenSections M 1) = _ from funext (toBasicOpenSections_apply M 1)] at h2
  exact ((SheafOfModules.res_bijective ((pullbackTilde A).obj M) (U := basicOpen (1 : A)) (V := ⊤)
    le_top h1).of_comp_iff' _).mp h2

/-- **The global sections of `M^Δ`.** For a module `M` over a noetherian adic ring `A`, the global
sections of `i^* M~` are `M` (EGA I, Ch. I, 10.10.2, for `M` finite). -/
noncomputable def globalSectionsEquiv [IsNoetherianRing A] :
    M ≃ₗ[A] (ModuleCat.restrictScalars (topSectionsIso A).inv.hom).obj
      ((Modules.sectionsFunctor (ofSpf A) ⊤).obj ((pullbackTilde A).obj M)) :=
  .ofBijective (toGlobalSections M).hom (toGlobalSections_bijective M)

/-- The isomorphism `M ≃ Γ(Spf A, i^* M~)` is the canonical map `toGlobalSections`. -/
@[simp]
theorem globalSectionsEquiv_apply [IsNoetherianRing A] (m : M) :
    globalSectionsEquiv M m = toGlobalSections M m :=
  (rfl)

/-- The inverse of `M ≃ Γ(Spf A, i^* M~)` sends the global section given by `m` to `m`. -/
@[simp]
theorem globalSectionsEquiv_symm_toGlobalSections [IsNoetherianRing A] (m : M) :
    (globalSectionsEquiv M).symm (toGlobalSections M m) = m :=
  (globalSectionsEquiv M).symm_apply_apply m

/-- Two morphisms out of `i^* M~` are equal if they agree on the global sections given by the
elements of `M`. The ring `A` need not be noetherian. -/
theorem hom_ext {M : ModuleCat.{u} A} {F : (ofSpf A).Modules} {φ ψ : (pullbackTilde A).obj M ⟶ F}
    (h : ∀ m : M, (Modules.sectionsFunctor (ofSpf A) ⊤).map φ (toGlobalSections M m) =
      (Modules.sectionsFunctor (ofSpf A) ⊤).map ψ (toGlobalSections M m)) : φ = ψ := by
  let adj := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (ofSpfToSpec A))
  let G := (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.obj (tilde (R := .of A) M)
  -- The adjoint `M~ ⟶ i_* F` of `χ` sends the section of `M~` given by `m` to the value of `χ` on
  -- the section of `i^* M~` given by `m`. By definition, `i^* M~` is the inverse image of `G`, and
  -- sections of `i_* F` over `⊤` are sections of `F` over `⊤`.
  have key (χ : (pullbackTilde A).obj M ⟶ F) (m : M) :
      (adj.homEquiv G F χ).val.app (op ⊤) (tilde.toOpen (R := .of A) M ⊤ m) =
        (Modules.sectionsFunctor (ofSpf A) ⊤).map χ (toGlobalSections M m) := by
    refine (congrArg (fun k ↦ k.val.app (op ⊤) (tilde.toOpen (R := .of A) M ⊤ m))
      (adj.homEquiv_unit G F χ)).trans ?_
    rw [toGlobalSections_apply, unitApp_apply]
    exact (SheafOfModules.openSectionsFunctor_map_apply (U := ⊤) χ _).symm
  exact (adj.homEquiv G F).injective <| AlgebraicGeometry.tilde_hom_ext (R := .of A) fun m ↦
    (key φ m).trans ((h m).trans (key ψ m).symm)

/-- The linear map `M → N` given by the effect of a morphism `i^* M~ ⟶ i^* N~` on global
sections. -/
private noncomputable def preimage [IsNoetherianRing A] {M N : ModuleCat.{u} A}
    (φ : (pullbackTilde A).obj M ⟶ (pullbackTilde A).obj N) : M ⟶ N :=
  toGlobalSections M ≫ (ModuleCat.restrictScalars (topSectionsIso A).inv.hom).map
    ((Modules.sectionsFunctor (ofSpf A) ⊤).map φ) ≫ (globalSectionsEquiv N).symm.toModuleIso.hom

private theorem toGlobalSections_preimage [IsNoetherianRing A] {M N : ModuleCat.{u} A}
    (φ : (pullbackTilde A).obj M ⟶ (pullbackTilde A).obj N) (m : M) :
    toGlobalSections N (preimage φ m) =
      (Modules.sectionsFunctor (ofSpf A) ⊤).map φ (toGlobalSections M m) := by
  rw [← globalSectionsEquiv_apply]
  -- by definition, `preimage φ m` is the image under `(globalSectionsEquiv N).symm` of the
  -- right-hand side, because composition and restriction of scalars do not change values
  exact (globalSectionsEquiv N).apply_symm_apply _

variable (A) in
/-- **The functor `M ↦ i^* M~` is fully faithful** for a noetherian adic ring `A`: a morphism
`i^* M~ ⟶ i^* N~` is determined by its effect on global sections, which is an arbitrary linear map
`M → N` (compare EGA I, Ch. I, 10.10.2, for `M` and `N` finite). -/
noncomputable def fullyFaithful [IsNoetherianRing A] : (pullbackTilde A).FullyFaithful where
  preimage := preimage
  map_preimage φ := hom_ext fun m ↦ by
    rw [sectionsFunctor_map_toGlobalSections, toGlobalSections_preimage]
  preimage_map {M N} g := by
    ext m
    apply (toGlobalSections_bijective N).1
    rw [toGlobalSections_preimage, sectionsFunctor_map_toGlobalSections]

/-- The linear map `M → N` underlying a morphism `φ : i^* M~ ⟶ i^* N~` is the effect of `φ` on
global sections. -/
@[simp]
theorem toGlobalSections_fullyFaithful_preimage [IsNoetherianRing A] {M N : ModuleCat.{u} A}
    (φ : (pullbackTilde A).obj M ⟶ (pullbackTilde A).obj N) (m : M) :
    toGlobalSections N ((fullyFaithful A).preimage φ m) =
      (Modules.sectionsFunctor (ofSpf A) ⊤).map φ (toGlobalSections M m) := by
  rw [← sectionsFunctor_map_toGlobalSections, (fullyFaithful A).map_preimage]

instance [IsNoetherianRing A] : (pullbackTilde A).Full := (fullyFaithful A).full

instance [IsNoetherianRing A] : (pullbackTilde A).Faithful := (fullyFaithful A).faithful

/-- For a module `M` over a noetherian adic ring `A`, the `𝒪`-module `i^* M~` on `Spf A` is zero if
and only if `M` is. -/
theorem isZero_obj_iff [IsNoetherianRing A] :
    IsZero ((pullbackTilde A).obj M) ↔ Subsingleton M :=
  ((pullbackTilde A).isZero_obj_iff M).trans ModuleCat.isZero_iff_subsingleton

end pullbackTilde

/-- For `A` noetherian, `M ↦ M^Δ` is full as a functor into all `𝒪`-modules on `Spf A`. -/
instance [IsNoetherianRing A] : (completedTilde A ⋙ Coh.ι (ofSpf A)).Full := by
  rw [completedTilde_comp_ι]
  infer_instance

/-- For `A` noetherian, `M ↦ M^Δ` is faithful as a functor into all `𝒪`-modules on `Spf A`. -/
instance [IsNoetherianRing A] : (completedTilde A ⋙ Coh.ι (ofSpf A)).Faithful := by
  rw [completedTilde_comp_ι]
  infer_instance

/-- For `A` noetherian, the functor `M ↦ M^Δ` from finite `A`-modules to coherent modules on `Spf A`
is full. -/
instance [IsNoetherianRing A] : (completedTilde A).Full :=
  .of_comp_faithful _ (Coh.ι (ofSpf A))

/-- For `A` noetherian, the functor `M ↦ M^Δ` from finite `A`-modules to coherent modules on `Spf A`
is faithful. -/
instance [IsNoetherianRing A] : (completedTilde A).Faithful :=
  .of_comp _ (Coh.ι (ofSpf A))

/-- Over a noetherian adic ring `A`, the coherent module `M^Δ` is zero if and only if the finite
module `M` is. -/
theorem isZero_completedTilde_obj_iff [IsNoetherianRing A] (M : FGModuleCat.{u} A) :
    IsZero ((completedTilde A).obj M) ↔ Subsingleton M := by
  rw [← (Coh.ι (ofSpf A)).isZero_obj_iff, ObjectProperty.ι_obj, completedTilde_obj_obj]
  exact pullbackTilde.isZero_obj_iff M.obj

end TauCeti.FormalScheme.Spf
