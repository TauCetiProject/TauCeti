/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Bundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Base change of classified quotients

Let `R` be a commutative ring, `M` an `R`-module and `k` a natural number, and write
`G(k, M) = Module.Grassmannian.scheme R M k` for the Grassmannian scheme over `Spec R`. For a
scheme `Y` over `Spec R` with structure morphism `π` and a morphism `f : Y ⟶ G(k, M)` over
`Spec R`, `Module.Grassmannian.classifiedQuotient f hf` is the finite locally free quotient `Q_f`
of `π^* M~` classified by `f`. This file proves that the formation of `Q_f` commutes with
arbitrary base change: for a morphism of schemes `g : Y' ⟶ Y`, the quotient of `(g ≫ π)^* M~`
classified by `g ≫ f` is the pullback `g^* Q_f`, compatibly with the projections from
`(g ≫ π)^* M~ ≅ g^* π^* M~`. Taking `f` to be the identity of `G(k, M)`, the quotient classified
by any `f` is the pullback along `f` of the universal quotient.

Over affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the point of the Grassmannian classified by
the restriction of `g ≫ f` to `V` is the base change of the point classified by the restriction
of `f` to `U` (`Module.Grassmannian.sectionsPoint_comp`), and the sections of `g^* Q_f` over `V`
are the base change of the sections of `Q_f` over `U`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`). By right exactness of the tensor
product, the kernel of `(g ≫ π)^* M~ ⟶ g^* Q_f` over `V` is therefore the classified kernel of
`g ≫ f` (`Module.Grassmannian.ker_pullbackClassifiedQuotientπ`), and the induced morphism
`Q_{g ≫ f} ⟶ g^* Q_f` is bijective on the sections over such `V`, which cover `Y'`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.appLEₐ`: the pullback of functions `Γ(Y, U) → Γ(Y', V)` along a
  morphism over `Spec R`, as a map of `R`-algebras.
* `Module.Grassmannian.pullbackClassifiedQuotientπ g hπ f hf`: the pullback along `g` of the
  projection `π^* M~ ⟶ Q_f`, as a morphism `π'^* M~ ⟶ g^* Q_f` for `π' = g ≫ π`.
* `Module.Grassmannian.classifiedQuotientPullbackIso g hπ f hf hf' h`: for `g ≫ f = f'`, the
  isomorphism `Q_{f'} ≅ g^* Q_f`.
* `Module.Grassmannian.classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf`: the
  isomorphism of `Q_f` with the pullback along `f` of the universal quotient.

## Main results

* `Module.Grassmannian.sectionsPoint_comp`: naturality of the classified points along `g`.
* `Module.Grassmannian.ker_pullbackClassifiedQuotientπ`: over affine opens `V ≤ g⁻¹ U`, the kernel
  of the pulled-back projection is the point classified by the restriction of `g ≫ f`.
* `Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`: the isomorphism
  carries the classified projection of `g ≫ f` to the pullback of the classified projection of
  `f`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)}
  {π' : Y ⟶ Spec (.of R)} (g : Y ⟶ X)

/-- For `g : Y ⟶ X` over `Spec R`, the pullback of functions `g.appLE U V h : Γ(X, U) → Γ(Y, V)`
as a map of the `R`-algebras induced by the structure morphisms. -/
def appLEₐ (hπ : g ≫ π = π') {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    Γ(X, U) →ₐ[R] Γ(Y, V) :=
  letI := π.sectionsAlgebra U
  letI := π'.sectionsAlgebra V
  { toRingHom := (g.appLE U V h).hom
    commutes' r := by
      subst hπ
      change (g.appLE U V h).hom (algebraMap R Γ(X, U) r) = algebraMap R Γ(Y, V) r
      rw [algebraMap_sections, algebraMap_sections]
      exact congr(($(Scheme.Hom.appLE_comp_appLE g π ⊤ U V (fun _ _ ↦ trivial) h)).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r)) }

/-- The ring homomorphism underlying `appLEₐ` is `appLE`. -/
theorem appLEₐ_toRingHom (hπ : g ≫ π = π') {U : X.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    (Scheme.Hom.appLEₐ g hπ h).toRingHom = (g.appLE U V h).hom :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- For a morphism of schemes `g : Y ⟶ X`, sections of an `𝒪_Y`-module over `W` agree if their
restrictions agree on every affine open `V ≤ W` contained in the inverse image of an affine open of
`X`. -/
theorem sections_ext_of_le_preimage {X Y : Scheme.{u}} (g : Y ⟶ X) {N : Y.Modules} {W : Y.Opens}
    {s t : Γ(N, W)}
    (hst : ∀ (V : Y.Opens), IsAffineOpen V → ∀ (U : X.Opens), IsAffineOpen U → V ≤ g ⁻¹ᵁ U →
      ∀ hVW : V ≤ W, N.presheaf.map (homOfLE hVW).op s = N.presheaf.map (homOfLE hVW).op t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    (fun V : {V : Y.Opens //
      IsAffineOpen V ∧ (∃ U : X.Opens, IsAffineOpen U ∧ V ≤ g ⁻¹ᵁ U) ∧ V ≤ W} ↦ V.val) W
    (fun V ↦ homOfLE V.property.2.2)
    (fun x hx ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open
          (TopologicalSpace.Opens.mem_inf.2 ⟨hx, hxU⟩) (W ⊓ g ⁻¹ᵁ U).is_open'
      exact TopologicalSpace.Opens.mem_iSup.2
        ⟨⟨V, hV, ⟨U, hU, hVW.trans inf_le_right⟩, hVW.trans inf_le_left⟩, hxV⟩)
    s t fun ⟨V, hV, ⟨U, hU, hVU⟩, hVW⟩ ↦ hst V hV U hU hVU hVW

end AlgebraicGeometry.Scheme.Modules

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}
  {Y Y' : Scheme.{u}} {π : Y ⟶ Spec R} {π' : Y' ⟶ Spec R} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
  (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π) {f' : Y' ⟶ scheme R M k}
  (hf' : f' ≫ toSpec R M k = π')

/-- **Naturality of the classified points along a morphism of schemes.** For `g : Y' ⟶ Y` and
affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the point classified by the restriction of
`g ≫ f` to `V` is the base change of the point classified by the restriction of `f` to `U`. -/
theorem sectionsPoint_comp (h : g ≫ f = f') {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    sectionsPoint f' hf' hV = map (Scheme.Hom.appLEₐ g hπ hVU) (sectionsPoint f hf hU) := by
  subst hπ h
  let := π.sectionsAlgebra U
  let := (g ≫ π).sectionsAlgebra V
  refine toSchemeHom_injective ?_
  rw [toSchemeHom_map, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom,
    CommRingCat.ofHom_hom]
  exact toSchemeHom_sectionsPoint_comp f hf g hU hV hVU

/-- The pullback along `g` of the projection onto the quotient classified by `f`, as a quotient
of `π'^* M~` for `π' = g ≫ π`. -/
def pullbackClassifiedQuotientπ :
    (Scheme.Modules.pullback π').obj (tilde M) ⟶
      (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  (Scheme.Modules.pullbackCongr hπ.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp g π).inv.app _ ≫
    (Scheme.Modules.pullback g).map (classifiedQuotientπ f hf)

instance : Epi (pullbackClassifiedQuotientπ g hπ f hf) := by
  rw [pullbackClassifiedQuotientπ]
  have : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  infer_instance

/-- The pulled-back projection sends the pullback of a global section `m` of `M~` to the
pullback along `g` of the image of `m` in the classified quotient. -/
theorem pullbackClassifiedQuotientπ_app_pullbackTildeSections {U : Y.Opens} {V : Y'.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (m : M) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSections M V m) =
      g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU
        ((classifiedQuotientπ f hf).app U (π.pullbackTildeSections M U m)) := by
  subst hπ
  rw [pullbackClassifiedQuotientπ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackTildeSections_apply, Scheme.Hom.pullbackTildeSections_apply]
  have h1 := Scheme.Hom.pullbackSectionsLE_congr (g ≫ π) (tilde M) ⊤ V le_top
    (rfl : g ≫ π = g ≫ π) (tildeToTop M m)
  rw [h1, Scheme.Hom.pullbackSectionsLE_comp π (tilde M) ⊤ g U le_top hVU,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- **The kernel of the pulled-back projection over an affine open.** For affine opens `U` of `Y`
and `V ≤ g⁻¹ U` of `Y'`, the kernel of the pulled-back projection on the sections over `V`, read
on `Γ(Y', V) ⊗[R] M`, is the point classified by the restriction of `g ≫ f` to `V`. -/
theorem ker_pullbackClassifiedQuotientπ (h : g ≫ f = f') {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := π'.sectionsAlgebra V
    LinearMap.ker
        (((Scheme.Modules.sectionsFunctor V).map (pullbackClassifiedQuotientπ g hπ f hf)).hom ∘ₗ
          (π'.pullbackTildeSectionsEquiv M hV).toLinearMap) =
      (sectionsPoint f' hf' hV).toSubmodule := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  algebraize [(Scheme.Hom.appLEₐ g hπ hVU).toRingHom]
  have hφ : IsScalarTower.toAlgHom R Γ(Y, U) Γ(Y', V) = Scheme.Hom.appLEₐ g hπ hVU :=
    AlgHom.ext fun _ ↦ rfl
  rw [sectionsPoint_comp g hπ f hf hf' h hU hV hVU, ← hφ, map_toAlgHom_toSubmodule]
  -- `Γ(g^* Q, V)` is the base change of `Γ(Q, U)` along `Γ(Y, U) → Γ(Y', V)`
  let P := (Scheme.Modules.pullback g).obj (classifiedQuotient f hf)
  let : Module Γ(Y, U) Γ(P, V) := Module.compHom _ (algebraMap Γ(Y, U) Γ(Y', V))
  have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ(P, V) := IsScalarTower.of_compHom _ _ _
  let ψ : Γ(classifiedQuotient f hf, U) →ₗ[Γ(Y, U)] Γ(P, V) :=
    { toFun := g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU
      map_add' := map_add _
      map_smul' := fun r s ↦
        (g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU).map_smulₛₗ r s }
  have hψ : IsBaseChange Γ(Y', V) ψ :=
    g.isBaseChange_pullbackSectionsLE (classifiedQuotient f hf) hU hV hVU (fun _ ↦ rfl) ψ
      (fun _ ↦ rfl)
  let e := (LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _
    (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩).symm).trans hψ.equiv
  have hQ (m : M) : (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩).symm
      (Submodule.Quotient.mk (1 ⊗ₜ m)) =
        (classifiedQuotientπ f hf).app U (π.pullbackTildeSections M U m) := by
    rw [LinearEquiv.symm_apply_eq]
    have := sectionsClassifiedQuotientEquiv_π_app f hf ⟨U, hU⟩ (1 ⊗ₜ m)
    exact this.symm.trans (congrArg (fun x ↦ (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩)
      ((classifiedQuotientπ f hf).app U x))
        ((Scheme.Hom.pullbackTildeSectionsEquiv_tmul π M hU 1 m).trans (one_smul _ _)))
  have key (x : Γ(Y', V) ⊗[R] M) :
      (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) =
        e (baseChangeMkQ Γ(Y', V) (sectionsPoint f hf hU).toSubmodule x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul b m =>
      rw [Scheme.Hom.pullbackTildeSectionsEquiv_tmul, Scheme.Modules.Hom.app_smul,
        baseChangeMkQ_tmul]
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, hQ,
        IsBaseChange.equiv_tmul]
      rw [pullbackClassifiedQuotientπ_app_pullbackTildeSections g hπ f hf hVU]
      rfl
  ext x
  change (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) = 0 ↔
    baseChangeMkQ Γ(Y', V) (sectionsPoint f hf hU).toSubmodule x = 0
  rw [key, LinearEquiv.map_eq_zero_iff]

/-- Over affine opens `U` of `Y` and `V ≤ g⁻¹ U` of `Y'`, the pulled-back projection kills a section
of `π'^* M~` exactly when it lies in the classified kernel of `g ≫ f`. -/
theorem pullbackClassifiedQuotientπ_app_eq_zero_iff (h : g ≫ f = f') {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pullback π').obj (tilde M), V)) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V s = 0 ↔
      s ∈ classifiedSectionsKernel f' hf' ⟨V, hV⟩ := by
  let := π'.sectionsAlgebra V
  obtain ⟨x, rfl⟩ := (π'.pullbackTildeSectionsEquiv M hV).surjective s
  have h₁ : (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) =
      0 ↔ x ∈ (sectionsPoint f' hf' hV).toSubmodule :=
    SetLike.ext_iff.1 (ker_pullbackClassifiedQuotientπ g hπ f hf hf' h hU hV hVU) x
  rw [h₁, ← classifiedSectionsKernel_map_symm f' hf' ⟨V, hV⟩]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨_, hx, LinearEquiv.symm_apply_apply _ x⟩⟩
  rwa [← hyx, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- **The pulled-back projection kills the classified kernel of `g ≫ f`.** -/
theorem classifiedKernelι_pullbackClassifiedQuotientπ (h : g ≫ f = f') :
    classifiedKernelι f' hf' ≫ pullbackClassifiedQuotientπ g hπ f hf = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_)
  refine Scheme.Modules.sections_ext_of_le_preimage g fun V hV U hU hVU hVW ↦ ?_
  -- over such a `V`, the sections of the classified kernel are killed
  have hzero (t : Γ(classifiedKernel f' hf', V)) :
      (pullbackClassifiedQuotientπ g hπ f hf).app V ((classifiedKernelι f' hf').app V t) = 0 := by
    refine (pullbackClassifiedQuotientπ_app_eq_zero_iff g hπ f hf hf' h hU hV hVU _).2 ?_
    rw [← range_sectionsFunctor_map_classifiedKernelι]
    exact ⟨t, rfl⟩
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.zero_app]
  rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply, hzero]
  simp

/-- The morphism from the quotient classified by `g ≫ f` to the pullback along `g` of the quotient
classified by `f`, induced by the pulled-back projection. -/
def classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotient f' hf' ⟶ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  classifiedQuotientDesc f' hf' (pullbackClassifiedQuotientπ g hπ f hf)
    (classifiedKernelι_pullbackClassifiedQuotientπ g hπ f hf hf' h)

@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ classifiedQuotientPullbackHom g hπ f hf hf' h =
      pullbackClassifiedQuotientπ g hπ f hf :=
  classifiedQuotientπ_classifiedQuotientDesc _ _ _ _

instance isIso_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    IsIso (classifiedQuotientPullbackHom g hπ f hf hf' h) := by
  let ι := {p : Y.affineOpens × Y'.affineOpens // (p.2 : Y'.Opens) ≤ g ⁻¹ᵁ p.1}
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ (U := fun i : ι ↦ i.val.2.val)
    (fun i ↦ i.val.2.property) ?_ fun ⟨⟨U, V⟩, hVU⟩ ↦ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      Y'.isBasis_affineOpens.exists_subset_of_mem_open hxU (g ⁻¹ᵁ U).is_open'
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨⟨U, hU⟩, ⟨V, hV⟩⟩, hVU⟩, hxV⟩
  have hcomp := congr($(classifiedQuotientπ_classifiedQuotientPullbackHom g hπ f hf hf' h).app V)
  rw [Scheme.Modules.Hom.comp_app] at hcomp
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun b ↦ ?_⟩
  · -- `a` is the image of a section of `π'^* M~`, which the pulled-back projection kills
    obtain ⟨s, rfl⟩ := (classifiedQuotientπ f' hf').app_surjective_of_epi_of_isAffineOpen V
      V.property a
    have hs : (pullbackClassifiedQuotientπ g hπ f hf).app V s = 0 := by
      rw [← hcomp, ConcreteCategory.comp_apply, ha]
    obtain ⟨c, hc⟩ := (range_sectionsFunctor_map_classifiedKernelι f' hf' V).ge
      ((pullbackClassifiedQuotientπ_app_eq_zero_iff g hπ f hf hf' h U.property V.property hVU
        s).1 hs)
    have hc' : (classifiedKernelι f' hf').app V c = s := hc
    rw [← hc']
    exact classifiedQuotientπ_app_classifiedKernelι_app f' hf' V c
  · obtain ⟨s, rfl⟩ :=
      (pullbackClassifiedQuotientπ g hπ f hf).app_surjective_of_epi_of_isAffineOpen V V.property b
    exact ⟨_, congr($hcomp s)⟩

/-- **Base change of classified quotients.** For a morphism `g : Y' ⟶ Y` and `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient of `π'^* M~` classified by `g ≫ f` is the pullback along `g` of the
quotient classified by `f`, compatibly with the projections
(`Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`). -/
def classifiedQuotientPullbackIso (h : g ≫ f = f') :
    classifiedQuotient f' hf' ≅ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  asIso (classifiedQuotientPullbackHom g hπ f hf hf' h)

/-- Under the base change isomorphism, the classified projection of `g ≫ f` is the pullback of the
classified projection of `f`. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackIso_hom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ (classifiedQuotientPullbackIso g hπ f hf hf' h).hom =
      pullbackClassifiedQuotientπ g hπ f hf :=
  classifiedQuotientπ_classifiedQuotientPullbackHom g hπ f hf hf' h

/-- **The classified quotient is the pullback of the universal quotient.** For `f : Y ⟶ G(k, M)`
over `Spec R`, the quotient classified by `f` is the pullback along `f` of the universal quotient
of `G(k, M)`. -/
def classifiedQuotientIsoPullbackSchemeUniversalQuotient :
    classifiedQuotient f hf ≅ (Scheme.Modules.pullback f).obj (schemeUniversalQuotient R M k) :=
  classifiedQuotientPullbackIso f hf (𝟙 _) (Category.id_comp _) hf (Category.comp_id f)

end Module.Grassmannian
