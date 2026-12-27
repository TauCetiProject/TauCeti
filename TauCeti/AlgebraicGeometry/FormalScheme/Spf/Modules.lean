/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Modules
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Stalk

/-!
# Sections of modules over the basic opens of a formal spectrum

Let `A` be an adic ring. The ring of functions on the basic open `D(f)` of `Spf A` is the completed
localisation `A_{f}`. This file regards the sections over `D(f)` of an `𝒪`-module on `Spf A` as a
module over `A_{f}`, and so over `A`, naturally in the module and compatibly with restriction.

## Main definitions

* `TauCeti.FormalScheme.Spf.basicOpenSectionsFunctor A f`: the sections over `D(f)`, as a functor
  to modules over `A_{f}`. It is additive and left exact.
* `TauCeti.FormalScheme.Spf.stalkAlgebraOfSpf`: the `A`-algebra structure of the stalks of `Spf A`.
* `TauCeti.FormalScheme.Spf.basicOpenRes`: the restriction maps, semilinear along `A_{f} → A_{g}`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.1 and 10.10.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme.Spf

open AdicRing

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The `A`-algebra structure `TauCeti.FormalScheme.Spf.stalkAlgebra` of the stalks of `Spf A`, for
`Spf A` as a formal scheme. Instance search does not unfold `ofSpf A` to `Spf A`. -/
noncomputable instance stalkAlgebraOfSpf (p : carrier A) : Algebra A ((ofSpf A).presheaf.stalk p) :=
  stalkAlgebra p

variable {A} in
/-- The structure map `A → 𝒪_{Spf A, 𝔭}` factors through the canonical map
`A_𝔭 → 𝒪_{Spf A, 𝔭}`. This is `TauCeti.FormalScheme.Spf.algebraMap_stalk` for `Spf A` as a formal
scheme. -/
@[simp]
theorem algebraMap_stalk_ofSpf (p : carrier A) (a : A) :
    algebraMap A ((ofSpf A).presheaf.stalk p) a = localizationToStalk p (algebraMap A _ a) :=
  algebraMap_stalk p a

variable {A} in
/-- The structure homomorphism of the stalk of `Spf A` factors through the localization at
the open prime `𝔭`. -/
theorem algebraMap_stalk_ofSpf_eq_comp (p : carrier A) :
    algebraMap A ((ofSpf A).presheaf.stalk p) =
      (localizationToStalk p).comp (algebraMap A _) :=
  RingHom.ext (algebraMap_stalk_ofSpf p)

variable {A} in
/-- Each stalk of the structure sheaf of a noetherian formal spectrum is flat over `A`. -/
theorem flat_stalk_ofSpf [IsNoetherianRing A] (p : carrier A) :
    Module.Flat A ((ofSpf A).presheaf.stalk p) := by
  rw [← RingHom.flat_algebraMap_iff, algebraMap_stalk_ofSpf_eq_comp]
  exact (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (p : PrimeSpectrum A).asIdeal.primeCompl)).comp
    (flat_localizationToStalk p)

/-- The sections over the basic open `D(f)` of `Spf A`, as a functor from `𝒪`-modules to modules
over the completed localisation `A_{f}`, which is the ring of functions on `D(f)`
(`TauCeti.FormalScheme.Spf.basicOpenSectionsIso`). -/
@[expose] noncomputable def basicOpenSectionsFunctor (f : A) :
    (ofSpf A).Modules ⥤ ModuleCat.{u} (CompletedAway A f) :=
  Modules.sectionsFunctor (ofSpf A) (basicOpen f) ⋙ ModuleCat.restrictScalars
    (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv.hom

variable {A}

/-! The underlying abelian group of `(basicOpenSectionsFunctor A f).obj F` is that of the sections
of `F` over `D(f)`, by definition of restriction of scalars. In the statements below,
`show ... from s` regards a section `s` as an element of the former, so that `A_{f}` acts on it. -/

/-- An element `r` of `A_{f}` acts on the sections over `D(f)` as the function `r'` on `D(f)` which
corresponds to it. -/
theorem basicOpenSectionsFunctor_smul (F : (ofSpf A).Modules) {f : A} {r : CompletedAway A f}
    {r' : (ofSpf A).presheaf.obj (op (basicOpen f))}
    (h : (basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f).inv r =
      r') (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    r • (show (basicOpenSectionsFunctor A f).obj F from s) = r' • s :=
  (ModuleCat.restrictScalars.smul_def' _ r s).trans (congrArg (· • s) h)

/-- An element `a` of `A` acts on the sections over `D(f)` as the restriction to `D(f)` of the
global function `a`. -/
theorem basicOpenSectionsFunctor_algebraMap_smul (F : (ofSpf A).Modules) (f a : A)
    (s : (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).obj F) :
    algebraMap A (CompletedAway A f) a • (show (basicOpenSectionsFunctor A f).obj F from s) =
      ((ofSpf A).presheaf.map (homOfLE le_top).op ((topSectionsIso A).inv a) :
        (ofSpf A).presheaf.obj (op (basicOpen f))) • s :=
  basicOpenSectionsFunctor_smul F
    (ConcreteCategory.congr_hom (algebraMap_comp_basicOpenSectionsIso_inv f) a) s

/-- The germ at `𝔭 ∈ D(f)` of `r • s`, for `r ∈ A_{f}` and a section `s` over `D(f)`, is the germ
`TauCeti.FormalScheme.Spf.germAway` of `r` times the germ of `s`. -/
-- `germAway` takes values in a stalk of `Spf A` as a locally ringed space, which is by definition
-- that of the formal scheme `ofSpf A`; `show ... from` regards it as an element of the latter.
@[simp]
theorem germ_basicOpenSectionsFunctor_smul (F : (ofSpf A).Modules) {f : A} {p : carrier A}
    (hp : p ∈ basicOpen f) (r : CompletedAway A f) (s : (basicOpenSectionsFunctor A f).obj F) :
    F.germ hp (r • s) = (show (ofSpf A).presheaf.stalk p from
      germAway p ⟨f, mem_basicOpen.mp hp⟩ r) • F.germ hp s :=
  (congrArg (F.germ hp) (basicOpenSectionsFunctor_smul F rfl s)).trans
    ((map_smulₛₗ (F.germ hp) _ s).trans
      (congrArg (· • F.germ hp s) (germAway_apply p ⟨f, mem_basicOpen.mp hp⟩ r).symm))

/-- `A` acts on the sections over `D(f)` through `A → A_{f}`. -/
noncomputable instance moduleBasicOpenSections (F : (ofSpf A).Modules) (f : A) :
    Module A ((basicOpenSectionsFunctor A f).obj F) :=
  Module.compHom _ (algebraMap A (CompletedAway A f))

instance isScalarTower_basicOpenSections (F : (ofSpf A).Modules) (f : A) :
    IsScalarTower A (CompletedAway A f) ((basicOpenSectionsFunctor A f).obj F) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- On sections over `D(f)`, `basicOpenSectionsFunctor` is given by the same maps as
`TauCeti.FormalScheme.Modules.sectionsFunctor`. -/
theorem basicOpenSectionsFunctor_map_apply {F G : (ofSpf A).Modules} (φ : F ⟶ G) (f : A)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    (basicOpenSectionsFunctor A f).map φ s =
      (Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ s :=
  ModuleCat.restrictScalars.map_apply _ ((Modules.sectionsFunctor (ofSpf A) (basicOpen f)).map φ) s

/-- Morphisms of `𝒪`-modules commute with taking germs of sections over `D(f)`. This is
`SheafOfModules.stalkFunctor_map_germ`, read from right to left, for the action of `A_{f}` on the
sections; it is not a `simp` lemma because it would loop with that one. -/
theorem germ_basicOpenSectionsFunctor_map {F G : (ofSpf A).Modules} (φ : F ⟶ G) (f : A)
    {p : carrier A} (hp : p ∈ basicOpen f) (s : (basicOpenSectionsFunctor A f).obj F) :
    G.germ hp ((basicOpenSectionsFunctor A f).map φ s) =
      (Modules.stalkFunctor (ofSpf A) p).map φ (F.germ hp s) := by
  rw [basicOpenSectionsFunctor_map_apply]
  exact (SheafOfModules.stalkFunctor_map_germ φ hp s).symm

/-- Taking sections over a basic open is additive. -/
instance additive_basicOpenSectionsFunctor (f : A) : (basicOpenSectionsFunctor A f).Additive where
  map_add {F G φ ψ} := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ by
    have := Modules.additive_sectionsFunctor (X := ofSpf A) (basicOpen f)
    have h := ConcreteCategory.congr_hom
      (Functor.map_add (Modules.sectionsFunctor (ofSpf A) (basicOpen f)) (f := φ) (g := ψ)) s
    exact (basicOpenSectionsFunctor_map_apply (φ + ψ) f s).trans (h.trans (congrArg₂ (· + ·)
      (basicOpenSectionsFunctor_map_apply φ f s) (basicOpenSectionsFunctor_map_apply ψ f s)).symm)

/-- Taking sections over a basic open is left exact. -/
instance preservesFiniteLimits_basicOpenSectionsFunctor (f : A) :
    PreservesFiniteLimits (basicOpenSectionsFunctor A f) :=
  have : PreservesFiniteLimits (Modules.sectionsFunctor (ofSpf A) (basicOpen f)) :=
    Modules.preservesFiniteLimits_sectionsFunctor _
  -- instance search finds the limits preserved by restriction of scalars for a variable functor
  -- `F`, but not for `sectionsFunctor`, whose target it does not see as modules over a `CommRing`
  have h {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
      (F : (ofSpf A).Modules ⥤ ModuleCat.{u} S) [PreservesFiniteLimits F] :
      PreservesFiniteLimits (F ⋙ ModuleCat.restrictScalars.{u} g) := comp_preservesFiniteLimits _ _
  h _ (Modules.sectionsFunctor (ofSpf A) (basicOpen f))

/-- The restriction of the sections of an `𝒪`-module on `Spf A` from `D(f)` to `D(g) ⊆ D(f)`, as a
semilinear map along the restriction map `A_{f} → A_{g}` of completed localisations. -/
noncomputable def basicOpenRes (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f) :
    (basicOpenSectionsFunctor A f).obj F →ₛₗ[(CompletedAway.restrict
      ((basicOpen_le_basicOpen_iff (IsAdicRing.ideal_spec A).2.1).mp h) :
        CompletedAway A f →+* CompletedAway A g)] (basicOpenSectionsFunctor A g).obj F where
  -- restriction of scalars does not change the underlying groups, so this is `res`
  toFun s := SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s
  map_add' := map_add _
  map_smul' r s := by
    let e (f : A) :=
      basicOpenSectionsIso (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 f
    have he : (e f).inv ≫ (Spf A).presheaf.map (homOfLE h).op =
        CommRingCat.ofHom (CompletedAway.restrict ((basicOpen_le_basicOpen_iff
          (IsAdicRing.ideal_spec A).2.1).mp h) : CompletedAway A f →+* CompletedAway A g) ≫
            (e g).inv :=
      (Iso.inv_comp_eq _).mpr <| ((Iso.eq_comp_inv _).mpr <| map_comp_basicOpenSectionsIso_hom
        (IsAdicRing.ideal_spec A).2.1 (IsAdicRing.ideal_spec A).1 h).trans (Category.assoc _ _ _)
    -- `r` acts as `(e f).inv r`, over which `res` is semilinear
    refine (congrArg (SheafOfModules.res F h) (basicOpenSectionsFunctor_smul F rfl s)).trans ?_
    refine (map_smulₛₗ (SheafOfModules.res F h) ((e f).inv r) s).trans ?_
    exact (basicOpenSectionsFunctor_smul F (ConcreteCategory.congr_hom he r).symm _).symm

/-- The semilinear map `basicOpenRes` is the restriction of sections. -/
theorem basicOpenRes_apply (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    basicOpenRes F h s = SheafOfModules.res F (U := basicOpen g) (V := basicOpen f) h s := (rfl)

/-- Restricting from `D(f)` to itself is the identity. -/
@[simp]
theorem basicOpenRes_self (F : (ofSpf A).Modules) {f : A} (h : basicOpen f ≤ basicOpen f)
    (s : (basicOpenSectionsFunctor A f).obj F) : basicOpenRes F h s = s := by
  rw [basicOpenRes_apply]
  exact SheafOfModules.res_self F h s

/-- Restricting twice is restricting once. -/
@[simp]
theorem basicOpenRes_basicOpenRes (F : (ofSpf A).Modules) {f g k : A}
    (h : basicOpen k ≤ basicOpen g) (h' : basicOpen g ≤ basicOpen f)
    (s : (basicOpenSectionsFunctor A f).obj F) :
    basicOpenRes F h (basicOpenRes F h' s) = basicOpenRes F (h.trans h') s := by
  rw [basicOpenRes_apply, basicOpenRes_apply, basicOpenRes_apply]
  exact SheafOfModules.res_res F h h' s

/-- Morphisms of `𝒪`-modules commute with restriction to smaller basic opens. -/
@[simp]
theorem basicOpenSectionsFunctor_map_basicOpenRes {F G : (ofSpf A).Modules} (φ : F ⟶ G) {f g : A}
    (h : basicOpen g ≤ basicOpen f) (s : (basicOpenSectionsFunctor A f).obj F) :
    (basicOpenSectionsFunctor A g).map φ (basicOpenRes F h s) =
      basicOpenRes G h ((basicOpenSectionsFunctor A f).map φ s) := by
  rw [basicOpenSectionsFunctor_map_apply, basicOpenRes_apply, basicOpenRes_apply,
    basicOpenSectionsFunctor_map_apply]
  exact SheafOfModules.openSectionsFunctor_map_res φ h s

/-- The germ of the restriction of a section over `D(f)` is the germ of the section. -/
@[simp]
theorem germ_basicOpenRes (F : (ofSpf A).Modules) {f g : A} (h : basicOpen g ≤ basicOpen f)
    {p : carrier A} (hp : p ∈ basicOpen g) (s : (basicOpenSectionsFunctor A f).obj F) :
    F.germ hp (basicOpenRes F h s) = F.germ (h hp) s := by
  rw [basicOpenRes_apply]
  exact SheafOfModules.germ_res F h hp s

end TauCeti.FormalScheme.Spf
