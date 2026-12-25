/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.AlgebraicGeometry.Modules.Derived.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.CategoryTheory.Abelian.Exact

/-!
# The left adjoint of the functor of sections with supports

Let `X` be a scheme, `Z` a closed subset with open complement `U = X ∖ Z` and inclusion
`j : U ⟶ X`. For an `𝒪_X`-module `M`, write `M_Z` for the cokernel of the counit
`j_! (M|_U) ⟶ M` of extension by zero, a monomorphism
(`Scheme.Modules.mono_extendByZeroAdjunction_counit_app`). It is the largest quotient of `M`
supported in `Z`: the pushforward `i_* i⁻¹ M` of the restriction of `M` to `Z`
(Kashiwara–Schapira, §2.3), kept as an `𝒪_X`-module. This file makes `M ↦ M_Z` a functor
(`Scheme.Modules.restrictToClosedFunctor`) and proves that it is left adjoint to the functor `H_Z`
of sections supported in `Z` (`Scheme.Modules.supportedSubsheafFunctor`):

`Hom(M_Z, N) ≃ Hom(M, H_Z(N))`

(`Scheme.Modules.restrictToClosedAdjunction`). Both sides are the morphisms `M ⟶ N` whose
restriction to `U` vanishes: a morphism `M ⟶ N` kills `j_! (M|_U)` exactly when its restriction to
`U` is zero (`Scheme.Modules.extendByZeroAdjunction_counit_app_comp_eq_zero_iff`), which gives the
factorization `Scheme.Modules.restrictToClosedDesc` through `M ⟶ M_Z`, and it lands in
`H_Z(N) = ker(N ⟶ j_* (N|_U))` under the same condition
(`Scheme.Modules.comp_restrictAdjunction_unit_app_eq_zero_iff`), which gives the factorization
`Scheme.Modules.supportedSubsheafLift` through `H_Z(N) ⟶ N`. The cokernel sequence
`0 ⟶ j_! (M|_U) ⟶ M ⟶ M_Z ⟶ 0` is `Scheme.Modules.restrictToClosedShortComplex`, short exact by
`Scheme.Modules.restrictToClosedShortComplex_shortExact`.

The functor `M ↦ M_Z` is exact (`Scheme.Modules.preservesFiniteLimits_restrictToClosedFunctor`).
It is right exact as a left adjoint, and it preserves monomorphisms, which is checked on stalks:
at a point of `U` the stalk of `M_Z` vanishes, as `j_! (M|_U) ⟶ M` is an isomorphism there,
while at a point of `Z` the stalk of `j_! (M|_U)` vanishes, so that `M ⟶ M_Z` is an isomorphism
there. Consequently `H_Z`, a right adjoint of an exact functor, preserves injective objects
(`Scheme.Modules.supportedSubsheafFunctor_preservesInjectiveObjects`) and K-injective complexes
(`CochainComplex.isKInjective_map_of_adjunction` applied to
`Scheme.Modules.restrictToClosedAdjunction`), and on the derived category `D(𝒪_X)` the functor
induced by `M ↦ M_Z` is left adjoint to the total right derived functor `RH_Z`
(`Scheme.Modules.restrictToClosedDerivedAdjunction`; Stacks, Tag 0A39).

On a module supported in `Z`, that is with zero restriction to `U`, the projection `M ⟶ M_Z` is an
isomorphism (`Scheme.Modules.isIso_restrictToClosedπ_app`), so `H_Z` is right adjoint to the
inclusion of the `𝒪_X`-modules supported in `Z`: `Hom(M, H_Z(N)) ≃ Hom(M, N)` for such `M`, by
composition with `H_Z(N) ⟶ N` (`Scheme.Modules.supportedSubsheafHomEquiv`). The same holds in
`D(𝒪_X)`: on an object `E` whose restriction to `U` is zero, the projection `E ⟶ E_Z` is an
isomorphism (`Scheme.Modules.isIso_restrictToClosedDerivedπ_app`), because `j_! (K|_U)` is then
zero for a complex `K` representing `E`, so that `K ⟶ K_Z` is a quasi-isomorphism
(`Scheme.Modules.quasiIso_restrictToClosedπ_mapHomologicalComplex_app`). Hence
`Hom(E, RH_Z(N)) ≃ Hom(E, N)` (`Scheme.Modules.supportedDerivedHomEquiv`), by composition with the
natural map `RH_Z(N) ⟶ N` (`Scheme.Modules.supportedDerivedι`): `RH_Z` is right adjoint to the
inclusion of the objects of `D(𝒪_X)` whose restriction to `U` is zero.

## Main declarations

* `Scheme.Modules.restrictToClosedFunctor Z`: the functor `M ↦ M_Z`, with the natural projection
  `Scheme.Modules.restrictToClosedπ Z : M ⟶ M_Z`.
* `Scheme.Modules.restrictToClosedShortComplex Z M`: the short exact sequence
  `0 ⟶ j_! (M|_U) ⟶ M ⟶ M_Z ⟶ 0`.
* `Scheme.Modules.restrictToClosedAdjunction Z`: the adjunction `(-)_Z ⊣ H_Z`.
* `Scheme.Modules.preservesFiniteLimits_restrictToClosedFunctor`: `(-)_Z` is exact.
* `Scheme.Modules.supportedSubsheafFunctor_preservesInjectiveObjects`: `H_Z` preserves injective
  objects.
* `Scheme.Modules.restrictToClosedDerivedAdjunction Z`: the derived adjunction `(-)_Z ⊣ RH_Z` on
  `D(𝒪_X)`.
* `Scheme.Modules.supportedSubsheafHomEquiv` and `Scheme.Modules.supportedDerivedHomEquiv`:
  `Hom(M, H_Z(N)) ≃ Hom(M, N)` and `Hom(E, RH_Z(N)) ≃ Hom(E, N)` for `M` and `E` supported in `Z`,
  by composition with `Scheme.Modules.supportedSubsheafι Z` and
  `Scheme.Modules.supportedDerivedι Z`.
* `Scheme.Modules.isZero_derivedRestrict_rightDerivedFunctor_supportedSubsheafFunctor_obj`:
  `RH_Z(K)` restricts to zero on every open disjoint from `Z`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39)
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.3.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable (Z : Closeds X)

/-- The functor `M ↦ M_Z` sending an `𝒪_X`-module to the cokernel of the counit
`j_! (M|_U) ⟶ M` of extension by zero from the complement `U` of the closed subset `Z`: the
largest quotient of `M` supported in `Z`, the pushforward of the restriction of `M` to `Z`. -/
def restrictToClosedFunctor : X.Modules ⥤ X.Modules where
  obj M := cokernel ((extendByZeroAdjunction Z.compl).counit.app M)
  map φ := cokernel.map _ _ ((restrictExtendByZero Z.compl).map φ) φ
    ((extendByZeroAdjunction Z.compl).counit.naturality φ)
  map_id _ := coequalizer.hom_ext (by simp [cokernel.map])
  map_comp φ ψ := coequalizer.hom_ext (by simp [cokernel.map])

/-- The projection `M ⟶ M_Z`, natural in `M`. -/
def restrictToClosedπ : 𝟭 X.Modules ⟶ restrictToClosedFunctor Z where
  app _ := cokernel.π _
  naturality _ _ _ := (cokernel.π_desc _ _ _).symm

instance (M : X.Modules) : Epi ((restrictToClosedπ Z).app M) :=
  inferInstanceAs (Epi (cokernel.π _))

/-- The naturality of the projection `M ⟶ M_Z`, in the form used by `simp`. -/
@[reassoc (attr := simp)]
lemma restrictToClosedπ_app_comp_map {M N : X.Modules} (f : M ⟶ N) :
    (restrictToClosedπ Z).app M ≫ (restrictToClosedFunctor Z).map f =
      f ≫ (restrictToClosedπ Z).app N :=
  ((restrictToClosedπ Z).naturality f).symm

/-- The projection `M ⟶ M_Z` kills the extension by zero `j_! (M|_U)`. -/
@[reassoc (attr := simp)]
lemma extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app (M : X.Modules) :
    (extendByZeroAdjunction Z.compl).counit.app M ≫ (restrictToClosedπ Z).app M = 0 :=
  cokernel.condition _

/-- The short complex `j_! (M|_U) ⟶ M ⟶ M_Z` defining `M_Z`. -/
-- Exposed so that its maps are, by `dsimp`, the counit and the projection.
@[expose, simps!]
def restrictToClosedShortComplex (M : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk _ _ (extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app Z M)

/-- The sequence `0 ⟶ j_! (M|_U) ⟶ M ⟶ M_Z ⟶ 0` is short exact. -/
lemma restrictToClosedShortComplex_shortExact (M : X.Modules) :
    (restrictToClosedShortComplex Z M).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := mono_extendByZeroAdjunction_counit_app Z.compl M
  epi_g := inferInstanceAs (Epi ((restrictToClosedπ Z).app M))

/-- The restriction of `M ⟶ M_Z` to the complement of `Z` vanishes. -/
lemma restrictFunctor_map_restrictToClosedπ_app (M : X.Modules) :
    (restrictFunctor (Scheme.Opens.ι Z.compl)).map ((restrictToClosedπ Z).app M) = 0 :=
  (extendByZeroAdjunction_counit_app_comp_eq_zero_iff (U := Z.compl) _).1
    (extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app Z M)

variable {Z} in
/-- A morphism `M ⟶ N` whose restriction to the complement of `Z` vanishes factors through the
projection `M ⟶ M_Z`. -/
def restrictToClosedDesc {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    (restrictToClosedFunctor Z).obj M ⟶ N :=
  cokernel.desc _ f ((extendByZeroAdjunction_counit_app_comp_eq_zero_iff (U := Z.compl) _).2 hf)

variable {Z} in
/-- The factorization through the projection `M ⟶ M_Z` recovers the original morphism. -/
@[reassoc (attr := simp)]
lemma restrictToClosedπ_app_comp_restrictToClosedDesc {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    (restrictToClosedπ Z).app M ≫ restrictToClosedDesc f hf = f :=
  cokernel.π_desc _ _ _

/-- On a module whose restriction to the complement of `Z` vanishes, that is a module supported
in `Z`, the projection `M ⟶ M_Z` is an isomorphism. -/
theorem isIso_restrictToClosedπ_app {M : X.Modules}
    (hM : IsZero ((restrictFunctor (Scheme.Opens.ι Z.compl)).obj M)) :
    IsIso ((restrictToClosedπ Z).app M) := by
  have : (extendByZeroAdjunction Z.compl).counit.app M = 0 :=
    ((extendByZero Z.compl).map_isZero hM).eq_of_src _ _
  exact cokernel.π_of_zero this

section Stalk

variable {Z}

/-- At a point outside `Z`, the stalk of `M_Z` vanishes. -/
lemma subsingleton_stalk_restrictToClosedFunctor_obj (M : X.Modules) {x : X} (hx : x ∉ Z) :
    Subsingleton (((restrictToClosedFunctor Z).obj M).presheaf.stalk x) :=
  have := isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app (le_refl Z.compl) M
  Hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ _
    (Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map (Scheme.Opens.ι Z.compl) _
      (by rwa [Scheme.Opens.opensRange_ι])).2

/-- At a point of `Z`, the projection `M ⟶ M_Z` is bijective on stalks. -/
lemma restrictToClosedπ_app_stalkₗ_bijective (M : X.Modules) {x : X} (hx : x ∈ Z) :
    Function.Bijective (Hom.stalkₗ ((restrictToClosedπ Z).app M) x) := by
  have hex := exact_stalkₗ_of_exact (restrictToClosedShortComplex_shortExact Z M).exact x
  have h₀ : Subsingleton ((restrictToClosedShortComplex Z M).X₁.presheaf.stalk x) :=
    subsingleton_stalk_extendByZero Z.compl _ (fun h ↦ h hx)
  refine ⟨fun a b hab ↦ ?_, Hom.stalkₗ_surjective_of_epi _ x⟩
  rw [← sub_eq_zero, ← map_sub] at hab
  obtain ⟨c, hc⟩ := (hex _).1 hab
  rw [← sub_eq_zero, ← hc, Subsingleton.elim c 0, map_zero]
  rfl

end Stalk

/-- **The left adjoint of `H_Z`.** The functor `M ↦ M_Z` is left adjoint to the functor `H_Z` of
sections supported in `Z`: both `M_Z ⟶ N` and `M ⟶ H_Z(N)` are the morphisms `M ⟶ N` whose
restriction to the complement of `Z` vanishes. The unit `M ⟶ H_Z(M_Z)` is the projection
`M ⟶ M_Z`, and the counit `H_Z(N)_Z ⟶ N` is induced by the inclusion `H_Z(N) ⟶ N`. -/
def restrictToClosedAdjunction : restrictToClosedFunctor Z ⊣ supportedSubsheafFunctor Z :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app M := supportedSubsheafLift ((restrictToClosedπ Z).app M)
            (restrictFunctor_map_restrictToClosedπ_app Z M)
          naturality M N f := (cancel_mono ((supportedSubsheafι Z).app _)).1
            (by simp [-supportedSubsheafι_app, -supportedSubsheafFunctor_map,
              supportedSubsheafLift_comp_supportedSubsheafι_app,
              supportedSubsheafLift_comp_supportedSubsheafι_app_assoc]) }
      counit :=
        { app N := restrictToClosedDesc ((supportedSubsheafι Z).app N)
            (restrictFunctor_map_supportedSubsheafι_app Z N)
          naturality M N f := (cancel_epi ((restrictToClosedπ Z).app _)).1
            (by simp [-supportedSubsheafι_app, -supportedSubsheafFunctor_map]) }
      left_triangle := by
        ext M : 2
        exact (cancel_epi ((restrictToClosedπ Z).app M)).1
          (by simp [-supportedSubsheafι_app, -supportedSubsheafFunctor_map,
              supportedSubsheafLift_comp_supportedSubsheafι_app])
      right_triangle := by
        ext N : 2
        exact (cancel_mono ((supportedSubsheafι Z).app N)).1
          (by simp [-supportedSubsheafι_app, -supportedSubsheafFunctor_map,
              supportedSubsheafLift_comp_supportedSubsheafι_app_assoc]) }

/-- The unit `M ⟶ H_Z(M_Z)` of `restrictToClosedAdjunction`, followed by the inclusion
`H_Z(M_Z) ⟶ M_Z` (in its `simp`-normal form, the supported kernel inclusion), is the projection
`M ⟶ M_Z`. -/
-- Only the base form is `simp`: the `simpNF` linter reports that `simp` proves the `_assoc` form.
@[simp, reassoc]
lemma restrictToClosedAdjunction_unit_app_comp_supportedKernelι (M : X.Modules) :
    (restrictToClosedAdjunction Z).unit.app M ≫
        ((restrictToClosedFunctor Z).obj M).supportedKernelι (Scheme.Opens.ι Z.compl) =
      (restrictToClosedπ Z).app M :=
  supportedSubsheafLift_comp_supportedSubsheafι_app _
    (restrictFunctor_map_restrictToClosedπ_app Z M)

/-- The projection `H_Z(N) ⟶ H_Z(N)_Z`, followed by the counit `H_Z(N)_Z ⟶ N` of
`restrictToClosedAdjunction`, is the inclusion `H_Z(N) ⟶ N`. -/
@[reassoc (attr := simp)]
lemma restrictToClosedπ_app_comp_restrictToClosedAdjunction_counit_app (N : X.Modules) :
    (restrictToClosedπ Z).app ((supportedSubsheafFunctor Z).obj N) ≫
        (restrictToClosedAdjunction Z).counit.app N =
      (supportedSubsheafι Z).app N :=
  restrictToClosedπ_app_comp_restrictToClosedDesc _
    (restrictFunctor_map_supportedSubsheafι_app Z N)

/-- For a module `M` supported in `Z`, that is with zero restriction to the complement of `Z`,
morphisms `M ⟶ H_Z(N)` are morphisms `M ⟶ N`, by composition with the inclusion `H_Z(N) ⟶ N`:
`H_Z` is right adjoint to the inclusion of the modules supported in `Z`. -/
def supportedSubsheafHomEquiv {M : X.Modules}
    (hM : IsZero ((restrictFunctor (Scheme.Opens.ι Z.compl)).obj M)) (N : X.Modules) :
    (M ⟶ (supportedSubsheafFunctor Z).obj N) ≃ (M ⟶ N) :=
  have := isIso_restrictToClosedπ_app Z hM
  ((restrictToClosedAdjunction Z).homEquiv M N).symm.trans
    (asIso ((restrictToClosedπ Z).app M)).symm.homFromEquiv

/-- `supportedSubsheafHomEquiv` is composition with the inclusion `H_Z(N) ⟶ N`. -/
@[simp]
lemma supportedSubsheafHomEquiv_apply {M : X.Modules}
    (hM : IsZero ((restrictFunctor (Scheme.Opens.ι Z.compl)).obj M)) {N : X.Modules}
    (f : M ⟶ (supportedSubsheafFunctor Z).obj N) :
    supportedSubsheafHomEquiv Z hM N f = f ≫ (supportedSubsheafι Z).app N := by
  simp [supportedSubsheafHomEquiv, Adjunction.homEquiv_counit,
    restrictToClosedπ_app_comp_map_assoc]

/-- The functor `M ↦ M_Z` is additive, as a left adjoint of the additive functor `H_Z`. -/
instance : (restrictToClosedFunctor Z).Additive :=
  (restrictToClosedAdjunction Z).left_adjoint_additive

/-- The functor `M ↦ M_Z` preserves monomorphisms. This is checked on stalks: at a point of `Z`
the projection `M ⟶ M_Z` is bijective on stalks, and at a point outside `Z` the stalks of `M_Z`
vanish. -/
instance : (restrictToClosedFunctor Z).PreservesMonomorphisms where
  preserves {M N} f _ := by
    apply (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).mono_of_mono_map
    refine (TopCat.Presheaf.mono_iff_stalk_mono _).2 fun x ↦ ?_
    have hinj : Function.Injective (Hom.stalkₗ ((restrictToClosedFunctor Z).map f) x) := by
      by_cases hx : x ∈ Z
      · have hM := restrictToClosedπ_app_stalkₗ_bijective M hx
        have hN := restrictToClosedπ_app_stalkₗ_bijective N hx
        have hcomm (m) : Hom.stalkₗ ((restrictToClosedFunctor Z).map f) x
            (Hom.stalkₗ ((restrictToClosedπ Z).app M) x m) =
              Hom.stalkₗ ((restrictToClosedπ Z).app N) x (Hom.stalkₗ f x m) := by
          have := congrArg (fun φ ↦ Hom.stalkₗ φ x m) (restrictToClosedπ_app_comp_map Z f)
          rwa [Hom.stalkₗ_comp, Hom.stalkₗ_comp] at this
        intro a b hab
        obtain ⟨a, rfl⟩ := hM.2 a
        obtain ⟨b, rfl⟩ := hM.2 b
        rw [hcomm, hcomm] at hab
        rw [Hom.stalkₗ_injective_of_mono f x (hN.1 hab)]
      · have := subsingleton_stalk_restrictToClosedFunctor_obj M hx
        exact Function.injective_of_subsingleton _
    rw [Hom.coe_stalkₗ, ← TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom] at hinj
    exact (AddCommGrpCat.mono_iff_injective _).2 hinj

/-- The functor `M ↦ M_Z` preserves finite colimits, as a left adjoint. -/
instance : PreservesFiniteColimits (restrictToClosedFunctor Z) :=
  have := (restrictToClosedAdjunction Z).leftAdjoint_preservesColimits
  inferInstance

/-- The functor `M ↦ M_Z` is exact: it preserves finite limits. -/
instance preservesFiniteLimits_restrictToClosedFunctor :
    PreservesFiniteLimits (restrictToClosedFunctor Z) :=
  Functor.preservesFiniteLimits_of_preservesMonomorphisms _

/-- `H_Z` preserves injective objects, as a right adjoint of the exact functor `M ↦ M_Z`. -/
instance supportedSubsheafFunctor_preservesInjectiveObjects :
    (supportedSubsheafFunctor Z).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (restrictToClosedAdjunction Z)

variable [HasDerivedCategory.{w} X.Modules]

/-- **The derived adjunction for sections with supports.** On the derived category `D(𝒪_X)`, the
functor induced by the exact functor `M ↦ M_Z` is left adjoint to the total right derived functor
`RH_Z` of the functor of sections supported in `Z`. For an object `E` of `D(𝒪_X)` whose
restriction to the complement of `Z` is zero, the projection `E ⟶ E_Z` is an isomorphism in
`D(𝒪_X)` (`isIso_restrictToClosedDerivedπ_app`), so `RH_Z` is right adjoint to the inclusion of
these objects (`supportedDerivedHomEquiv`; Stacks, Tag 0A39). -/
def restrictToClosedDerivedAdjunction :
    (restrictToClosedFunctor Z).mapDerivedCategory ⊣
      (supportedSubsheafFunctor Z).rightDerivedFunctor :=
  (restrictToClosedAdjunction Z).mapDerivedCategoryAdjunction

/-- The projection `E ⟶ E_Z` on the derived category `D(𝒪_X)`, induced by the projection
`M ⟶ M_Z` of `𝒪_X`-modules. -/
def restrictToClosedDerivedπ :
    𝟭 (DerivedCategory X.Modules) ⟶ (restrictToClosedFunctor Z).mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (restrictToClosedπ Z)

/-- The projection `E ⟶ E_Z` on a complex `K`, viewed in `D(𝒪_X)`, is induced by the degreewise
projection `K ⟶ K_Z`. -/
lemma restrictToClosedDerivedπ_app_Q_obj (K : CochainComplex X.Modules ℤ) :
    (restrictToClosedDerivedπ Z).app (DerivedCategory.Q.obj K) =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app _ ≫
        (𝟭 X.Modules).mapDerivedCategoryFactors.hom.app K ≫
          DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex (restrictToClosedπ Z) (.up ℤ)).app K) ≫
            (restrictToClosedFunctor Z).mapDerivedCategoryFactors.inv.app K := by
  rw [restrictToClosedDerivedπ, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj]

/-- On the class of a complex `K`, the projection `E ⟶ E_Z` is induced by the degreewise
projection `K ⟶ K_Z`: followed by the identification of the derived `(-)_Z` on `K` with the
class of `K_Z`, it is the image of that projection in `D(𝒪_X)`. -/
@[reassoc]
lemma restrictToClosedDerivedπ_app_Qh_obj_fac (K : CochainComplex X.Modules ℤ) :
    (restrictToClosedDerivedπ Z).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
      (restrictToClosedFunctor Z).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient _ _).obj K) =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      ((Functor.mapHomologicalComplexIdIso _ _).inv.app K ≫
        (NatTrans.mapHomologicalComplex (restrictToClosedπ Z) _).app K)) := by
  have h := (restrictToClosedDerivedπ Z).naturality
    ((DerivedCategory.quotientCompQhIso X.Modules).hom.app K)
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at h
  rw [Functor.mapDerivedCategoryFactorsh_hom_app, ← reassoc_of% h,
    restrictToClosedDerivedπ_app_Q_obj]
  have hid : (Functor.mapDerivedCategoryIdIso X.Modules).inv.app (DerivedCategory.Q.obj K) ≫
      (𝟭 X.Modules).mapDerivedCategoryFactors.hom.app K =
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexIdIso X.Modules _).inv.app K) := by
    rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, Functor.mapDerivedCategoryIdIso_hom_app,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm.trans (congrArg _ (DerivedCategory.Q.map_id _).symm)
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hid]
  rw [← Functor.map_comp_assoc]
  simp [Functor.mapHomotopyCategoryFactors_inv_app]

/-- On a complex `K` whose restriction to the complement of `Z` is zero in the derived category,
the projection `K ⟶ K_Z` is a quasi-isomorphism: it is the cokernel of the degreewise
monomorphism `j_! (K|_U) ⟶ K`, whose source is then zero in the derived category. -/
theorem quasiIso_restrictToClosedπ_mapHomologicalComplex_app
    [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    (K : CochainComplex X.Modules ℤ)
    (hK : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj (DerivedCategory.Q.obj K))) :
    QuasiIso ((NatTrans.mapHomologicalComplex (restrictToClosedπ Z) (.up ℤ)).app K) := by
  let S : ShortComplex (CochainComplex X.Modules ℤ) :=
    ShortComplex.mk
      ((NatTrans.mapHomologicalComplex (extendByZeroAdjunction Z.compl).counit (.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex (restrictToClosedπ Z) (.up ℤ)).app K)
      (HomologicalComplex.hom_ext _ _ fun n ↦ by
        rw [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
          NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.zero_f]
        exact extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app Z (K.X n))
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S fun n ↦
    restrictToClosedShortComplex_shortExact Z (K.X n)
  -- `j_! (K|_U)` is zero in `D(𝒪_X)`, as the derived extension by zero of `K|_U`.
  have hzero : IsZero (DerivedCategory.Q.obj S.X₁) :=
    (((derivedExtendByZero Z.compl).map_isZero hK).of_iso
      ((derivedRestrictCompDerivedExtendByZeroIso Z.compl).app _).symm).of_iso
      ((restrictExtendByZero Z.compl).mapDerivedCategoryFactors.app K).symm
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _
    (DerivedCategory.triangleOfSES_distinguished hS)).1 hzero

/-- On an object `E` of `D(𝒪_X)` supported in `Z`, that is with zero restriction to the
complement of `Z`, the projection `E ⟶ E_Z` is an isomorphism. -/
theorem isIso_restrictToClosedDerivedπ_app
    [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    {E : DerivedCategory X.Modules}
    (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E)) :
    IsIso ((restrictToClosedDerivedπ Z).app E) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ E) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso E⟩⟩
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  have := quasiIso_restrictToClosedπ_mapHomologicalComplex_app Z K
    (hE.of_iso ((Scheme.Opens.ι Z.compl).derivedRestrict.mapIso e))
  rw [restrictToClosedDerivedπ_app_Q_obj]
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (φ := (NatTrans.mapHomologicalComplex (restrictToClosedπ Z) (.up ℤ)).app K)).2 this
  infer_instance

/-- The natural map `RH_Z(N) ⟶ N` on `D(𝒪_X)`: the projection `RH_Z(N) ⟶ RH_Z(N)_Z` followed by
the counit of `restrictToClosedDerivedAdjunction`. -/
def supportedDerivedι : (supportedSubsheafFunctor Z).rightDerivedFunctor ⟶ 𝟭 _ :=
  Functor.whiskerLeft _ (restrictToClosedDerivedπ Z) ≫ (restrictToClosedDerivedAdjunction Z).counit

/-- The component of `supportedDerivedι` at `N`. -/
lemma supportedDerivedι_app (N : DerivedCategory X.Modules) :
    (supportedDerivedι Z).app N = (restrictToClosedDerivedπ Z).app _ ≫
      (restrictToClosedDerivedAdjunction Z).counit.app N := by
  simp [supportedDerivedι]

/-- On the class of a complex `K`, the natural map `RH_Z(K) ⟶ K` is induced by the termwise
inclusion `H_Z(K) ⟶ K`: precomposed with the comparison `H_Z(K) ⟶ RH_Z(K)`, it is the image of
that inclusion in `D(𝒪_X)`. -/
@[reassoc]
lemma supportedDerivedι_app_fac (K : CochainComplex X.Modules ℤ) :
    (supportedSubsheafFunctor Z).rightDerivedFunctorUnith.app
        ((HomotopyCategory.quotient _ _).obj K) ≫
      (supportedDerivedι Z).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex (supportedSubsheafι Z) _).app K ≫
          (Functor.mapHomologicalComplexIdIso _ _).hom.app K)) := by
  have h₁ := (restrictToClosedDerivedπ Z).naturality
    ((supportedSubsheafFunctor Z).rightDerivedFunctorUnith.app
      ((HomotopyCategory.quotient _ _).obj K))
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at h₁
  rw [supportedDerivedι_app, reassoc_of% h₁, restrictToClosedDerivedAdjunction,
    Adjunction.mapDerivedCategoryAdjunction_counit_fac_app]
  refine (restrictToClosedDerivedπ_app_Qh_obj_fac_assoc Z _ _).trans ?_
  rw [Adjunction.mapHomotopyCategory_counit_app, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Adjunction.mapHomologicalComplex_counit_app_f, Functor.mapHomologicalComplexIdIso_hom_app_f,
    Functor.mapHomologicalComplexIdIso_inv_app_f, Category.id_comp]
  exact restrictToClosedπ_app_comp_restrictToClosedAdjunction_counit_app Z (K.X n)

/-- **`RH_Z` is right adjoint to the inclusion of the objects supported in `Z`.** For an object
`E` of `D(𝒪_X)` whose restriction to the complement of `Z` is zero, morphisms `E ⟶ RH_Z(N)` are
morphisms `E ⟶ N`, by composition with the natural map `RH_Z(N) ⟶ N`
(`supportedDerivedHomEquiv_apply`). -/
def supportedDerivedHomEquiv [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    {E : DerivedCategory X.Modules}
    (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E))
    (N : DerivedCategory X.Modules) :
    (E ⟶ (supportedSubsheafFunctor Z).rightDerivedFunctor.obj N) ≃ (E ⟶ N) :=
  have := isIso_restrictToClosedDerivedπ_app Z hE
  ((restrictToClosedDerivedAdjunction Z).homEquiv E N).symm.trans
    (asIso ((restrictToClosedDerivedπ Z).app E)).symm.homFromEquiv

/-- `supportedDerivedHomEquiv` is composition with the natural map `RH_Z(N) ⟶ N`. -/
@[simp]
lemma supportedDerivedHomEquiv_apply
    [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    {E : DerivedCategory X.Modules}
    (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E))
    {N : DerivedCategory X.Modules}
    (f : E ⟶ (supportedSubsheafFunctor Z).rightDerivedFunctor.obj N) :
    supportedDerivedHomEquiv Z hE N f = f ≫ (supportedDerivedι Z).app N := by
  simp [supportedDerivedHomEquiv, Adjunction.homEquiv_counit, supportedDerivedι_app,
    ← (restrictToClosedDerivedπ Z).naturality_assoc]

/-- The morphism `E ⟶ RH_Z(N)` corresponding to `f : E ⟶ N` under `supportedDerivedHomEquiv` is the
factorization of `f` through the natural map `RH_Z(N) ⟶ N`. -/
@[reassoc (attr := simp)]
lemma supportedDerivedHomEquiv_symm_apply_comp
    [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    {E : DerivedCategory X.Modules}
    (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E))
    {N : DerivedCategory X.Modules} (f : E ⟶ N) :
    (supportedDerivedHomEquiv Z hE N).symm f ≫ (supportedDerivedι Z).app N = f := by
  rw [← supportedDerivedHomEquiv_apply Z hE, Equiv.apply_symm_apply]

/-- The derived sections with supports `RH_Z(K)` are supported in `Z`: their restriction to an
open disjoint from `Z` is zero. Termwise, `RH_Z(K)` is `H_Z` applied to a K-injective replacement
of `K`, and `H_Z(M)` restricts to zero on such an open for every `𝒪_X`-module `M`. -/
theorem isZero_derivedRestrict_rightDerivedFunctor_supportedSubsheafFunctor_obj {V : X.Opens}
    (hV : V ≤ Z.compl) [HasDerivedCategory.{w'} V.toScheme.Modules]
    (K : DerivedCategory X.Modules) :
    IsZero (V.ι.derivedRestrict.obj ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K)) := by
  -- `RH_Z(K)` is the image in `D(𝒪_X)` of the complex `H_Z(I)` for a K-injective replacement `I`.
  let L := ((supportedSubsheafFunctor Z).mapHomologicalComplex (.up ℤ)).obj
    ((TauCeti.kInjectiveReplacement X.Modules).obj K).as
  have hL : IsZero (((restrictFunctor V.ι).mapHomologicalComplex (.up ℤ)).obj L) := by
    rw [IsZero.iff_id_eq_zero]
    ext n : 1
    exact (isZero_restrict_supportedKernel _ _ (by rwa [Scheme.Opens.opensRange_ι])).eq_of_src _ _
  exact ((DerivedCategory.Q.map_isZero hL).of_iso
    ((restrictFunctor V.ι).mapDerivedCategoryFactors.app L)).of_iso
    (V.ι.derivedRestrict.mapIso
      ((supportedSubsheafFunctor Z).rightDerivedFunctorIsoKInjectiveReplacement.app K ≪≫
        (DerivedCategory.quotientCompQhIso X.Modules).app L))

end AlgebraicGeometry.Scheme.Modules
