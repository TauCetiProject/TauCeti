/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Restriction.ExtensionByZero.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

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
`Scheme.Modules.supportedKernelLift` through `H_Z(N) ⟶ N`.

The functor `M ↦ M_Z` is exact (`Scheme.Modules.preservesFiniteLimits_restrictToClosedFunctor`).
It is right exact as a left adjoint, and it preserves monomorphisms, which is checked on stalks:
at a point of `U` the stalk of `M_Z` vanishes, as `j_! (M|_U) ⟶ M` is an isomorphism there,
while at a point of `Z` the stalk of `j_! (M|_U)` vanishes, so that `M ⟶ M_Z` is an isomorphism
there. Consequently `H_Z`, a right adjoint of an exact functor, preserves injective objects
(`Scheme.Modules.supportedSubsheafFunctor_preservesInjectiveObjects`) and K-injective complexes
(`Scheme.Modules.isKInjective_supportedSubsheafFunctor_mapHomologicalComplex_obj`), and on the
derived category `D(𝒪_X)` the functor induced by `M ↦ M_Z` is left adjoint to the total right
derived functor `RH_Z` (`Scheme.Modules.restrictToClosedDerivedAdjunction`; Stacks, Section 20.34
(0G6Y)).

On a module supported in `Z`, that is with zero restriction to `U`, the projection `M ⟶ M_Z` is an
isomorphism (`Scheme.Modules.isIso_restrictToClosedπ_app`), so `H_Z` is right adjoint to the
inclusion of the `𝒪_X`-modules supported in `Z`: `Hom(M, H_Z(N)) ≃ Hom(M, N)` for such `M`, by
composition with `H_Z(N) ⟶ N` (`Scheme.Modules.supportedSubsheafHomEquiv`). The same holds in
`D(𝒪_X)`: on an object `E` whose restriction to `U` is zero, the projection `E ⟶ E_Z` is an
isomorphism (`Scheme.Modules.isIso_restrictToClosedDerivedπ_app`), because `j_! (K|_U)` is then
zero for a complex `K` representing `E`, so that `K ⟶ K_Z` is a quasi-isomorphism
(`Scheme.Modules.quasiIso_restrictToClosedπ_mapHomologicalComplex_app`). Hence
`Hom(E, RH_Z(N)) ≃ Hom(E, N)` (`Scheme.Modules.supportedDerivedHomEquiv`): `RH_Z` is right adjoint
to the inclusion of the objects of `D(𝒪_X)` supported in `Z`.

## Main declarations

* `Scheme.Modules.restrictToClosedFunctor Z`: the functor `M ↦ M_Z`, with the natural projection
  `Scheme.Modules.restrictToClosedπ Z : M ⟶ M_Z`.
* `Scheme.Modules.restrictToClosedAdjunction Z`: the adjunction `(-)_Z ⊣ H_Z`.
* `Scheme.Modules.preservesFiniteLimits_restrictToClosedFunctor`: `(-)_Z` is exact.
* `Scheme.Modules.supportedSubsheafFunctor_preservesInjectiveObjects` and
  `Scheme.Modules.isKInjective_supportedSubsheafFunctor_mapHomologicalComplex_obj`: `H_Z`
  preserves injective objects and K-injective complexes.
* `Scheme.Modules.restrictToClosedDerivedAdjunction Z`: the derived adjunction `(-)_Z ⊣ RH_Z` on
  `D(𝒪_X)`.
* `Scheme.Modules.supportedSubsheafHomEquiv` and `Scheme.Modules.supportedDerivedHomEquiv`:
  `Hom(M, H_Z(N)) ≃ Hom(M, N)` and `Hom(E, RH_Z(N)) ≃ Hom(E, N)` for `M` and `E` supported in `Z`.

## References

* [Stacks Project, Section 20.34](https://stacks.math.columbia.edu/tag/0G6Y)
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.3.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

section Open

variable {U : X.Opens} {M N : X.Modules}

/-- A morphism `M ⟶ N` kills the extension by zero `j_! (M|_U) ⟶ M` exactly when its restriction
to `U` vanishes. -/
theorem extendByZeroAdjunction_counit_app_comp_eq_zero_iff (f : M ⟶ N) :
    (extendByZeroAdjunction U).counit.app M ≫ f = 0 ↔ (restrictFunctor U.ι).map f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isIso_restrictFunctor_map_extendByZeroAdjunction_counit_app (le_refl U) M
    rw [← cancel_epi ((restrictFunctor U.ι).map ((extendByZeroAdjunction U).counit.app M)),
      ← Functor.map_comp, h, Functor.map_zero, comp_zero]
  · have hn := (extendByZeroAdjunction U).counit.naturality f
    rw [Functor.id_map] at hn
    rw [← hn, Functor.comp_map, h, Functor.map_zero, zero_comp]

/-- A morphism `M ⟶ N` is killed by the unit `N ⟶ j_* (N|_V)` of an open immersion
`j : V ⟶ X` exactly when its restriction to `V` vanishes. -/
theorem comp_restrictAdjunction_unit_app_eq_zero_iff {V : Scheme.{u}} (j : V ⟶ X)
    [IsOpenImmersion j] (f : M ⟶ N) :
    f ≫ (restrictAdjunction j).unit.app N = 0 ↔ (restrictFunctor j).map f = 0 := by
  have h : (restrictFunctor j).map f =
      ((restrictAdjunction j).homEquiv _ _).symm (f ≫ (restrictAdjunction j).unit.app N) := by
    simp [Adjunction.homEquiv_counit]
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [h, h', Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  · rw [h, Equiv.symm_apply_eq, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at h'
    exact h'

end Open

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

/-- The restriction of the inclusion `H_Z(N) ⟶ N` to the complement of `Z` vanishes. -/
lemma restrictFunctor_map_supportedSubsheafι_app (N : X.Modules) :
    (restrictFunctor (Scheme.Opens.ι Z.compl)).map ((supportedSubsheafι Z).app N) = 0 :=
  (comp_restrictAdjunction_unit_app_eq_zero_iff (Scheme.Opens.ι Z.compl) _).1
    (N.supportedKernelι_comp_unit _)

variable {Z} in
/-- A morphism `M ⟶ N` whose restriction to the complement of `Z` vanishes factors through the
inclusion `H_Z(N) ⟶ N`: the supported kernel lift, with its hypothesis read through
`comp_restrictAdjunction_unit_app_eq_zero_iff`. -/
private def supportedSubsheafLift {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    M ⟶ (supportedSubsheafFunctor Z).obj N :=
  N.supportedKernelLift _ f
    ((comp_restrictAdjunction_unit_app_eq_zero_iff (Scheme.Opens.ι Z.compl) _).2 hf)

variable {Z} in
-- Not `simp`: `(supportedSubsheafι Z).app N` is not in `simp`-normal form.
@[reassoc]
private lemma supportedSubsheafLift_comp_supportedSubsheafι_app {M N : X.Modules} (f : M ⟶ N)
    (hf : (restrictFunctor (Scheme.Opens.ι Z.compl)).map f = 0) :
    supportedSubsheafLift f hf ≫ (supportedSubsheafι Z).app N = f :=
  N.supportedKernelLift_ι _ _ _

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
    Subsingleton (((restrictToClosedFunctor Z).obj M).presheaf.stalk x) := by
  let ε := (extendByZeroAdjunction Z.compl).counit.app M
  let π := (restrictToClosedπ Z).app M
  have hε : Function.Surjective (Hom.stalkₗ ε x) := by
    have := isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app (U := Z.compl) M hx
    dsimp only [stalkFunctor_obj, stalkFunctor_map] at this
    rw [Hom.coe_stalkₗ]
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).2
  have hπ := Hom.stalkₗ_surjective_of_epi π x
  have hzero (m) : Hom.stalkₗ π x (Hom.stalkₗ ε x m) = 0 := by
    have := congrArg (fun φ ↦ Hom.stalkₗ φ x m)
      (extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app Z M)
    rwa [Hom.stalkₗ_comp, Hom.stalkₗ_zero] at this
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨m, rfl⟩ := hπ y
  obtain ⟨n, rfl⟩ := hε m
  exact hzero n

/-- At a point of `Z`, the projection `M ⟶ M_Z` is bijective on stalks. -/
lemma restrictToClosedπ_app_stalkₗ_bijective (M : X.Modules) {x : X} (hx : x ∈ Z) :
    Function.Bijective (Hom.stalkₗ ((restrictToClosedπ Z).app M) x) := by
  have hS : (ShortComplex.mk _ _
      (extendByZeroAdjunction_counit_app_comp_restrictToClosedπ_app Z M)).Exact :=
    ShortComplex.exact_cokernel _
  have hex := exact_stalkₗ_of_exact hS x
  have h₀ := subsingleton_stalk_extendByZero Z.compl
    ((restrictFunctor (Scheme.Opens.ι Z.compl)).obj M) (fun h ↦ h hx)
  refine ⟨fun a b hab ↦ ?_, Hom.stalkₗ_surjective_of_epi _ x⟩
  rw [← sub_eq_zero, ← map_sub] at hab
  obtain ⟨c, hc⟩ := (hex _).1 hab
  rw [← sub_eq_zero, ← hc, @Subsingleton.elim _ h₀ c 0, map_zero]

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
    PreservesFiniteLimits (restrictToClosedFunctor Z) := by
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS ↦
    ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance S hS).1,
      have := hS.mono_f; inferInstance⟩

/-- `H_Z` preserves injective objects, as a right adjoint of the exact functor `M ↦ M_Z`. -/
instance supportedSubsheafFunctor_preservesInjectiveObjects :
    (supportedSubsheafFunctor Z).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (restrictToClosedAdjunction Z)

/-- `H_Z` sends K-injective complexes of `𝒪_X`-modules to K-injective complexes, as a right
adjoint of the exact functor `M ↦ M_Z`. -/
theorem isKInjective_supportedSubsheafFunctor_mapHomologicalComplex_obj
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((supportedSubsheafFunctor Z).mapHomologicalComplex (.up ℤ)).obj I) :=
  CochainComplex.isKInjective_map_of_adjunction (restrictToClosedAdjunction Z) I

variable [HasDerivedCategory.{w} X.Modules]

/-- **The derived adjunction for sections with supports.** On the derived category `D(𝒪_X)`, the
functor induced by the exact functor `M ↦ M_Z` is left adjoint to the total right derived functor
`RH_Z` of the functor of sections supported in `Z`. For a complex `K` supported in `Z` the
projection `K ⟶ K_Z` is an isomorphism, so `RH_Z` is right adjoint to the inclusion of the
complexes supported in `Z` (Stacks, Section 20.34 (0G6Y)). -/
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
    { exact := ShortComplex.exact_cokernel ((extendByZeroAdjunction Z.compl).counit.app (K.X n))
      mono_f := mono_extendByZeroAdjunction_counit_app Z.compl (K.X n)
      epi_g := inferInstanceAs (Epi ((restrictToClosedπ Z).app (K.X n))) }
  -- `j_! (K|_U)` is zero in `D(𝒪_X)`, as the extension by zero of `K|_U`.
  have hzero : IsZero (DerivedCategory.Q.obj S.X₁) :=
    ((extendByZero Z.compl).mapDerivedCategory.map_isZero
      (hK.of_iso
        ((restrictFunctor (Scheme.Opens.ι Z.compl)).mapDerivedCategoryFactors.app K).symm)).of_iso
      ((extendByZero Z.compl).mapDerivedCategoryFactors.app
        (((restrictFunctor (Scheme.Opens.ι Z.compl)).mapHomologicalComplex (.up ℤ)).obj K)).symm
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
  rw [restrictToClosedDerivedπ, NatTrans.comp_app, NatTrans.mapDerivedCategory_app_Q_obj]
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (φ := (NatTrans.mapHomologicalComplex (restrictToClosedπ Z) (.up ℤ)).app K)).2 this
  infer_instance

/-- **`RH_Z` is right adjoint to the inclusion of the complexes supported in `Z`.** For an object
`E` of `D(𝒪_X)` with zero restriction to the complement of `Z`, morphisms `E ⟶ RH_Z(N)` are
morphisms `E ⟶ N`. -/
def supportedDerivedHomEquiv [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]
    {E : DerivedCategory X.Modules}
    (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E))
    (N : DerivedCategory X.Modules) :
    (E ⟶ (supportedSubsheafFunctor Z).rightDerivedFunctor.obj N) ≃ (E ⟶ N) :=
  have := isIso_restrictToClosedDerivedπ_app Z hE
  ((restrictToClosedDerivedAdjunction Z).homEquiv E N).symm.trans
    (asIso ((restrictToClosedDerivedπ Z).app E)).symm.homFromEquiv

end AlgebraicGeometry.Scheme.Modules
