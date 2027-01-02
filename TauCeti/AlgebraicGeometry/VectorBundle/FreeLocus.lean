/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Biprod
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Local freeness at a point and on an affine open

Let `M` be a quasi-coherent sheaf on a scheme `X` and `V` an affine open of `X` whose sections
`Γ(M, V)` are finitely presented over `Γ(X, V)`. The sheaf `M` is finite locally free on some
neighbourhood of a point `x` of `V` exactly when the module `Γ(M, V)` is free at the prime of
`Γ(X, V)` corresponding to `x`, that is, when this prime lies in Mathlib's `Module.freeLocus`.
On a basic open `X.basicOpen a` of `V`, the sheaf `M` is finite locally free exactly when all the
primes of `Γ(X, V)` avoiding `a` lie in the free locus.

For a module `M` of finite presentation the same criterion can be read on stalks: `M` is finite
locally free if and only if every stalk of `M` is free. Consequently, on a scheme whose local rings
are principal ideal domains, submodules of finite locally free sheaves are finite locally free as
soon as they are of finite presentation.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_restrict_basicOpen_iff` and
  `AlgebraicGeometry.Scheme.Modules.exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus`: local
  freeness on basic opens and near a point, in terms of the free locus.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_free_stalk`: a module of finite
  presentation is finite locally free if and only if its stalks are free.
* `AlgebraicGeometry.Scheme.Modules.exists_isFiniteLocallyFree_restrict_iff_free_stalk`: the version
  near a point, and `AlgebraicGeometry.Scheme.Modules.eventually_free_stalk_and_finrank_stalk_eq`:
  the stalks near a free stalk are free of the same rank.
* `Scheme.Modules.isFiniteLocallyFree_of_isPushout_of_forall_isIso_stalkFunctor_map`: the pushout of
  two maps to finite locally free sheaves, one of which is an isomorphism on each stalk.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_mono`: submodules of finite locally free
  sheaves when the local rings are principal ideal domains.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry
open scoped Topology

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
  [Module.FinitePresentation Γ(X, V) Γ(M, V)]

include hV

/-- For a quasi-coherent sheaf `M` with finitely presented sections over an affine open `V`, the
restriction of `M` to the basic open `X.basicOpen a` of `V` is finite locally free if and only if
`Γ(M, V)` is free at all primes of `Γ(X, V)` not containing `a`. -/
theorem isFiniteLocallyFree_restrict_basicOpen_iff (a : Γ(X, V)) :
    isFiniteLocallyFree (X.basicOpen a).toScheme (M.restrict (X.basicOpen a).ι) ↔
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, V))) ⊆
        Module.freeLocus Γ(X, V) Γ(M, V) := by
  let D := X.basicOpen a
  have hD : IsAffineOpen D := hV.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hV.isLocalization_basicOpen a
  have := M.isLocalizedModule_basicOpenRestrict hV a
  let e := (IsLocalizedModule.isBaseChange (.powers a) Γ(X, D) (M.basicOpenRestrict a)).equiv
  have : Module.Finite Γ(X, D) Γ(M, D) := Module.Finite.equiv e
  rw [isFiniteLocallyFree_restrict_iff_pullback_fromSpec M hD,
    isFiniteLocallyFree_pullback_fromSpec_iff M hD, and_iff_right ‹_›]
  constructor <;> intro h
  · rw [Module.basicOpen_subset_freeLocus_iff]
    let L := Localization.Away a
    let : Algebra Γ(X, D) L := (IsLocalization.Away.lift a
      (IsLocalization.Away.algebraMap_isUnit (S := L) a)).toAlgebra
    have : IsScalarTower Γ(X, V) Γ(X, D) L := .of_algebraMap_eq fun r ↦
      (IsLocalization.Away.lift_eq a _ r).symm
    have : Module.Projective Γ(X, D) (Γ(X, D) ⊗[Γ(X, V)] Γ(M, V)) := .of_equiv e.symm
    exact Module.Projective.of_equiv
      ((AlgebraTensorModule.cancelBaseChange Γ(X, V) Γ(X, D) L L Γ(M, V)).trans
        (IsLocalizedModule.isBaseChange (.powers a) L
          (LocalizedModule.mkLinearMap (.powers a) Γ(M, V))).equiv)
  · have : Module.Projective Γ(X, D) (Γ(X, D) ⊗[Γ(X, V)] Γ(M, V)) := by
      rw [← Module.freeLocus_eq_univ_iff, Set.eq_univ_iff_forall]
      refine fun q ↦ Module.comap_freeLocus_le (h ?_)
      have : q.comap (algebraMap Γ(X, V) Γ(X, D)) ∈ Set.range _ := ⟨q, rfl⟩
      rwa [PrimeSpectrum.localization_away_comap_range Γ(X, D) a] at this
    exact .of_equiv e

/-- **Local freeness at a point.** Let `M` be a quasi-coherent sheaf with finitely presented
sections over an affine open `V`. Then `M` is finite locally free on some open neighbourhood of the
point of `V` corresponding to a prime `p` of `Γ(X, V)` if and only if `Γ(M, V)` is free at `p`. -/
theorem exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus (p : PrimeSpectrum Γ(X, V)) :
    (∃ U : X.Opens, hV.fromSpec p ∈ U ∧ isFiniteLocallyFree U.toScheme (M.restrict U.ι)) ↔
      p ∈ Module.freeLocus Γ(X, V) Γ(M, V) := by
  have hmem (a : Γ(X, V)) : hV.fromSpec p ∈ X.basicOpen a ↔ p ∈ PrimeSpectrum.basicOpen a := by
    rw [← hV.fromSpec_preimage_basicOpen]
    exact (hV.fromSpec.mem_preimage).symm
  constructor
  · rintro ⟨U, hpU, hU⟩
    -- Shrink the neighbourhood to a basic open of `V`.
    obtain ⟨_, ⟨a, rfl⟩, hpa, haU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (SetLike.mem_coe.2 hpU) (hV.fromSpec ⁻¹ᵁ U).isOpen
    have hle : X.basicOpen a ≤ U := by
      rw [← hV.fromSpec_image_basicOpen]
      exact (hV.fromSpec.image_mono haU).trans (hV.fromSpec.image_preimage_le U)
    refine (M.isFiniteLocallyFree_restrict_basicOpen_iff hV a).mp ?_ hpa
    have := isFiniteLocallyFree_pullback (X.homOfLE hle)
      ((isFiniteLocallyFree U.toScheme).prop_of_iso ((restrictFunctorIsoPullback U.ι).app M) hU)
    rw [← isFiniteLocallyFree_pullback_comp_iff, X.homOfLE_ι] at this
    exact (isFiniteLocallyFree _).prop_of_iso ((restrictFunctorIsoPullback _).app M).symm this
  · intro hp
    obtain ⟨_, ⟨a, rfl⟩, hpa, ha⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp
        Module.isOpen_freeLocus
    exact ⟨X.basicOpen a, (hmem a).mpr hpa,
      (M.isFiniteLocallyFree_restrict_basicOpen_iff hV a).mpr ha⟩

end Affine

variable {X : Scheme.{u}}

/-- **Local freeness at a stalk.** A module of finite presentation on a scheme is finite locally
free on some open neighbourhood of a point `x` if and only if its stalk at `x` is free. -/
theorem exists_isFiniteLocallyFree_restrict_iff_free_stalk (M : X.Modules)
    [M.IsFinitePresentation] (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ isFiniteLocallyFree U.toScheme (M.restrict U.ι)) ↔
      Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let y : V := ⟨x, hxV⟩
  have := M.finitePresentation_sections_of_isAffineOpen V hV
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  have := M.isScalarTower_sectionStalk y
  have := hV.isLocalization_stalk y
  have := M.isLocalizedModule_germₗ y hV
  have h := M.exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus hV (hV.primeIdealOf y)
  rw [hV.fromSpec_primeIdealOf] at h
  exact h.trans (Module.mem_freeLocus_of_isLocalization _ (X.presheaf.stalk (y : X))
    (M.presheaf.stalk (y : X)) (M.germₗ y))

/-- If a module of finite presentation on a scheme has a free stalk at `x`, then near `x` all its
stalks are free, of the same rank. -/
theorem eventually_free_stalk_and_finrank_stalk_eq (M : X.Modules) [M.IsFinitePresentation] (x : X)
    [Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x)] :
    ∀ᶠ y in 𝓝 x, Module.Free (X.presheaf.stalk y) (M.presheaf.stalk y) ∧
      Module.finrank (X.presheaf.stalk y) (M.presheaf.stalk y) =
        Module.finrank (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨U, hxU, hU⟩ := (M.exists_isFiniteLocallyFree_restrict_iff_free_stalk x).2 ‹_›
  -- `U.ι y` is by definition the point `y` of `X` (`Scheme.Opens.ι_apply`). The stalks at the two
  -- are identified here and at the end of the proof.
  have hfree (y : U) : Module.Free (X.presheaf.stalk (U.ι y)) (M.presheaf.stalk (U.ι y)) :=
    (M.exists_isFiniteLocallyFree_restrict_iff_free_stalk (U.ι y)).1 ⟨U, y.property, hU⟩
  let E : FiniteLocallyFreeSheaf U.toScheme := ⟨(pullback U.ι).obj M,
    (isFiniteLocallyFree _).prop_of_iso ((restrictFunctorIsoPullback U.ι).app M) hU⟩
  have hrank (y : U) : Module.finrank (X.presheaf.stalk (U.ι y)) (M.presheaf.stalk (U.ι y)) =
      E.rank y :=
    (finrank_stalk_pullback U.ι M y).symm.trans (E.finrank_stalk y)
  have hev : ∀ᶠ y : U in 𝓝 ⟨x, hxU⟩, E.rank y = E.rank ⟨x, hxU⟩ :=
    E.rank.isLocallyConstant.eventually_eq _
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hxU⟩, Filter.eventually_map]
  filter_upwards [hev] with y hy
  exact ⟨hfree y, (hrank y).trans (hy.trans (hrank ⟨x, hxU⟩).symm)⟩

/-- **Local freeness on stalks.** A module of finite presentation on a scheme is finite locally free
if and only if all its stalks are free. -/
theorem isFiniteLocallyFree_iff_forall_free_stalk (M : X.Modules) [M.IsFinitePresentation] :
    isFiniteLocallyFree X M ↔ ∀ x : X, Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  ⟨fun h x ↦ FiniteLocallyFreeSheaf.free_stalk ⟨M, h⟩ x,
    SheafOfModules.isFiniteLocallyFree_of_forall_free_stalk (R := X.sheaf) (M := M)⟩

/-- **Pushouts of vector bundles.** The pushout of two morphisms `M₁ ⟶ E₂` and `M₁ ⟶ E₃` from a
module of finite type to finite locally free sheaves is finite locally free if on the stalks at
every point one of the two morphisms is an isomorphism. -/
theorem isFiniteLocallyFree_of_isPushout_of_forall_isIso_stalkFunctor_map
    {M₁ M₄ : X.Modules} [M₁.IsFiniteType] {E₂ E₃ : FiniteLocallyFreeSheaf X} {t : M₁ ⟶ E₂.obj}
    {l : M₁ ⟶ E₃.obj} {r : E₂.obj ⟶ M₄} {b : E₃.obj ⟶ M₄} (sq : IsPushout t l r b)
    (h : ∀ x : X, IsIso ((stalkFunctor x).map t) ∨ IsIso ((stalkFunctor x).map l)) :
    isFiniteLocallyFree X M₄ := by
  have : M₄.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      ((cokernelIsCokernel _).coconePointUniqueUpToIso sq.isColimitCokernelCofork)
      (isFinitePresentation_cokernel (M := M₁) (N := E₂.obj ⊞ E₃.obj) sq.shortComplex.f)
  -- On each stalk one of the two maps is an isomorphism, hence so is the opposite side.
  have key {E : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ M₄) (x : X)
      (hφ : IsIso ((stalkFunctor x).map φ)) :
      Module.Free (X.presheaf.stalk x) (M₄.presheaf.stalk x) :=
    .of_equiv (LinearEquiv.ofBijective (φ.stalkₗ x)
      (φ.coe_stalkₗ x ▸ ConcreteCategory.bijective_of_isIso ((stalkFunctor x).map φ)))
  refine (isFiniteLocallyFree_iff_forall_free_stalk M₄).2 fun x ↦ ?_
  have sqx := sq.map (stalkFunctor x)
  obtain _ | _ := h x
  · exact key b x sqx.isIso_inr_of_isIso
  · exact key r x sqx.isIso_inl_of_isIso

/-- **Subsheaves of vector bundles over principal ideal local rings.** On a scheme whose local rings
are principal ideal domains, for instance a regular curve, a submodule of finite presentation of a
finite locally free sheaf is finite locally free. -/
theorem isFiniteLocallyFree_of_mono
    [∀ x : X, IsDomain (X.presheaf.stalk x)] [∀ x : X, IsPrincipalIdealRing (X.presheaf.stalk x)]
    {M E : X.Modules} [M.IsFinitePresentation] (hE : isFiniteLocallyFree X E) (f : M ⟶ E) [Mono f] :
    isFiniteLocallyFree X M := by
  refine (isFiniteLocallyFree_iff_forall_free_stalk M).2 fun x ↦ ?_
  have : Module.Free (X.presheaf.stalk x) (E.presheaf.stalk x) :=
    FiniteLocallyFreeSheaf.free_stalk ⟨E, hE⟩ x
  exact Module.Free.of_equiv
    (LinearEquiv.ofInjective (Hom.stalkₗ f x) (Hom.stalkₗ_injective_of_mono f x)).symm

end AlgebraicGeometry.Scheme.Modules
