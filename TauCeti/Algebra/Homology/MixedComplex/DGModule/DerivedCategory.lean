/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.CochainComplexHomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Derived.Basic
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.MixedComplex.DGModule.Equivalence

/-!
# The derived category of mixed complexes is that of the dual numbers

Let `R[ε]` be the differential graded algebra of dual numbers over a commutative ring `R`, with `ε`
in cohomological degree `-1` and zero differential. The `b`-homology of the mixed complex of a right
DG module `M` over `R[ε]` in degree `n` is the cohomology of `M` in degree `-n`. Hence the
equivalence `TauCeti.MixedComplex.dgModuleEquivalence` between right DG modules over `R[ε]` and
mixed complexes of `R`-modules preserves and reflects quasi-isomorphisms, and induces an equivalence
between the derived categories, the localizations at the quasi-isomorphisms.

## Main definitions

* `TauCeti.DGRightModuleCat.toMixedComplexHomologyEquiv`: the `b`-homology in degree `n` of
  `M.toMixedComplex` is the cohomology of `M` in degree `-n`.
* `TauCeti.DGRightModuleCat.toMixedComplexLocalizerMorphism`: the functor to mixed complexes, with
  the quasi-isomorphisms on both sides.
* `TauCeti.MixedComplex.DerivedCategory.dgModuleEquivalence`: the equivalence of derived categories.
* `TauCeti.MixedComplex.DerivedCategory.dgModuleEquivalenceFunctorFactors`: it is induced by the
  functor from DG modules to mixed complexes.

## Main results

* `TauCeti.DGRightModuleCat.toMixedComplexHomologyEquiv_homologyπ`: the identification of the
  homology sends the class of a cycle to the class of the same element.
* `TauCeti.DGRightModuleCat.quasiIso_toMixedComplexMap_iff`: a morphism of right DG modules is a
  quasi-isomorphism exactly when its morphism of mixed complexes is one.

## References

* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. 27 (1994), §4.
* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §2.2.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory DualNumber

namespace TauCeti

universe w u v

variable {R : Type u} [CommRing R]

namespace DGRightModuleCat

section Homology

variable (M : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R))

/-- The `b`-homology in degree `n` of the mixed complex of a right DG module `M` over the dual
numbers is the cohomology of `M` in degree `-n`. -/
noncomputable def toMixedComplexHomologyEquiv (n : ℤ) :
    M.toMixedComplex.complex.homology n ≃ₗ[R] M.isDGRightModule.cohomologyGrading (-n) :=
  (HomologicalComplex.homologyMapIso M.toMixedComplexComplexIso n ≪≫
    M.toCochainComplex.restrictionHomologyIsoOfSurjective _ neg_surjective n (-n)
      rfl).toLinearEquiv ≪≫ₗ M.isDGRightModule.toCochainComplexHomologyEquiv (-n)

/-- `toMixedComplexHomologyEquiv` is the composite of the regrading of the homology of the cochain
complex of `M` and of `TauCeti.IsDGRightModule.toCochainComplexHomologyEquiv`. For its values on
classes of cycles, see `TauCeti.DGRightModuleCat.toMixedComplexHomologyEquiv_homologyπ`. -/
theorem toMixedComplexHomologyEquiv_apply (n : ℤ) (x : M.toMixedComplex.complex.homology n) :
    M.toMixedComplexHomologyEquiv n x =
      M.isDGRightModule.toCochainComplexHomologyEquiv (-n)
        ((M.toCochainComplex.restrictionHomologyIsoOfSurjective ComplexShape.embeddingDownIntUpInt
          neg_surjective n (-n) rfl).hom.hom
            ((HomologicalComplex.homologyMap M.toMixedComplexComplexIso.hom n).hom x)) :=
  (rfl)

/-- The additive group of cycles of a right DG module over the dual numbers. This is
`Submodule.addCommGroup`, given explicitly because instance search does not find it here: for the
concrete algebra `R[ε]` it does not recover the ring structure on the cycles of the algebra from
their semiring structure. -/
noncomputable instance instAddCommGroupCycles : AddCommGroup M.isDGRightModule.cycles :=
  @Submodule.addCommGroup (isDGAlgebra_dualNumber R).cyclesᵐᵒᵖ M MulOpposite.instRing
    M.addCommGroup (IsDGAlgebra.instModuleOppositeCycles _) M.isDGRightModule.cycles

/-- The identification `toMixedComplexHomologyEquiv` sends the class of a `b`-cycle to the class of
the same element of `M`. -/
@[simp]
theorem toMixedComplexHomologyEquiv_homologyπ (n : ℤ) (z : M.toMixedComplex.complex.cycles n) :
    (M.toMixedComplexHomologyEquiv n (M.toMixedComplex.complex.homologyπ n z) :
        M.isDGRightModule.Cohomology) =
      Submodule.Quotient.mk ⟨M.toMixedComplexXEquiv n (M.toMixedComplex.complex.iCycles n z),
        M.isDGRightModule.mem_cycles.2 ((M.toMixedComplex_d_eq_zero_iff (sub_add_cancel n 1) _).1
          (HomologicalComplex.moduleCat_d_iCycles_apply _ n _ z))⟩ := by
  let w := (HomologicalComplex.cyclesMap M.toMixedComplexComplexIso.hom n).hom z
  have hπ := congrArg (fun φ ↦ φ.hom w)
    (M.toCochainComplex.homologyπ_restrictionHomologyIsoOfSurjective_hom
      ComplexShape.embeddingDownIntUpInt neg_surjective n (-n) rfl)
  have hi := congrArg (fun φ ↦ φ.hom w)
    (M.toCochainComplex.restrictionCyclesIsoOfSurjective_hom_iCycles
      ComplexShape.embeddingDownIntUpInt neg_surjective n (-n) rfl)
  have hw := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ n
    M.toMixedComplexComplexIso.hom z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ hi
  rw [toMixedComplexHomologyEquiv_apply, HomologicalComplex.moduleCat_homologyMap_homologyπ, hπ,
    IsDGRightModule.toCochainComplexHomologyEquiv_homologyπ]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- `restrictionXIso` at `rfl` is `eqToIso rfl`, the identity, so `hi` and `hw` compose.
  have h := (congrArg (gradedCochainComplexXEquiv (-n)) (hi.trans hw)).trans
    (M.gradedCochainComplexXEquiv_toMixedComplexComplexIso_hom n _)
  exact congrArg (fun y : M.grading (-n) ↦ (y : M)) h

/-- The inverse of `toMixedComplexHomologyEquiv` takes the class of a homogeneous cycle of `M` to
the class of the same element in the `b`-homology. -/
@[simp]
theorem toMixedComplexHomologyEquiv_symm_mk (n : ℤ) (z : M.isDGRightModule.cycles)
    (hz : (z : M) ∈ M.grading (-n)) :
    (M.toMixedComplexHomologyEquiv n).symm
        ⟨Submodule.Quotient.mk z, M.isDGRightModule.quotientMk_mem_cohomologyGrading hz⟩ =
      M.toMixedComplex.complex.homologyπ n
        (M.toMixedComplex.complex.moduleCatCyclesMk ((M.toMixedComplexXEquiv n).symm ⟨z, hz⟩)
          (n - 1) (by simp) ((M.toMixedComplex_d_eq_zero_iff (sub_add_cancel n 1) _).2 (by
            rw [LinearEquiv.apply_symm_apply]
            exact M.isDGRightModule.mem_cycles.1 z.property))) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [toMixedComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

variable {M} {N : DGRightModuleCat.{u, u, v} (isDGAlgebra_dualNumber R)}

/-- The identification of the `b`-homology with the cohomology is natural. -/
@[simp]
theorem toMixedComplexHomologyEquiv_homologyMap (f : M ⟶ N) (n : ℤ)
    (x : M.toMixedComplex.complex.homology n) :
    N.toMixedComplexHomologyEquiv n
        ((HomologicalComplex.homologyMap (toMixedComplexMap f).hom n).hom x) =
      DGRightModuleHom.cohomologyGradingMap f (-n) (M.toMixedComplexHomologyEquiv n x) := by
  have h₁ := congrArg (fun φ ↦ φ.hom x) (HomologicalComplex.homologyMap_comp
    (toMixedComplexMap f).hom N.toMixedComplexComplexIso.hom n)
  rw [toMixedComplexMap_hom_comp_toMixedComplexComplexIso_hom,
    HomologicalComplex.homologyMap_comp] at h₁
  have h₂ := congrArg (fun φ ↦ φ.hom
      ((HomologicalComplex.homologyMap M.toMixedComplexComplexIso.hom n).hom x))
    (HomologicalComplex.homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom
      ComplexShape.embeddingDownIntUpInt neg_surjective (toCochainMap f) n (-n) rfl)
  have h₃ := IsDGRightModule.toCochainComplexHomologyEquiv_homologyMap M.isDGRightModule
    (hN := N.isDGRightModule) f (-n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁ h₂
  rw [toMixedComplexHomologyEquiv_apply, toMixedComplexHomologyEquiv_apply, ← h₁, h₂, ← h₃]

/-- A morphism of right DG modules over the dual numbers is a quasi-isomorphism exactly when its
morphism of mixed complexes is one. -/
theorem quasiIso_toMixedComplexMap_iff (f : M ⟶ N) :
    MixedComplex.quasiIso _ (toMixedComplexMap f) ↔ IsQuasiIso f := by
  rw [MixedComplex.mem_quasiIso_iff, ← quasiIso_toCochainMap_iff,
    ← HomologicalComplex.quasiIso_restrictionMap_iff_of_surjective
      ComplexShape.embeddingDownIntUpInt neg_surjective,
    ← quasiIso_iff_comp_right _ N.toMixedComplexComplexIso.hom,
    toMixedComplexMap_hom_comp_toMixedComplexComplexIso_hom, quasiIso_iff_comp_left]

end Homology

/-- The functor from right DG modules over the dual numbers to mixed complexes preserves and
reflects quasi-isomorphisms. -/
theorem quasiIsos_eq_inverseImage_quasiIso :
    quasiIsos (isDGAlgebra_dualNumber R) =
      (MixedComplex.quasiIso (ModuleCat.{v} R)).inverseImage (toMixedComplexFunctor R) := by
  ext M N f
  exact (quasiIsos_iff f).trans (quasiIso_toMixedComplexMap_iff f).symm

variable (R) in
/-- The functor from right DG modules over the dual numbers to mixed complexes, with the
quasi-isomorphisms on both sides. -/
noncomputable abbrev toMixedComplexLocalizerMorphism :
    LocalizerMorphism (quasiIsos.{u, u, v} (isDGAlgebra_dualNumber R))
      (MixedComplex.quasiIso (ModuleCat.{v} R)) :=
  .ofEq quasiIsos_eq_inverseImage_quasiIso

instance : (toMixedComplexLocalizerMorphism.{u, v} R).IsInduced where
  inverseImage_eq := quasiIsos_eq_inverseImage_quasiIso.symm

instance : (toMixedComplexLocalizerMorphism.{u, v} R).functor.IsEquivalence :=
  inferInstanceAs (toMixedComplexFunctor.{u, v} R).IsEquivalence

instance : (toMixedComplexLocalizerMorphism.{u, v} R).IsLocalizedEquivalence :=
  LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

end DGRightModuleCat

namespace MixedComplex.DerivedCategory

variable [(quasiIso (ModuleCat.{v} R)).HasLocalization.{w}]

variable (R) in
/-- **The derived category of mixed complexes of modules over `R` is the derived category of the
dual numbers `R[ε]`**, with `ε` in cohomological degree `-1` and zero differential. It is induced by
the equivalence `TauCeti.MixedComplex.dgModuleEquivalence`, through
`TauCeti.MixedComplex.DerivedCategory.dgModuleEquivalenceFunctorFactors`. -/
noncomputable def dgModuleEquivalence :
    DGRightModuleCat.DerivedCategory.{u, u, v} (isDGAlgebra_dualNumber R) ≌
      DerivedCategory.{w} (ModuleCat.{v} R) :=
  ((DGRightModuleCat.toMixedComplexLocalizerMorphism R).localizedFunctor
    (DGRightModuleCat.DerivedCategory.Q _) (Q _)).asEquivalence

variable (R) in
/-- The equivalence of derived categories is induced by that of DG modules and mixed complexes. -/
noncomputable def dgModuleEquivalenceFunctorFactors :
    DGRightModuleCat.DerivedCategory.Q (isDGAlgebra_dualNumber R) ⋙
        (dgModuleEquivalence.{w, u, v} R).functor ≅
      DGRightModuleCat.toMixedComplexFunctor R ⋙ Q (ModuleCat.{v} R) :=
  Localization.Lifting.iso (DGRightModuleCat.DerivedCategory.Q _) (DGRightModuleCat.quasiIsos _)
    ((DGRightModuleCat.toMixedComplexLocalizerMorphism R).functor ⋙ Q _)
    ((DGRightModuleCat.toMixedComplexLocalizerMorphism R).localizedFunctor
      (DGRightModuleCat.DerivedCategory.Q _) (Q _))

end MixedComplex.DerivedCategory

end TauCeti
