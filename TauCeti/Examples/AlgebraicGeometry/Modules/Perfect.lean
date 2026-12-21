/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.LocalRing
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Examples.AlgebraicGeometry.Modules.StrictlyPerfect
import TauCeti.AlgebraicGeometry.Modules.Perfect.Compact
import TauCeti.AlgebraicGeometry.Modules.Clopen
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Modules.Unit

/-!
# Examples of perfect complexes on schemes

The zero complex and the structure sheaf `𝒪_X` in degree zero are perfect.

The identity cone of `nonposStructureComplex X`, the complex with `𝒪_X` in every nonpositive
degree and zero differentials, is contractible, hence zero in `D(𝒪_X)` and perfect. On a nonempty
scheme, for instance the spectrum of a field, it is unbounded, so it is not strictly perfect:
perfectness, unlike strict perfectness, is invariant under quasi-isomorphism.

On the empty scheme every complex and every object of the derived category is perfect.

On the spectrum of a field `K`, the perfect objects are the derived tildes of the objects of
`D(K)` with finite-dimensional total cohomology. So the countable sum of copies of `K` in degree
zero is not perfect, as its cohomology in degree zero is infinite-dimensional.

On an affine scheme `𝒪_X` in degree zero is compact in `D_QCoh(𝒪_X)`. On the spectrum of a field
the countable sum of copies of `𝒪` in degree zero lies in `D_QCoh` and is not compact there.
On a countably infinite disjoint union of spectra of a field the structure sheaf is perfect but
not compact, since it is the coproduct of the nonzero sheaves supported on its components.
-/

open CategoryTheory Limits ZeroObject MonoidalCategory DerivedCategory AlgebraicGeometry
  TauCeti TauCeti.AlgebraicGeometry.Coherent

namespace AlgebraicGeometry.Scheme.Modules

universe w w' u

noncomputable section

/-- The zero complex is perfect. -/
example (X : Scheme.{u}) : isPerfectComplex X 0 :=
  isStrictlyPerfect_le_isPerfectComplex X _ (isStrictlyPerfect_zero X)

/-- `𝒪_X` in degree zero is perfect in `D(𝒪_X)`. -/
example (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    isPerfect X ((singleFunctor X.Modules 0).obj (𝟙_ X.Modules)) :=
  isPerfect_singleFunctor_obj (isFiniteLocallyFree X).prop_unit 0

/-- The identity cone of `nonposStructureComplex X` is perfect: it is contractible, so its image
in `D(𝒪_X)` is zero. -/
public theorem isPerfectComplex_mappingCone_id_nonposStructureComplex (X : Scheme.{u}) :
    isPerfectComplex X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) := by
  let := HasDerivedCategory.standard X.Modules
  refine (isPerfect_Q_obj_iff _).1 ((isPerfect X).prop_of_isZero ?_)
  rw [IsZero.iff_id_eq_zero, ← Q.map_id, ← Q.map_zero]
  exact Q_map_eq_of_homotopy X.Modules (CochainComplex.mappingCone.homotopyToZeroOfId _)

/-- On a nonempty scheme, the identity cone of `nonposStructureComplex X` is perfect but not
strictly perfect. -/
example (X : Scheme.{u}) [Nonempty X] :
    isPerfectComplex X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) ∧
      ¬ isStrictlyPerfect X (CochainComplex.mappingCone (𝟙 (nonposStructureComplex X))) :=
  ⟨isPerfectComplex_mappingCone_id_nonposStructureComplex X,
    not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex X⟩

/-- The same holds on the spectrum of a field. -/
example (k : Type u) [Field k] :
    isPerfectComplex (Spec (.of k))
        (CochainComplex.mappingCone (𝟙 (nonposStructureComplex (Spec (.of k))))) ∧
      ¬ isStrictlyPerfect (Spec (.of k))
        (CochainComplex.mappingCone (𝟙 (nonposStructureComplex (Spec (.of k))))) :=
  ⟨isPerfectComplex_mappingCone_id_nonposStructureComplex _,
    not_isStrictlyPerfect_mappingCone_id_nonposStructureComplex _⟩

/-- On the empty scheme every complex is perfect. -/
example (K : CochainComplex (∅ : Scheme.{u}).Modules ℤ) : isPerfectComplex ∅ K :=
  isStrictlyPerfect_le_isPerfectComplex _ K (isStrictlyPerfect_of_isEmpty K)

/-- On the empty scheme every object of the derived category is perfect. -/
example [HasDerivedCategory.{w} (∅ : Scheme.{u}).Modules]
    (E : DerivedCategory (∅ : Scheme.{u}).Modules) : isPerfect ∅ E :=
  (isPerfect_iff E).2 fun x ↦ isEmptyElim x

/-- On the spectrum of a field `K`, the perfect objects are the derived tildes of the objects of
`D(K)` with finite-dimensional total cohomology. -/
example {K : CommRingCat.{u}} (hK : IsField K) [HasDerivedCategory.{w} (Spec K).Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} K)] (E : DerivedCategory (Spec K).Modules) :
    isPerfect (Spec K) E ↔ ∃ M : DerivedCategory (ModuleCat.{u} K),
      ((∀ n : ℤ, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) n).obj M)) ∧
        {n : ℤ | ¬ IsZero ((homologyFunctor (ModuleCat.{u} K) n).obj M)}.Finite) ∧
      Nonempty ((tilde.functor K).mapDerivedCategory.obj M ≅ E) := by
  let := hK.toField
  simp only [isPerfect_spec_iff_exists_isPerfect_of_isLocalRing,
    TauCeti.DerivedDeRham.isPerfect_iff_of_isSemisimpleRing]

/-- On the spectrum of a field `K`, the countable sum of copies of `K` in degree zero is not
perfect: its cohomology in degree zero is not finite-dimensional. -/
example {K : CommRingCat.{u}} (hK : IsField K) [HasDerivedCategory.{w} (Spec K).Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} K)] :
    ¬ isPerfect (Spec K) ((tilde.functor K).mapDerivedCategory.obj
      ((singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K (ℕ →₀ K)))) := by
  let := hK.toField
  rw [isPerfect_mapDerivedCategory_tilde_obj_iff_of_isField hK]
  rintro ⟨hfin, -⟩
  let e : (homologyFunctor (ModuleCat.{u} K) 0).obj
      ((singleFunctor (ModuleCat.{u} K) 0).obj (.of K (ℕ →₀ K))) ≅ .of K (ℕ →₀ K) :=
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} K) 0).app _
  have := hfin 0
  have : Module.Finite K (ℕ →₀ K) := Module.Finite.equiv e.toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ K (ℕ →₀ K))
  exact not_finite ℕ

/-- On an affine scheme, `𝒪_X` in degree zero is compact in `D_QCoh(𝒪_X)`. -/
example (X : Scheme.{u}) [IsAffine X] [HasDerivedCategory.{u} X.Modules] :
    IsCompactForCoproducts (⟨(singleFunctor X.Modules 0).obj (𝟙_ X.Modules),
      (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ : (DQCoh X).FullSubcategory) :=
  isCompactForCoproducts_of_isPerfect
    (isPerfect_singleFunctor_obj (isFiniteLocallyFree X).prop_unit 0)

/-- On the spectrum of a field, the countable sum of copies of `𝒪` in degree zero, a coproduct in
`D_QCoh`, is not compact: it has infinitely many nonzero summands. -/
example (k : Type u) [Field k] [HasDerivedCategory.{u} (Spec (.of k)).Modules] :
    ¬ IsCompactForCoproducts (∐ fun _ : ULift.{u} ℕ ↦
      (⟨(singleFunctor _ 0).obj (SheafOfModules.unit (Spec (.of k)).ringCatSheaf),
        (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ :
          (DQCoh (Spec (.of k))).FullSubcategory)) := by
  refine not_isCompactForCoproducts_sigma _ ?_
  have hk : ¬ IsZero (ModuleCat.of k k) := by
    rw [ModuleCat.isZero_of_iff_subsingleton]
    exact not_subsingleton k
  refine Set.infinite_univ.mono fun _ _ h ↦ hk ?_
  -- The summand is `𝒪 = k~` in degree zero, whose cohomology in degree zero is `k~`.
  have h₁ := ((homologyFunctor _ 0).map_isZero ((DQCoh _).ι.map_isZero h)).of_iso
    ((singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  have h₂ : IsZero ((tilde.functor (CommRingCat.of k)).obj (ModuleCat.of k k)) :=
    h₁.of_iso tildeSelf
  rw [IsZero.iff_id_eq_zero]
  refine (tilde.fullyFaithfulFunctor (R := CommRingCat.of k)).map_injective ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact h₂.eq_of_src _ _

open TauCeti.AlgebraicGeometry.Scheme.Modules in
open scoped Function in
/-- On an infinite disjoint open cover by nonempty opens, the structure sheaf is not compact in
`D_QCoh`: it is the coproduct of its nonzero components, each supported on a single open. -/
private theorem not_compact_unit_of_infinite_disjoint_cover {X : Scheme.{u}}
    [HasDerivedCategory.{u} X.Modules] {J : Type u} (U : J → X.Opens)
    (hcover : ⨆ j, U j = ⊤) (hdisj : Pairwise (Disjoint on U))
    (hinfinite : Set.Infinite {j | Nonempty (U j).toScheme}) :
    ¬ IsCompactForCoproducts (⟨(singleFunctor X.Modules 0).obj (unit X),
      (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ : (DQCoh X).FullSubcategory) := by
  classical
  let M := unit X
  let R (i : J) := restrictFunctor (U i).ι
  let F (i : J) := (pushforward (U i).ι).obj ((R i).obj M)
  have hqc (i : J) : (F i).IsQuasicoherent := by
    refine ((F i).isQuasicoherent_iff_of_iSup_eq_top U hcover).2 fun j ↦ ?_
    by_cases h : i = j
    · subst j
      exact (SheafOfModules.isQuasicoherent (U i).toScheme.ringCatSheaf).prop_of_iso
        (asIso ((restrictAdjunction (U i).ι).counit.app ((R i).obj M))).symm
        ((SheafOfModules.isQuasicoherent (U i).toScheme.ringCatSheaf).prop_of_iso
          (restrictUnitIso (U i).ι).symm (inferInstance : (unit (U i).toScheme).IsQuasicoherent))
    · exact (SheafOfModules.isQuasicoherent (U j).toScheme.ringCatSheaf).prop_of_isZero
        ((isZero_restrict_iff (F i) (U j)).2 fun V hV ↦
          subsingleton_sections_pushforward_of_disjoint _ ((hdisj h).symm.mono_left hV))
  let S := singleFunctor X.Modules 0
  have : PreservesColimitsOfShape (Discrete J) S :=
    preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ X.Modules 0).symm
  let K (i : J) : (DQCoh X).FullSubcategory :=
    ⟨S.obj (F i), (DQCoh.singleFunctor_obj_mem_iff _ 0).2 (hqc i)⟩
  let e : (DQCoh X).ι.obj (∐ K) ≅ S.obj M :=
    PreservesCoproduct.iso (DQCoh X).ι K ≪≫ (PreservesCoproduct.iso S F).symm ≪≫
      S.mapIso (clopenCoverCoproductIso U hcover hdisj M).symm
  let e' : (∐ K) ≅ (⟨S.obj M, (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ :
      (DQCoh X).FullSubcategory) := (DQCoh X).fullyFaithfulι.preimageIso e
  intro h
  apply not_isCompactForCoproducts_sigma K _ (h.of_iso e'.symm)
  refine hinfinite.mono fun i hi hzero ↦ ?_
  have : Nonempty (U i).toScheme := hi
  have hF := IsZero.of_full_of_faithful_of_isZero S (F i) ((DQCoh X).ι.map_isZero hzero)
  have hM := ((R i).map_isZero hF).of_iso
    (asIso ((restrictAdjunction (U i).ι).counit.app ((R i).obj M))).symm
  exact not_isZero_unit (U i).toScheme (hM.of_iso (restrictUnitIso (U i).ι).symm)

open scoped Function in
/-- A countable disjoint union of spectra of a field has a perfect, noncompact structure sheaf. -/
example (k : Type u) [Field k] :
    let X := ∐ fun _ : ULift.{u} ℕ ↦ Spec (.of k)
    letI := IsGrothendieckAbelian.hasDerivedCategory X.Modules
    isPerfect X ((singleFunctor X.Modules 0).obj (unit X)) ∧
      ¬ IsCompactForCoproducts (⟨(singleFunctor X.Modules 0).obj (unit X),
        (DQCoh.singleFunctor_obj_mem_iff _ 0).2 inferInstance⟩ : (DQCoh X).FullSubcategory) := by
  dsimp only
  refine ⟨isPerfect_singleFunctor_obj (isFiniteLocallyFree _).prop_unit 0, ?_⟩
  let g := fun _ : ULift.{u} ℕ ↦ Spec (CommRingCat.of k)
  let U (i : ULift.{u} ℕ) := (Sigma.ι g i).opensRange
  have hcover : ⨆ i, U i = ⊤ := (sigmaOpenCover g).iSup_opensRange
  have hdisj : Pairwise (Disjoint on U) := fun _ _ h ↦ disjoint_opensRange_sigmaι g _ _ h
  let (i : ULift.{u} ℕ) : Nonempty (U i).toScheme :=
    ⟨(Sigma.ι g i).isoOpensRange.hom (Classical.arbitrary (Spec (.of k)))⟩
  apply not_compact_unit_of_infinite_disjoint_cover U hcover hdisj
  exact Set.infinite_univ.mono fun _ _ ↦ inferInstance

end

end AlgebraicGeometry.Scheme.Modules
