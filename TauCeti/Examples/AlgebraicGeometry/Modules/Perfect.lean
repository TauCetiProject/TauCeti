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
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Compact
import TauCeti.AlgebraicGeometry.Modules.Perfect.Support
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

On `Spec ℤ`, the cone of `p : 𝒪 ⟶ 𝒪` for `p ≠ 0` is a perfect object supported on `V(p)`, while `𝒪`
itself is perfect but not supported on `V(p)`.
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
  refine Set.infinite_univ.mono fun _ _ h ↦ not_isZero_unit (Spec (.of k)) ?_
  exact IsZero.of_full_of_faithful_of_isZero (singleFunctor _ 0) _ ((DQCoh _).ι.map_isZero h)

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
  apply not_isCompactForCoproducts_unit_of_disjoint_cover_of_infinite_nonempty_members U hcover
    hdisj
  exact Set.infinite_univ.mono fun _ _ ↦ inferInstance

/-- On `Spec ℤ`, the cone of a nonzero integer `p` on `𝒪` is perfect and supported on `V(p)`,
but `𝒪` is not supported on `V(p)`. -/
example [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] (p : ℤ) (hp : p ≠ 0) :
    let X := Spec (.of ℤ)
    let s : Γ(X, ⊤) := (Scheme.ΓSpecIso (.of ℤ)).inv p
    let O := (singleFunctor X.Modules 0).obj (𝟙_ X.Modules)
    (∃ (C : DerivedCategory X.Modules) (g : O ⟶ C) (h : C ⟶ O⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk ((singleFunctor X.Modules 0).map
        (globalSectionsSmul (𝟙_ X.Modules) s)) g h ∈ Pretriangulated.distinguishedTriangles ∧
      isPerfectSupportedOn (X.basicOpen s).compl C) ∧
    ¬ isPerfectSupportedOn (X.basicOpen s).compl O := by
  intro X s O
  obtain ⟨C, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    ((singleFunctor X.Modules 0).map (globalSectionsSmul (𝟙_ X.Modules) s))
  refine ⟨⟨C, g, h, hT, isPerfectSupportedOn_cone_globalSectionsSmul
    (isPerfect_singleFunctor_obj (isFiniteLocallyFree X).prop_unit 0) s hT⟩, fun hO ↦ ?_⟩
  -- Otherwise `V(p)` is all of `Spec ℤ`, so `p` is nilpotent.
  have hbot : X.basicOpen s = ⊥ := by
    rw [← TopologicalSpace.Opens.compl_compl (X.basicOpen s),
      (derivedSupportedOn_singleFunctor_unit_iff 0).1 (isPerfectSupportedOn_iff.1 hO).2]
    exact TopologicalSpace.Opens.ext Set.compl_univ
  rw [basicOpen_eq_of_affine] at hbot
  exact hp ((PrimeSpectrum.basicOpen_eq_bot_iff _).1 hbot).eq_zero

end

end AlgebraicGeometry.Scheme.Modules
