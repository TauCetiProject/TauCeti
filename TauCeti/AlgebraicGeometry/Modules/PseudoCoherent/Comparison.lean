/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FiniteLevel

import TauCeti.Algebra.Homology.ModuleCat.FiniteFreeResolution.MappingCone
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.BoundedAbove
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Cohomology
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Retract
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Single

/-!
# Pseudo-coherence is `m`-pseudo-coherence for every `m`

An object `E` of the derived category `D(𝒪_X)` of a scheme `X` is pseudo-coherent
(`TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex`) when it is locally represented
by a bounded above complex of free modules of finite rank, and `m`-pseudo-coherent
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE X m`) when it is locally approximated by a
strictly perfect complex in degrees `≥ m`. We prove that `E` is pseudo-coherent exactly when it is
`m`-pseudo-coherent for every integer `m`
(`TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE`).
This reconciles the definition of Stacks, Section 36.10, with Stacks, Definition 20.47.1, where
pseudo-coherence is defined as `m`-pseudo-coherence for all `m`.

The content is that the approximations for different `m`, which live on neighbourhoods depending on
`m`, can be replaced by a single complex on a single neighbourhood. We may take `X = Spec A`. Then
`E` is bounded above, since it is so near every point and `X` is quasi-compact. As its cohomology is
quasi-coherent, `E` is the sheafification `M~` of a complex `M` of `A`-modules. A complex of finite
free `A`-modules mapping quasi-isomorphically to `M` is built one degree at a time
(`CochainComplex.exists_quasiIso_finite_free_of_finite_homology_mappingCone`): the step asks that,
for a map `φ : P ⟶ M` from a bounded above complex of finite free modules whose cone `C` is exact
above `n`, the module `Hⁿ(C)` be finitely generated. By the triangle rule `C~` is
`n`-pseudo-coherent, so its top cohomology sheaf `Hⁿ(C)~` is of finite type.

Consequently the closure properties known at each finite level pass to pseudo-coherent complexes:
they form a triangulated subcategory of `D(𝒪_X)` closed under direct summands.

## References

* [The Stacks Project, Definition 20.47.1](https://stacks.math.columbia.edu/tag/08CB).
* [The Stacks Project, Section 36.10](https://stacks.math.columbia.edu/tag/08E4), in particular
  Lemma 36.10.2 (Tag 08E7), which compares pseudo-coherence on `Spec A` with pseudo-coherence of
  complexes of `A`-modules.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Section 2.2.
-/

public section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry Scheme.Modules

universe w u

namespace TauCeti.AlgebraicGeometry.PseudoCoherence

open Coherent

/-- **The affine case.** On `Spec A`, an object which is `m`-pseudo-coherent for every `m` is
pseudo-coherent. -/
private theorem isPseudoCoherentComplex_of_forall_isPseudoCoherentGE {A : CommRingCat.{u}}
    [HasDerivedCategory.{w} (Spec A).Modules] {E : DerivedCategory (Spec A).Modules}
    (hE : ∀ m, isPseudoCoherentGE (Spec A) m E) : IsPseudoCoherentComplex E := by
  -- `Spec A` is quasi-compact, so `E` is bounded above.
  obtain ⟨b, _⟩ := (exists_isLE_derivedCategory_iff_forall_exists_derivedRestrict E).2
    (exists_isLE_derivedRestrict_of_isPseudoCoherentGE (hE 0))
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let F := (tilde.functor A).mapDerivedCategory
  -- The cohomology of `E` is quasi-coherent, so `E` is `M~` for a complex `M` of `A`-modules.
  obtain ⟨M', ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff E).2
    (DQCoh.mem_iff.2 fun i ↦ isQuasicoherent_homology_of_isPseudoCoherentGE (hE (i - 1))
      (sub_one_lt i))
  let M := Q.objPreimage M'
  let eM : F.obj (Q.obj M) ≅ E := F.mapIso (Q.objObjPreimageIso M') ≪≫ e
  let eH (K : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
      (homologyFunctor _ i).obj (F.obj (Q.obj K)) ≅ tilde (K.homology i) :=
    ((tilde.functor A).mapDerivedCategoryCompHomologyFunctorIso i).app (Q.obj K) ≪≫
      (tilde.functor A).mapIso ((homologyFunctorFactors _ i).app K)
  have hP (P : CochainComplex (ModuleCat.{u} A) ℤ) [P.IsStrictlyLE b]
      (hfree : ∀ i, Module.Free A (P.X i) ∧ Module.Finite A (P.X i)) :
      IsPseudoCoherentComplex (F.obj (Q.obj P)) :=
    (P.isPseudoCoherentComplex_Q_obj_tilde_of_finite_free b hfree).of_iso
      ((tilde.functor A).mapDerivedCategoryFactors.app P).symm
  have hM (i : ℤ) (hi : b < i) : IsZero (M.homology i) :=
    (tilde.functor A).isZero_of_isZero_obj <|
      ((E.isZero_of_isLE b i hi).of_iso ((homologyFunctor _ i).mapIso eM)).of_iso (eH M i).symm
  -- The cone of an approximation `φ` is `n`-pseudo-coherent and has no cohomology above `n`.
  obtain ⟨P, φ, _, _, hfree⟩ :=
    M.exists_quasiIso_finite_free_of_finite_homology_mappingCone b hM fun n P φ _ hfree hφ ↦ by
      have hcone : isPseudoCoherentGE (Spec A) n (F.obj (Q.obj (CochainComplex.mappingCone φ))) :=
        isPseudoCoherentGE_obj₃
          (F.map_distinguished _ (mappingCone_triangle_distinguished φ))
          ((hP P hfree).isPseudoCoherentGE (n + 1))
          ((isPseudoCoherentGE (Spec A) n).prop_of_iso eM.symm (hE n))
      have : (F.obj (Q.obj (CochainComplex.mappingCone φ))).IsLE n :=
        (isLE_iff _ _).2 fun i hi ↦ ((tilde.functor A).map_isZero
          ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hφ i hi))).of_iso (eH _ i)
      have := isFiniteType_homology_of_isPseudoCoherentGE hcone
      exact (ModuleCat.isFiniteType_tilde_iff _).1 (isFiniteType_of_epi (eH _ n).hom)
  exact (hP P hfree).of_iso (F.mapIso (asIso (Q.map φ)) ≪≫ eM)

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- **Pseudo-coherence is `m`-pseudo-coherence for every `m`** (Stacks, Definition 20.47.1,
Tag 08CB). An object of `D(𝒪_X)` is locally represented by a bounded above complex of free modules
of finite rank exactly when it is `m`-pseudo-coherent for every integer `m`. -/
theorem isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE {E : DerivedCategory X.Modules} :
    IsPseudoCoherentComplex E ↔ ∀ m, isPseudoCoherentGE X m E := by
  refine ⟨fun h m ↦ h.isPseudoCoherentGE m, fun h ↦ ?_⟩
  let (V : X.affineOpens) : HasDerivedCategory V.val.toScheme.Modules :=
    HasDerivedCategory.standard _
  refine (isPseudoCoherentComplex_iff_of_isOpenCover (U := fun V : X.affineOpens ↦ V.val)
    (.mk (iSup_affineOpens_eq_top X))).2 fun V ↦ ?_
  let := HasDerivedCategory.standard (Spec Γ(X, V.val)).Modules
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  exact ((isPseudoCoherentComplex_of_forall_isPseudoCoherentGE fun m ↦
    isPseudoCoherentGE_derivedRestrict V.property.fromSpec (h m)).restrict
      V.property.isoSpec.hom).of_iso
        ((Scheme.Hom.derivedRestrictComp _ _ _ V.property.isoSpec_hom_fromSpec).app E)

/-- A sheaf of modules is pseudo-coherent exactly when, placed in any one degree `n`, it is
`m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherent_iff_forall_isPseudoCoherentGE (F : X.Modules) (n : ℤ) :
    F.IsPseudoCoherent ↔ ∀ m, isPseudoCoherentGE X m ((singleFunctor _ n).obj F) :=
  (isPseudoCoherentComplex_singleFunctor_obj_iff F n).symm.trans
    isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE

/-- The pseudo-coherent objects form a triangulated subcategory of `D(𝒪_X)`: they contain zero and
are closed under shifts and extensions, hence under cones. -/
instance : ObjectProperty.IsTriangulated (IsPseudoCoherentComplex (X := X)) where
  exists_zero := ⟨_, Q.map_isZero (isZero_zero _), .of_isZero (Q.map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun _ h ↦ h.shift a⟩
  ext₂' _ hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ <|
    isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.2 fun m ↦
      isPseudoCoherentGE_obj₂ hT (h₁.isPseudoCoherentGE m) (h₃.isPseudoCoherentGE m)

/-- A direct summand in `D(𝒪_X)` of a pseudo-coherent object is pseudo-coherent. -/
instance : ObjectProperty.IsStableUnderRetracts (IsPseudoCoherentComplex (X := X)) where
  of_retract r h := isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.2 fun m ↦
    isPseudoCoherentGE_of_retract (h.isPseudoCoherentGE m) r

end TauCeti.AlgebraicGeometry.PseudoCoherence
