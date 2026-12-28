/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FiniteLevel

import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Module.PseudoCoherent.Homology
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Cohomology sheaves of `m`-pseudo-coherent objects

Let `E` be an `m`-pseudo-coherent object of the derived category `D(𝒪_X)` of a scheme `X`
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE`). This file describes the cohomology sheaves
of `E` in the degrees controlled by the condition, and recovers the condition from them.

Locally `E` receives a map from a strictly perfect complex `P` which is an isomorphism on cohomology
above `m` and an epimorphism in degree `m`. So `Hⁱ(E)` is quasi-coherent for `i > m`. If `E` has no
cohomology above `m`, then `P` is exact above `m`, so on an affine open the module of cycles of `P`
in degree `m` is finitely generated, and `Hᵐ(E)` is of finite type.

For a sheaf `M` placed in degree `n` this gives a description of the first two levels: `M[-n]` is
`n`-pseudo-coherent exactly when `M` is of finite type, and `(n - 1)`-pseudo-coherent exactly when
`M` is of finite presentation. For the second one, present `M` locally as a quotient of a free
module of finite rank; the triangle rule turns the condition on `M` into the first one for the
kernel.

Finally, truncation triangles reduce an object which is bounded above to its cohomology sheaves.

## Main results

* `isQuasicoherent_homology_of_isPseudoCoherentGE`: if `E` is `m`-pseudo-coherent, `Hⁱ(E)` is
  quasi-coherent for `i > m`.
* `isFiniteType_homology_of_isPseudoCoherentGE`: if moreover `E` has no cohomology above `m`, then
  `Hᵐ(E)` is of finite type. Conversely such an `E` is `m`-pseudo-coherent when `Hᵐ(E)` is of finite
  type (`isPseudoCoherentGE_iff_isFiniteType_homology`).
* `isFinitePresentation_homology_of_isPseudoCoherentGE`: if `E` is `m`-pseudo-coherent and has no
  cohomology above `m + 1`, then `Hᵐ⁺¹(E)` is of finite presentation.
* `isPseudoCoherentGE_singleFunctor_obj_iff_isFiniteType` and
  `isPseudoCoherentGE_singleFunctor_obj_iff_isFinitePresentation`: the levels `n` and `n - 1` for a
  sheaf placed in degree `n`.
* `isPseudoCoherentGE_of_isLE_of_homology`: a bounded above object is `m`-pseudo-coherent if its
  cohomology sheaves, placed in their degrees, are.

## References

* [The Stacks Project, Section 20.47](https://stacks.math.columbia.edu/tag/08CA), in particular
  Lemma 20.47.8 (Tag 09V8) and Lemma 20.47.9 (Tag 08DN).
* [The Stacks Project, Lemma 36.10.1](https://stacks.math.columbia.edu/tag/08E5), for
  quasi-coherence.
-/

public section

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure
open TauCeti.AlgebraicGeometry.Coherent

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

/-- On `Spec A`, a strictly perfect complex which is exact above `n` has `n`-th cohomology of finite
type: it is the sheafification of a bounded complex of finitely generated projective modules. -/
private theorem isFiniteType_homology_of_isStrictlyPerfect_spec {A : CommRingCat.{u}}
    {P : CochainComplex (Spec A).Modules ℤ} (hP : isStrictlyPerfect (Spec A) P) (n : ℤ)
    (hn : ∀ i, n < i → P.ExactAt i) : (P.homology n).IsFiniteType := by
  obtain ⟨L, hL, hterms, ⟨e⟩⟩ := (isStrictlyPerfect_spec_iff_exists_tilde P).1 hP
  obtain ⟨_, b, _, _⟩ := (CochainComplex.bounded_iff _ L).1 hL
  let eH (i : ℤ) : (tilde.functor A).obj (L.homology i) ≅ P.homology i :=
    (((tilde.functor A).mapHomologicalComplexCompHomologyFunctorIso _ i).app L).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ i).mapIso e
  have : Module.Finite A (L.homology n) :=
    TauCeti.Huber.IsPseudoCoherentOver.finite_homology L b n
      (fun i _ ↦ have := (hterms i).1; have := (hterms i).2; .of_projective) fun i hi ↦ by
        rw [HomologicalComplex.exactAt_iff_isZero_homology]
        exact (tilde.functor A).isZero_of_isZero_obj
          (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hn i hi)).of_iso (eH i))
  have : ((tilde.functor A).obj (L.homology n)).IsFiniteType :=
    ModuleCat.isFiniteType_tilde (L.homology n)
  exact isFiniteType_of_epi (eH n).hom

variable {X : Scheme.{u}}

/-- If a strictly perfect complex is exact above `n`, its `n`-th cohomology sheaf is of finite
type. -/
theorem isFiniteType_homology_of_isStrictlyPerfect {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) (n : ℤ) (hn : ∀ i, n < i → P.ExactAt i) :
    (P.homology n).IsFiniteType := by
  refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict_affineOpens _ fun U ↦ ?_
  let j := U.property.fromSpec
  have : IsOpenImmersion j := U.property.isOpenImmersion_fromSpec
  have hexact (i : ℤ) (hi : n < i) :
      (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P).ExactAt i :=
    (hn i hi).map (restrictFunctor j)
  have := isFiniteType_homology_of_isStrictlyPerfect_spec (isStrictlyPerfect_restrict j hP) n hexact
  let e : (((restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P).homology n ≅
      (P.homology n).restrict j :=
    ((restrictFunctor j).mapHomologicalComplexCompHomologyFunctorIso _ n).app P
  let e' : ((P.homology n).restrict j).restrict U.property.isoSpec.hom ≅
      (P.homology n).restrict U.val.ι :=
    ((restrictFunctorComp U.property.isoSpec.hom j).symm ≪≫
      restrictFunctorCongr U.property.isoSpec_hom_fromSpec).app (P.homology n)
  have : ((P.homology n).restrict j).IsFiniteType := isFiniteType_of_epi e.hom
  exact isFiniteType_of_epi e'.hom

variable [HasDerivedCategory.{w} X.Modules]

/-- The cohomology sheaves of an `m`-pseudo-coherent object are quasi-coherent in degrees `> m`
(Stacks, Lemma 36.10.1, Tag 08E5). -/
theorem isQuasicoherent_homology_of_isPseudoCoherentGE {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : isPseudoCoherentGE X m E) {i : ℤ} (hi : m < i) :
    ((homologyFunctor _ i).obj E).IsQuasicoherent := by
  choose U hx P hP f hf using (isPseudoCoherentGE_iff m E).1 hE
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (((homologyFunctor X.Modules i).obj E).isQuasicoherent_iff_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩)).2 fun x ↦ ?_
  have := ((homologyEpiIsoAbove_iff (f x)).1 (hf x)).2 i hi
  exact (isQuasicoherent _).prop_of_iso (asIso ((homologyFunctor _ i).map (f x)) ≪≫
      ((restrictFunctor (U x).ι).mapDerivedCategoryCompHomologyFunctorIso i).app E)
    (DQCoh.mem_iff.1 (DQCoh.of_isPerfect (isPerfect_Q_obj_of_isStrictlyPerfect (hP x))) i)

/-- Let `f : K ⟶ E|_V` be a morphism to the restriction of `E` along an open immersion `V ⟶ X`. If
`f` is an epimorphism on cohomology in degree `i` and `Hⁱ(K)` is of finite type, then so is the
restriction of `Hⁱ(E)` to `V`. -/
theorem isFiniteType_restrict_homology_of_epi {V : Scheme.{u}} [HasDerivedCategory.{w'} V.Modules]
    {j : V ⟶ X} [IsOpenImmersion j] {E : DerivedCategory X.Modules} {K : DerivedCategory V.Modules}
    (f : K ⟶ j.derivedRestrict.obj E) (i : ℤ) [Epi ((homologyFunctor _ i).map f)]
    [((homologyFunctor _ i).obj K).IsFiniteType] :
    (((homologyFunctor _ i).obj E).restrict j).IsFiniteType :=
  let e : (homologyFunctor _ i).obj (j.derivedRestrict.obj E) ≅
      ((homologyFunctor _ i).obj E).restrict j :=
    ((restrictFunctor j).mapDerivedCategoryCompHomologyFunctorIso i).app E
  isFiniteType_of_epi ((homologyFunctor _ i).map f ≫ e.hom)

/-- If `E` is `m`-pseudo-coherent and has no cohomology above degree `m`, then `Hᵐ(E)` is of finite
type (Stacks, Lemma 20.47.9, Tag 08DN). -/
theorem isFiniteType_homology_of_isPseudoCoherentGE {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : isPseudoCoherentGE X m E) [E.IsLE m] : ((homologyFunctor _ m).obj E).IsFiniteType := by
  choose U hx P hP f hf using (isPseudoCoherentGE_iff m E).1 hE
  refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict _ U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩) fun x ↦ ?_
  let := HasDerivedCategory.standard (U x).toScheme.Modules
  obtain ⟨_, hiso⟩ := (homologyEpiIsoAbove_iff (f x)).1 (hf x)
  have hP' (i : ℤ) (hi : m < i) : (P x).ExactAt i := by
    have := hiso i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((restrictFunctor (U x).ι).isZero_homologyFunctor_obj_mapDerivedCategory_obj
      (E.isZero_of_isLE m i hi)).of_iso (((homologyFunctorFactors _ i).app (P x)).symm ≪≫
        asIso ((homologyFunctor _ i).map (f x)))
  have : ((P x).homology m).IsFiniteType := isFiniteType_homology_of_isStrictlyPerfect (hP x) m hP'
  let e : (P x).homology m ≅ (homologyFunctor _ m).obj (Q.obj (P x)) :=
    ((homologyFunctorFactors _ m).app (P x)).symm
  have : ((homologyFunctor _ m).obj (Q.obj (P x))).IsFiniteType := isFiniteType_of_epi e.hom
  exact isFiniteType_restrict_homology_of_epi (f x) m

/-- **Pseudo-coherence from the cohomology sheaves** (Stacks, Lemma 20.47.8, Tag 09V8). An object
which is cohomologically bounded above is `m`-pseudo-coherent if the cohomology sheaves `Hⁱ(E)`
with `i ≥ m`, placed in degree `i`, are `m`-pseudo-coherent. Placing them in degree `0` instead
replaces `m` by `m - i` (`isPseudoCoherentGE_singleFunctor_obj_iff`). -/
theorem isPseudoCoherentGE_of_isLE_of_homology {m : ℤ} {E : DerivedCategory X.Modules}
    (b : ℤ) [E.IsLE b] (h : ∀ i, m ≤ i →
      isPseudoCoherentGE X m ((singleFunctor _ i).obj ((homologyFunctor _ i).obj E))) :
    isPseudoCoherentGE X m E := by
  refine isPseudoCoherentGE_obj₂ (t.triangleLTGE_distinguished m E)
    (isPseudoCoherentGE_of_isZero_homology fun i hi ↦
      ((t.truncLT m).obj E).isZero_of_isLE (m - 1) i (by omega))
    (t.prop_of_bounded_of_truncGELT _ ⟨⟨m, ?_⟩, ⟨b, ?_⟩⟩ fun i ↦ ?_)
  · exact inferInstanceAs (t.IsGE ((t.truncGE m).obj E) m)
  · exact inferInstanceAs (t.IsLE ((t.truncGE m).obj E) b)
  refine (isPseudoCoherentGE X m).prop_of_iso
    (truncGETruncLTIsoSingleFunctor ((t.truncGE m).obj E) i).symm ?_
  obtain hi | hi := lt_or_ge i m
  · exact isPseudoCoherentGE_of_isZero_homology fun j hj ↦
      isZero_homologyFunctor_obj_singleFunctor_obj _ (by omega)
  · have := isIso_homologyFunctor_map_truncGEπ_app E hi
    exact (isPseudoCoherentGE X m).prop_of_iso ((singleFunctor _ i).mapIso
      (asIso ((homologyFunctor _ i).map ((t.truncGEπ m).app E)))) (h i hi)

/-- A sheaf placed in degree `n` is `m`-pseudo-coherent exactly when, placed in degree `0`, it is
`(m - n)`-pseudo-coherent. -/
theorem isPseudoCoherentGE_singleFunctor_obj_iff (M : X.Modules) (m n k : ℤ) (h : k + n = m) :
    isPseudoCoherentGE X m ((singleFunctor _ n).obj M) ↔
      isPseudoCoherentGE X k ((singleFunctor _ 0).obj M) := by
  rw [← isPseudoCoherentGE_shift_iff _ n m k h]
  exact (isPseudoCoherentGE X k).prop_iff_of_iso
    (((singleFunctors X.Modules).shiftIso n 0 n (by simp)).app M)

/-- A sheaf placed in degree `n` is `n`-pseudo-coherent exactly when it is of finite type. -/
theorem isPseudoCoherentGE_singleFunctor_obj_iff_isFiniteType (M : X.Modules) (n : ℤ) :
    isPseudoCoherentGE X n ((singleFunctor _ n).obj M) ↔ M.IsFiniteType := by
  refine ⟨fun h ↦ ?_, fun hM ↦ (isPseudoCoherentGE_iff _ _).2 fun x ↦ ?_⟩
  · let e : (homologyFunctor _ n).obj ((singleFunctor _ n).obj M) ≅ M :=
      (singleFunctorCompHomologyFunctorIso _ n).app M
    have := isFiniteType_homology_of_isPseudoCoherentGE h
    exact isFiniteType_of_epi e.hom
  · obtain ⟨U, hx, I, _, π, _⟩ := M.exists_epi_free_restrict x
    let := HasDerivedCategory.standard U.toScheme.Modules
    refine ⟨U, hx, (HomologicalComplex.single _ (.up ℤ) n).obj (SheafOfModules.free I),
      isStrictlyPerfect_single n (isFiniteLocallyFree_free U I), _,
      MorphismProperty.RespectsIso.precomp _ ((singleFunctorIsoCompQ _ n).app _).inv _
        (MorphismProperty.RespectsIso.postcomp _
          (((restrictFunctor U.ι).mapDerivedCategorySingleFunctor n).app M).inv
          ((singleFunctor _ n).map π) ((homologyEpiIsoAbove_iff _).2 ⟨?_, fun i hi ↦ ?_⟩))⟩
    · exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso (singleFunctorCompHomologyFunctorIso _ n)).app
          (Arrow.mk π))).2 ‹_›
    · exact isIso_of_source_target_iso_zero _
        (isZero_homologyFunctor_obj_singleFunctor_obj _ hi.ne').isoZero
        (isZero_homologyFunctor_obj_singleFunctor_obj _ hi.ne').isoZero

/-- Let `0 ⟶ K ⟶ F ⟶ M ⟶ 0` be a short exact sequence of sheaves with `F[0]` `m`-pseudo-coherent,
for instance with `F` locally free of finite rank. Then `M[0]` is `m`-pseudo-coherent exactly when
`K[0]` is `(m + 1)`-pseudo-coherent. -/
theorem isPseudoCoherentGE_singleFunctor_obj_X₃_iff {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {m : ℤ} (h₂ : isPseudoCoherentGE X m ((singleFunctor _ 0).obj S.X₂)) :
    isPseudoCoherentGE X m ((singleFunctor _ 0).obj S.X₃) ↔
      isPseudoCoherentGE X (m + 1) ((singleFunctor _ 0).obj S.X₁) :=
  ⟨isPseudoCoherentGE_obj₁ hS.singleTriangle_distinguished
      (isPseudoCoherentGE_mono (by omega) _ h₂),
    fun h ↦ isPseudoCoherentGE_obj₃ hS.singleTriangle_distinguished h h₂⟩

/-- A sheaf placed in degree `n` is `(n - 1)`-pseudo-coherent exactly when it is of finite
presentation. -/
theorem isPseudoCoherentGE_singleFunctor_obj_iff_isFinitePresentation (M : X.Modules) (m n : ℤ)
    (h : m + 1 = n) :
    isPseudoCoherentGE X m ((singleFunctor _ n).obj M) ↔ M.IsFinitePresentation := by
  rw [isPseudoCoherentGE_singleFunctor_obj_iff M m n (-1) (by omega)]
  wlog hM : M.IsFiniteType
  · refine ⟨fun h' ↦ (hM ?_).elim, fun h' ↦ (hM inferInstance).elim⟩
    exact (isPseudoCoherentGE_singleFunctor_obj_iff_isFiniteType M 0).1
      (isPseudoCoherentGE_mono (by omega) _ h')
  choose U hx I hI π hπ using M.exists_epi_free_restrict
  have hU : iSup U = ⊤ := eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  have key (x : X) : isPseudoCoherentGE (U x) (-1)
      ((U x).ι.derivedRestrict.obj ((singleFunctor _ 0).obj M)) ↔
        (M.restrict (U x).ι).IsFinitePresentation := by
    have hS : (ShortComplex.mk (kernel.ι (π x)) (π x) (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_kernel _, epi_g := hπ x }
    -- The condition on `M` over `U x` says that the kernel of `π x` is of finite type.
    refine ((isPseudoCoherentGE (U x) (-1)).prop_iff_of_iso
      (((restrictFunctor (U x).ι).mapDerivedCategorySingleFunctor 0).app M)).trans <|
      (isPseudoCoherentGE_singleFunctor_obj_X₃_iff hS
        (isPerfect_le_isPseudoCoherentGE _ _
          (isPerfect_singleFunctor_obj (isFiniteLocallyFree_free _ _) 0))).trans <|
      (isPseudoCoherentGE_singleFunctor_obj_iff_isFiniteType _ 0).trans
        ⟨fun (_ : (kernel (π x)).IsFiniteType) ↦ ?_, fun _ ↦ ?_⟩
    · exact (isFinitePresentation _).prop_of_iso
        ((cokernelIsCokernel _).coconePointUniqueUpToIso hS.gIsCokernel)
        (isFinitePresentation_cokernel (kernel.ι (π x)))
    · exact isFiniteType_kernel_of_epi _
  rw [isPseudoCoherentGE_iff_of_isOpenCover (U := U) (.mk hU)]
  simp only [key]
  exact ⟨isFinitePresentation_of_isFinitePresentation_restrict M U hU, fun _ _ ↦ inferInstance⟩

/-- An object `E` with no cohomology above degree `m` is `m`-pseudo-coherent exactly when `Hᵐ(E)` is
of finite type. -/
theorem isPseudoCoherentGE_iff_isFiniteType_homology (m : ℤ) (E : DerivedCategory X.Modules)
    [E.IsLE m] : isPseudoCoherentGE X m E ↔ ((homologyFunctor _ m).obj E).IsFiniteType := by
  refine ⟨fun h ↦ isFiniteType_homology_of_isPseudoCoherentGE h, fun h ↦
    isPseudoCoherentGE_of_isLE_of_homology m fun i hi ↦ ?_⟩
  obtain rfl | hi := hi.eq_or_lt
  · exact (isPseudoCoherentGE_singleFunctor_obj_iff_isFiniteType _ m).2 h
  · exact (isPseudoCoherentGE X m).prop_of_isZero
      ((singleFunctor _ i).map_isZero (E.isZero_of_isLE m i hi))

/-- If `E` is `m`-pseudo-coherent and has no cohomology above degree `n = m + 1`, then `Hⁿ(E)` is of
finite presentation (Stacks, Lemma 20.47.9, Tag 08DN). -/
theorem isFinitePresentation_homology_of_isPseudoCoherentGE {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : isPseudoCoherentGE X m E) (n : ℤ) (h : m + 1 = n) [E.IsLE n] :
    ((homologyFunctor _ n).obj E).IsFinitePresentation := by
  -- `τ_{≥ n} E` is `Hⁿ(E)` placed in degree `n`, and `τ_{< n} E` has no cohomology above `m`.
  have hτ : isPseudoCoherentGE X m ((t.truncGE n).obj E) :=
    isPseudoCoherentGE_obj₃ (t.triangleLTGE_distinguished n E)
      (isPseudoCoherentGE_of_isZero_homology fun i hi ↦
        ((t.truncLT n).obj E).isZero_of_isLE (n - 1) i (by omega)) hE
  have : ((t.truncGE n).obj E).IsLE n := inferInstanceAs (t.IsLE ((t.truncGE n).obj E) n)
  have : ((t.truncGE n).obj E).IsGE n := inferInstanceAs (t.IsGE ((t.truncGE n).obj E) n)
  have := isIso_homologyFunctor_map_truncGEπ_app E le_rfl (n := n)
  exact (isFinitePresentation X).prop_of_iso
    (asIso ((homologyFunctor _ n).map ((t.truncGEπ n).app E))).symm
    ((isPseudoCoherentGE_singleFunctor_obj_iff_isFinitePresentation _ m n h).1
      ((isPseudoCoherentGE X m).prop_of_iso (isoSingleFunctorHomology _ n) hτ))

end AlgebraicGeometry.Scheme.Modules
