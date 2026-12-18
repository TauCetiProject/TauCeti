/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.Algebra.Homology.ModuleCat.RankLocus
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteProjectiveModel
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Single-degree rank loci for higher direct images

The finite projective model of a proper family gives an open locus on the affine base where
the higher direct image in a chosen degree has the prescribed finite rank and the other degrees
vanish. The openness follows from `CochainComplex.isOpen_singleDegreeHomologyRankLocus`.
After arbitrary Cartesian base change, the image lies in this locus exactly when the chosen
higher direct image is finite locally free of the specified rank and the other higher direct
images vanish. The proof uses the affine criterion on an open cover of the new base.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open Limits hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {A B : CommRingCat.{u}}

private theorem subsingleton_homology_extendScalars_of_neg
    (K : CochainComplex (ModuleCat.{u} A) ℤ) [K.IsStrictlyGE 0]
    (φ : A →+* B) (i : ℤ) (hi : i < 0) :
    Subsingleton
      ((((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).obj K).homology i) := by
  let F := ModuleCat.extendScalars φ
  let P := (F.mapHomologicalComplex (.up ℤ)).obj K
  have hX : IsZero (P.X i) := F.map_isZero (K.isZero_of_isStrictlyGE 0 i hi)
  exact ModuleCat.subsingleton_of_isZero ((P.sc i).isZero_homology_of_isZero_X₂ hX)

private def linearEquivGlobalSectionsOfTildeIso {P : ModuleCat.{u} B} {N : (Spec B).Modules}
    (e : tilde P ≅ N) : P ≃ₗ[B] moduleSpecΓFunctor.obj N :=
  ((tilde.toTildeΓNatIso (R := B)).app P ≪≫ moduleSpecΓFunctor.mapIso e).toLinearEquiv

/-- The residue-field homology rank of a cohomology model is the cohomology rank of the
scheme-theoretic fibre, with its canonical residue-field action. -/
theorem fiberHomologyRank_eq_rank_cohomology_fiber
    {X : Scheme.{u}} (f : X ⟶ Spec A) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (hmodel : K.ComputesHigherDirectImages f M) (p : Spec A) (j : ℕ) :
    K.fiberHomologyRank (j : ℤ) p =
      letI := f.fiberOverSpecResidueField p
      Module.rank ((Spec A).residueField p) (Cohomology ((pullback (f.fiberι p)).obj M) j) := by
  let F := (Spec A).residueField p
  let g := (Spec A).fromSpecResidueField p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hp' : (Spec.map φ) (IsLocalRing.closedPoint F) = p := by
    rw [hφ]
    exact (Spec A).fromSpecResidueField_apply p _
  have hp : p.asIdeal = RingHom.ker φ.hom :=
    (congrArg (fun q : PrimeSpectrum A ↦ q.asIdeal) hp'.symm).trans (by
      -- The spectrum map sends the closed point to the comap of its maximal ideal.
      change Ideal.comap φ.hom (IsLocalRing.maximalIdeal F) = RingHom.ker φ.hom
      rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot])
  have H : IsPullback (f.fiberι p) (f.fiberToSpecResidueField p) f (Spec.map φ) := by
    rw [hφ]
    exact IsPullback.of_hasPullback f g
  let : (f.fiber p).Over (Spec F) := f.fiberOverSpecResidueField p
  have : QuasiCompact (f.fiber p ↘ Spec F) := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated (f.fiber p ↘ Spec F) := MorphismProperty.of_isPullback H inferInstance
  let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  let e := tildeHomologyPullbackIso K φ (j : ℤ) ≪≫ (hmodel.nonempty_iso H j).some
  let eH : P.homology (j : ℤ) ≃ₗ[F] Cohomology ((pullback (f.fiberι p)).obj M) j :=
    (linearEquivGlobalSectionsOfTildeIso e).trans
      (((pullback (f.fiberι p)).obj M).cohomologyHigherDirectImageSpecΓLinearEquiv F j).symm
  exact (K.rank_homology_extendScalars_eq_fiberHomologyRank φ.hom hp (j : ℤ)).symm.trans eH.rank_eq

/-- The single-degree locus of a model concentrated in nonnegative degrees is precisely the
locus where the fibre cohomology has the prescribed rank and vanishes in the other degrees. -/
theorem mem_singleDegreeHomologyRankLocus_iff_rank_cohomology_fiber
    {X : Scheme.{u}} (f : X ⟶ Spec A) [QuasiCompact f] [QuasiSeparated f]
    (M : X.Modules) [M.IsQuasicoherent] (K : CochainComplex (ModuleCat.{u} A) ℤ)
    [K.IsStrictlyGE 0] (hmodel : K.ComputesHigherDirectImages f M) (p : PrimeSpectrum A) (q r : ℕ) :
    p ∈ K.singleDegreeHomologyRankLocus (q : ℤ) r ↔
      ∀ j : ℕ, letI := f.fiberOverSpecResidueField p
        Module.rank ((Spec A).residueField p) (Cohomology ((pullback (f.fiberι p)).obj M) j) =
          if j = q then (r : Cardinal) else 0 := by
  rw [K.mem_singleDegreeHomologyRankLocus_iff]
  constructor
  · intro h j
    simpa only [fiberHomologyRank_eq_rank_cohomology_fiber f M K hmodel p j, Int.natCast_inj]
      using h (j : ℤ)
  · intro h i
    by_cases hi : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      simpa only [fiberHomologyRank_eq_rank_cohomology_fiber f M K hmodel p j, Int.natCast_inj]
        using h j
    · have hiq : i ≠ (q : ℤ) := fun e ↦ hi (e.symm ▸ Int.natCast_nonneg q)
      let G := ModuleCat.extendScalars (algebraMap A p.asIdeal.ResidueField)
      let P := (G.mapHomologicalComplex (.up ℤ)).obj K
      have : Subsingleton (P.homology i) :=
        subsingleton_homology_extendScalars_of_neg (B := .of p.asIdeal.ResidueField)
          K (algebraMap A p.asIdeal.ResidueField) i (lt_of_not_ge hi)
      rw [ite_eq_right hiq, K.fiberHomologyRank_def]
      exact rank_zero_iff.mpr (inferInstance : Subsingleton (P.homology i))

/-- For a ring map whose spectrum map has image in the rank locus, the comparison in each degree
identifies the chosen higher direct image with the sheaf of a finite projective module of the
prescribed rank and shows that the other degrees vanish. -/
theorem exists_tilde_iso_higherDirectImage_and_isZero_of_range_subset_singleDegreeHomologyRankLocus
    {X : Scheme.{u}} {f : X ⟶ Spec B} (M : X.Modules)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : A ⟶ B)
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : ∀ q : ℕ, Nonempty
      (((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
        (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex (.up ℤ)).obj K).homology
          (q : ℤ)) ≅ (f.higherDirectImage q).obj M))
    (q r : ℕ) (h : Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r) :
    (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
      (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧
      Nonempty (tilde N ≅ (f.higherDirectImage q).obj M)) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((f.higherDirectImage j).obj M) := by
  let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨hz, hf, hp, hr, _⟩ :=
    K.finite_projective_homology_extendScalars_of_forall_comap_mem_singleDegreeHomologyRankLocus
      hfin hproj φ.hom q r (fun I _ ↦ h ⟨⟨I, inferInstance⟩, rfl⟩)
  refine ⟨⟨P.homology q, hf, hp, hr, ?_⟩, ?_⟩
  · obtain ⟨e⟩ := hmodel q
    exact ⟨tildeHomologyPullbackIso K φ q ≪≫ e⟩
  · intro j hj
    obtain ⟨e⟩ := hmodel j
    have : Subsingleton (P.homology (j : ℤ)) := hz _ (by exact_mod_cast hj)
    exact IsZero.of_iso ((tilde.functor B).map_isZero (ModuleCat.isZero_of_subsingleton _))
      (tildeHomologyPullbackIso K φ j ≪≫ e).symm

/-- For a bounded above model in nonnegative degrees, the image of an affine base change is in
the rank locus exactly when the chosen higher direct image is the sheaf of a finite projective
module of the prescribed rank and the other higher direct images vanish. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff_higherDirectImage
    {X : Scheme.{u}} {f : X ⟶ Spec B} (M : X.Modules)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : A ⟶ B)
    (b : ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : ∀ q : ℕ, Nonempty
      (((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
        (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex (.up ℤ)).obj K).homology
          (q : ℤ)) ≅ (f.higherDirectImage q).obj M)) (q r : ℕ) :
    Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r ↔
      (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
        (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧
        Nonempty (tilde N ≅ (f.higherDirectImage q).obj M)) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((f.higherDirectImage j).obj M) := by
  refine ⟨?_, ?_⟩
  · exact
      exists_tilde_iso_higherDirectImage_and_isZero_of_range_subset_singleDegreeHomologyRankLocus
        M K φ hfin hproj hmodel q r
  rintro ⟨⟨N, hNfin, hNproj, hNrank, ⟨eN⟩⟩, hzero⟩
  let F := ModuleCat.extendScalars φ.hom
  let L : CochainComplex (ModuleCat.{u} B) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  let e (j : ℕ) := tildeHomologyPullbackIso K φ j ≪≫ (hmodel j).some
  let Γ := moduleSpecΓFunctor (R := B)
  let eH : L.homology (q : ℤ) ≃ₗ[B] N :=
    (tilde.fullyFaithfulFunctor.preimageIso (e q ≪≫ eN.symm)).toLinearEquiv
  have : Module.Finite B (L.homology (q : ℤ)) :=
    .of_surjective eH.symm.toLinearMap eH.symm.surjective
  have : Module.Projective B (L.homology (q : ℤ)) := .of_equiv eH.symm
  have : L.IsStrictlyLE b := (L.isStrictlyLE_iff b).2 fun i hi ↦
    F.map_isZero (K.isZero_of_isStrictlyLE b i hi)
  have hLproj (i : ℤ) : Module.Projective B (L.X i) := by
    have := hproj i
    exact ModuleCat.projective_extendScalars_obj φ.hom (K.X i)
  have hz (i : ℤ) (hi : i ≠ (q : ℤ)) : Subsingleton (L.homology i) := by
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have zj := Γ.map_isZero (hzero j (by exact_mod_cast hi))
      have := ModuleCat.subsingleton_of_isZero zj
      exact (linearEquivGlobalSectionsOfTildeIso (e j)).injective.subsingleton
    · exact subsingleton_homology_extendScalars_of_neg K φ.hom i (lt_of_not_ge h)
  have hr (p : PrimeSpectrum B) : rankAtStalk (L.homology q) p = r := by
    rw [rankAtStalk_eq_of_equiv eH, hNrank]
  have hL :=
    L.singleDegreeHomologyRankLocus_eq_univ_of_finite_projective_homology b hLproj q r hz hr
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ L.singleDegreeHomologyRankLocus (q : ℤ) r := hL ▸ Set.mem_univ p
  exact (Set.ext_iff.mp (K.singleDegreeHomologyRankLocus_extendScalars φ.hom (q : ℤ) r) p).mp hp

private theorem range_subset_singleDegreeHomologyRankLocus_iff_affineChart
    {X X' S : Scheme.{u}} {f : X ⟶ Spec A}
    {g : S ⟶ Spec A} {g' : X' ⟶ X} {f' : X' ⟶ S} (H : IsPullback g' f' f g)
    (M : X.Modules) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : K.ComputesHigherDirectImages f M) (q r : ℕ)
    (k : Spec B ⟶ S) [IsOpenImmersion k] :
    Set.range (k ≫ g) ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec B) r,
        Nonempty (E.obj.obj ≅
          (pullback k).obj ((f'.higherDirectImage q).obj ((pullback g').obj M)))) ∧
      ∀ j : ℕ, j ≠ q → IsZero
        ((pullback k).obj ((f'.higherDirectImage j).obj ((pullback g').obj M))) := by
  let a := Limits.pullback.fst f' k
  let p := Limits.pullback.snd f' k
  have H₀ : IsPullback a p f' k := IsPullback.of_hasPullback f' k
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ g)
  have H₁ : IsPullback (a ≫ g') p f (Spec.map φ) := by
    rw [hφ]
    exact H₀.paste_horiz H
  let L := ((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K
  let P := ((pullback g).mapHomologicalComplex (.up ℤ)).obj L
  let c := (Functor.mapHomologicalComplexCompIso
    (pullbackComp k g ≪≫ pullbackCongr hφ.symm) (.up ℤ)).app L
  let e (j : ℕ) : (pullback k).obj ((f'.higherDirectImage j).obj ((pullback g').obj M)) ≅
      (p.higherDirectImage j).obj ((pullback (a ≫ g')).obj M) :=
    (pullback k).mapIso (hmodel.nonempty_iso H j).some.symm ≪≫
      ((P.sc (j : ℤ)).mapHomologyIso (pullback k)).symm ≪≫
      HomologicalComplex.homologyMapIso c (j : ℤ) ≪≫ (hmodel.nonempty_iso H₁ j).some
  rw [← hφ]
  refine (range_subset_singleDegreeHomologyRankLocus_iff_higherDirectImage
    ((pullback (a ≫ g')).obj M) K φ b hfin hproj (hmodel.nonempty_iso H₁) q r).trans ?_
  refine and_congr ?_ (forall_congr' fun j ↦ imp_congr_right fun _ ↦ (e j).isZero_iff.symm)
  exact (FiniteLocallyFreeSheaf.FixedRank.exists_iso_iff_exists_tilde _ r).symm.trans ⟨
    fun ⟨E, ⟨iso⟩⟩ ↦ ⟨E, ⟨iso ≪≫ (e q).symm⟩⟩,
    fun ⟨E, ⟨iso⟩⟩ ↦ ⟨E, ⟨iso ≪≫ e q⟩⟩⟩

/-- The image of a Cartesian base change of a bounded finite projective model lies in its
single-degree rank locus exactly when the corresponding higher direct image is finite locally
free of that rank and all other higher direct images vanish. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff_of_isPullback
    {X X' S : Scheme.{u}} {f : X ⟶ Spec A}
    {g : S ⟶ Spec A} {g' : X' ⟶ X} {f' : X' ⟶ S} (H : IsPullback g' f' f g)
    (M : X.Modules) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : K.ComputesHigherDirectImages f M) (q r : ℕ) :
    Set.range g ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
        Nonempty (E.obj.obj ≅ (f'.higherDirectImage q).obj ((pullback g').obj M))) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj ((pullback g').obj M)) := by
  let N := (pullback g').obj M
  let D (j : ℕ) := (f'.higherDirectImage j).obj N
  let W := K.singleDegreeHomologyRankLocus (q : ℤ) r
  let 𝒰 := S.affineOpenCover
  have chart (i : 𝒰.I₀) : Set.range (𝒰.f i ≫ g) ⊆ W ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (𝒰.X i)) r,
        Nonempty (E.obj.obj ≅ (pullback (𝒰.f i)).obj (D q))) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((pullback (𝒰.f i)).obj (D j)) :=
    range_subset_singleDegreeHomologyRankLocus_iff_affineChart H M K b hfin hproj hmodel q r
      (𝒰.f i)
  constructor
  · intro h
    have h𝒰 (i : 𝒰.I₀) := (chart i).mp fun _ ⟨x, hx⟩ ↦
      h ⟨𝒰.f i x, (Scheme.Hom.comp_apply _ _ _).symm.trans hx⟩
    have hfree : Scheme.Modules.isFiniteLocallyFree S (D q) :=
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰.openCover (D q)).2 fun i ↦ by
        obtain ⟨E, ⟨e⟩⟩ := (h𝒰 i).1
        exact (Scheme.Modules.isFiniteLocallyFree (Spec (𝒰.X i))).prop_of_iso e E.obj.property
    let E : FiniteLocallyFreeSheaf S := ⟨D q, hfree⟩
    refine ⟨⟨⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E r).2 fun x ↦ ?_⟩, ⟨Iso.refl _⟩⟩,
      fun j hj ↦ ?_⟩
    · obtain ⟨y, hy⟩ := 𝒰.covers x
      obtain ⟨F, ⟨e⟩⟩ := (h𝒰 (𝒰.idx x)).1
      let k := 𝒰.f (𝒰.idx x)
      have e' : F.obj.obj ≅ ((FiniteLocallyFreeSheaf.pullback k).obj E).obj :=
        e ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj k E).symm
      rw [← hy, ← FiniteLocallyFreeSheaf.rank_pullback_apply k E y,
        ← FiniteLocallyFreeSheaf.rank_eq_of_iso e']
      exact F.rank_apply y
    · refine (Scheme.Modules.isZero_iff_of_iSup_eq_top _ 𝒰.openCover.iSup_opensRange (D j)).2
        fun i ↦ ?_
      let k := 𝒰.f i
      let : IsOpenImmersion k := 𝒰.map_prop i
      exact ((pullback k.isoOpensRange.inv).map_isZero ((h𝒰 i).2 j hj)).of_iso
        (((restrictFunctorIsoPullback k.opensRange.ι).app (D j)) ≪≫
          ((pullbackCongr k.isoOpensRange_inv_comp).app (D j)).symm ≪≫
          ((pullbackComp k.isoOpensRange.inv k).app (D j)).symm)
  · rintro ⟨⟨E, ⟨iso⟩⟩, hz⟩ _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := 𝒰.covers x
    let k := 𝒰.f (𝒰.idx x)
    have h := (chart (𝒰.idx x)).mpr ⟨⟨(FiniteLocallyFreeSheaf.FixedRank.pullback k).obj E,
      ⟨eqToIso (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj]) ≪≫ (pullback k).mapIso iso⟩⟩,
      fun j hj ↦ (pullback k).map_isZero (hz j hj)⟩
    exact h ⟨y, by rw [Scheme.Hom.comp_apply, hy]⟩

/-- A proper family over a Noetherian affine base with finitely presented, base-flat coefficients
has an open single-degree rank locus. It is the fibre rank locus of a bounded finite projective
model. Every affine base change into it has finite locally free higher direct image of the
given rank in degree `q` and vanishing higher direct images in the other degrees. -/
theorem exists_open_higherDirectImage_singleDegreeRank_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation] (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (q r : ℕ) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) (W : (Spec (.of R)).Opens),
      K.IsStrictlyGE 0 ∧ K.IsStrictlyLE b ∧
      (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
      K.ComputesHigherDirectImages (X ↘ Spec (.of R)) M ∧
      W.carrier = K.singleDegreeHomologyRankLocus (q : ℤ) r ∧
      ∀ {B : CommRingCat.{u}} (φ : CommRingCat.of R ⟶ B) {X' : Scheme.{u}}
        {g' : X' ⟶ X} {f' : X' ⟶ Spec B},
        IsPullback g' f' (X ↘ Spec (.of R)) (Spec.map φ) → Set.range (Spec.map φ) ⊆ W.carrier →
            (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
              (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧
              Nonempty (tilde N ≅
                (f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))) ∧
            ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj
              ((Scheme.Modules.pullback g').obj M)) := by
  obtain ⟨K, b, h₀, hb, hK, hmodel⟩ :=
    exists_finite_projective_complex_higherDirectImage_of_isProper M hflat
  let : K.IsStrictlyGE 0 := h₀
  let : K.IsStrictlyLE b := hb
  have hfin (i : ℤ) : Module.Finite R (K.X i) := (hK i).1
  have hproj (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  let W : (Spec (.of R)).Opens := ⟨K.singleDegreeHomologyRankLocus (q : ℤ) r,
    K.isOpen_singleDegreeHomologyRankLocus 0 b hfin hproj q r⟩
  refine ⟨K, b, W, h₀, hb, hK, hmodel, rfl, ?_⟩
  intro B φ X' g' f' H h
  exact exists_tilde_iso_higherDirectImage_and_isZero_of_range_subset_singleDegreeHomologyRankLocus
    (A := .of R) ((Scheme.Modules.pullback g').obj M) K φ hfin hproj (hmodel.nonempty_iso H) q r h

/-- For a proper family over a Noetherian affine base with finitely presented, base-flat
coefficients, the single-degree rank condition defines an open subscheme. For every Cartesian
base change, its image lies in that open exactly when the chosen higher direct image is finite
locally free of the given rank and the other higher direct images vanish. -/
theorem exists_open_range_subset_iff_higherDirectImage_fixedRank_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation] (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (q r : ℕ) :
    ∃ W : (Spec (.of R)).Opens,
      (∀ p : Spec (.of R), p ∈ W ↔
        ∀ j : ℕ, letI := (X ↘ Spec (.of R)).fiberOverSpecResidueField p
          Module.rank ((Spec (.of R)).residueField p)
            (Cohomology ((pullback ((X ↘ Spec (.of R)).fiberι p)).obj M) j) =
              if j = q then (r : Cardinal) else 0) ∧
      ∀ {S X' : Scheme.{u}} {g : S ⟶ Spec (.of R)}
      {g' : X' ⟶ X} {f' : X' ⟶ S}, IsPullback g' f' (X ↘ Spec (.of R)) g →
      (Set.range g ⊆ W ↔
        (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
          Nonempty (E.obj.obj ≅ (f'.higherDirectImage q).obj ((pullback g').obj M))) ∧
        ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj ((pullback g').obj M))) := by
  obtain ⟨K, b, h₀, hb, hK, hmodel⟩ :=
    exists_finite_projective_complex_higherDirectImage_of_isProper M hflat
  let : K.IsStrictlyGE 0 := h₀
  let : K.IsStrictlyLE b := hb
  have hfin (i : ℤ) : Module.Finite R (K.X i) := (hK i).1
  have hproj (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  refine ⟨⟨K.singleDegreeHomologyRankLocus (q : ℤ) r,
    K.isOpen_singleDegreeHomologyRankLocus 0 b hfin hproj q r⟩, ?_, fun H ↦ ?_⟩
  · intro p
    exact mem_singleDegreeHomologyRankLocus_iff_rank_cohomology_fiber
      (A := .of R) _ M K hmodel p q r
  · exact range_subset_singleDegreeHomologyRankLocus_iff_of_isPullback H M K b hfin hproj hmodel q r

end TauCeti.AlgebraicGeometry
