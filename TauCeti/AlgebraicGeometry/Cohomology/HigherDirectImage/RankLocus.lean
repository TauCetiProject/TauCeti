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
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Single-degree rank loci for higher direct images

For a quasi-compact family with affine diagonal over a Noetherian affine base, a
quasi-coherent module sheaf with base-flat stalks and finite cohomology has a finite projective
cohomology model. This model gives an open locus of points whose scheme-theoretic fibres have
cohomology of the prescribed rank in one degree and zero in all other degrees.
After arbitrary Cartesian base change, the image of the new base lies in this open exactly
when the chosen higher direct image of the pulled-back sheaf is finite locally free of the
prescribed rank and the other higher direct images vanish.

## Main declarations

* `fiberHomologyRank_eq_rank_cohomology_fiber` and
  `mem_singleDegreeHomologyRankLocus_iff_rank_cohomology_fiber` identify the rank condition on
  the model with the cohomology of the scheme-theoretic fibres. Openness follows from
  `CochainComplex.isOpen_singleDegreeHomologyRankLocus`.
* `range_subset_singleDegreeHomologyRankLocus_iff_homology_affine` characterizes the image
  condition for a map of affine schemes and a bounded above complex of finite projectives:
  the pulled-back sheaf complex has homology isomorphic to the sheaf associated to a finite
  projective module of constant rank in the chosen degree, and zero homology elsewhere.
* `range_subset_singleDegreeHomologyRankLocus_iff_homology` characterizes the image condition
  for any `S ⟶ Spec A`, bounded above complex of finite projectives, and any integer degree
  by finite locally free homology of fixed rank in that degree and zero homology in the
  others. Its proof uses the affine criterion on an affine open cover of `S`.
* `range_subset_singleDegreeHomologyRankLocus_iff_higherDirectImage_fixedRank` applies the
  scheme homology criterion when the bounded finite projective model is concentrated in
  nonnegative degrees and its pulled-back homology in each nonnegative degree is isomorphic
  to the corresponding higher direct image over the chosen base.
* `range_subset_singleDegreeHomologyRankLocus_iff_of_isPullback` gives the criterion for a
  bounded finite projective cohomology model concentrated in nonnegative degrees after
  arbitrary Cartesian base change: the image lies in the rank locus exactly when the chosen
  higher direct image is finite locally free of the specified rank and the others vanish.
  It applies the fixed-rank criterion using the model comparisons on the Cartesian square.
* `exists_open_range_subset_iff_higherDirectImage_fixedRank` gives the open locus, the
  base-change criterion and such a model under the hypotheses above.
* `exists_open_range_subset_iff_higherDirectImage_fixedRank_of_isProper` specializes this
  result to proper families over a Noetherian affine base with finitely presented, base-flat
  coefficients.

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
    (congrArg (fun q : PrimeSpectrum A ↦ q.asIdeal)
      (hp'.symm.trans (Spec.map_apply φ (IsLocalRing.closedPoint F)))).trans (by
        rw [PrimeSpectrum.comap_asIdeal,
          Ideal.eq_bot_of_prime (IsLocalRing.closedPoint F).asIdeal, RingHom.ker_eq_comap_bot])
  have H : IsPullback (f.fiberι p) (f.fiberToSpecResidueField p) f (Spec.map φ) := by
    rw [hφ]
    exact IsPullback.of_hasPullback f g
  let : (f.fiber p).Over (Spec F) := f.fiberOverSpecResidueField p
  have : QuasiCompact (f.fiber p ↘ Spec F) := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated (f.fiber p ↘ Spec F) := MorphismProperty.of_isPullback H inferInstance
  let P := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  let e := tildeHomologyPullbackIso K φ (j : ℤ) ≪≫ (hmodel.nonempty_iso H j).some
  let eH : P.homology (j : ℤ) ≃ₗ[F] Cohomology ((pullback (f.fiberι p)).obj M) j :=
    (moduleSpecΓLinearEquivOfTildeIso e).trans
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
      rw [ite_eq_right hiq, K.fiberHomologyRank_eq_zero_iff]
      exact ModuleCat.subsingleton_of_isZero
        (CochainComplex.isZero_of_isGE P 0 i (lt_of_not_ge hi))

private theorem exists_tilde_iso_homology_of_range_subset_singleDegreeHomologyRankLocus
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : A ⟶ B)
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (q : ℤ) (r : ℕ) (h : Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus q r) :
    let P := (((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
      (pullback (Spec.map φ)).mapHomologicalComplex (.up ℤ)).obj K)
    (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
      (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧ Nonempty (tilde N ≅ P.homology q)) ∧
      ∀ i : ℤ, i ≠ q → IsZero (P.homology i) := by
  let L := ((ModuleCat.extendScalars φ.hom).mapHomologicalComplex (.up ℤ)).obj K
  obtain ⟨hz, hf, hp, hr, _⟩ :=
    K.finite_projective_homology_extendScalars_of_forall_comap_mem_singleDegreeHomologyRankLocus
      hfin hproj φ.hom q r (fun I _ ↦ h ⟨⟨I, inferInstance⟩, Spec.map_apply φ _⟩)
  refine ⟨⟨L.homology q, hf, hp, hr, ⟨tildeHomologyPullbackIso K φ q⟩⟩, fun i hi ↦ ?_⟩
  have : Subsingleton (L.homology i) := hz i hi
  exact IsZero.of_iso ((tilde.functor B).map_isZero (ModuleCat.isZero_of_subsingleton _))
    (tildeHomologyPullbackIso K φ i).symm

/-- For a bounded above complex of finite projectives, a spectrum map has image in the
single-degree locus exactly when the homology of the pulled-back sheaf complex has the
prescribed finite projective rank in that degree and vanishes in all other degrees. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff_homology_affine
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : A ⟶ B)
    (b : ℤ) [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (q : ℤ) (r : ℕ) :
    let P := (((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
      (pullback (Spec.map φ)).mapHomologicalComplex (.up ℤ)).obj K)
    Set.range (Spec.map φ) ⊆ K.singleDegreeHomologyRankLocus q r ↔
      (∃ N : ModuleCat.{u} B, Module.Finite B N ∧ Module.Projective B N ∧
        (∀ p : PrimeSpectrum B, rankAtStalk N p = r) ∧ Nonempty (tilde N ≅ P.homology q)) ∧
      ∀ i : ℤ, i ≠ q → IsZero (P.homology i) := by
  refine ⟨exists_tilde_iso_homology_of_range_subset_singleDegreeHomologyRankLocus
    K φ hfin hproj q r, ?_⟩
  rintro ⟨⟨N, hNfin, hNproj, hNrank, ⟨eN⟩⟩, hzero⟩
  let F := ModuleCat.extendScalars φ.hom
  let L : CochainComplex (ModuleCat.{u} B) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  let e (i : ℤ) := tildeHomologyPullbackIso K φ i
  let eH : L.homology q ≃ₗ[B] N :=
    (tilde.fullyFaithfulFunctor.preimageIso (e q ≪≫ eN.symm)).toLinearEquiv
  have : Module.Finite B (L.homology q) := Module.Finite.equiv eH.symm
  have : Module.Projective B (L.homology q) := .of_equiv eH.symm
  have hLproj (i : ℤ) : Module.Projective B (L.X i) := by
    have := hproj i
    exact ModuleCat.projective_extendScalars_obj φ.hom (K.X i)
  have hz (i : ℤ) (hi : i ≠ q) : Subsingleton (L.homology i) := by
    exact ModuleCat.subsingleton_of_isZero
      (IsZero.of_full_of_faithful_of_isZero (tilde.functor B) _ ((hzero i hi).of_iso (e i)))
  have hr (p : PrimeSpectrum B) : rankAtStalk (L.homology q) p = r := by
    rw [rankAtStalk_eq_of_equiv eH, hNrank]
  have hL :=
    L.singleDegreeHomologyRankLocus_eq_univ_of_finite_projective_homology b hLproj q r hz hr
  rw [K.singleDegreeHomologyRankLocus_extendScalars] at hL
  have hφ : ⇑(Spec.map φ) = PrimeSpectrum.comap φ.hom := funext (Spec.map_apply φ)
  rw [hφ]
  exact Set.preimage_eq_univ_iff.mp hL

private theorem range_subset_singleDegreeHomologyRankLocus_iff_affineChart
    {S : Scheme.{u}} (g : S ⟶ Spec A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (q : ℤ) (r : ℕ) (k : Spec B ⟶ S) [IsOpenImmersion k] :
    let P := (((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
      (pullback g).mapHomologicalComplex (.up ℤ)).obj K)
    Set.range (k ≫ g) ⊆ K.singleDegreeHomologyRankLocus q r ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec B) r,
        Nonempty (E.obj.obj ≅ (pullback k).obj (P.homology q))) ∧
      ∀ i : ℤ, i ≠ q → IsZero ((pullback k).obj (P.homology i)) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ g)
  let L := ((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K
  let P := ((pullback g).mapHomologicalComplex (.up ℤ)).obj L
  let c := (Functor.mapHomologicalComplexCompIso
    (pullbackComp k g ≪≫ pullbackCongr hφ.symm) (.up ℤ)).app L
  let e (i : ℤ) := ((P.sc i).mapHomologyIso (pullback k)).symm ≪≫
    HomologicalComplex.homologyMapIso c i
  rw [← hφ]
  refine (range_subset_singleDegreeHomologyRankLocus_iff_homology_affine
    K φ b hfin hproj q r).trans ?_
  refine and_congr ?_ (forall_congr' fun i ↦ imp_congr_right fun _ ↦ (e i).isZero_iff.symm)
  exact (FiniteLocallyFreeSheaf.FixedRank.exists_iso_iff_exists_tilde _ r).symm.trans ⟨
    fun ⟨E, ⟨iso⟩⟩ ↦ ⟨E, ⟨iso ≪≫ (e q).symm⟩⟩,
    fun ⟨E, ⟨iso⟩⟩ ↦ ⟨E, ⟨iso ≪≫ e q⟩⟩⟩

/-- The image of a morphism into the affine base of a bounded above complex of finite
projectives lies in its single-degree rank locus exactly when the homology of the pulled-back
sheaf complex is finite locally free of the specified rank in that degree and zero elsewhere. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff_homology
    {S : Scheme.{u}} (g : S ⟶ Spec A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (b : ℤ) [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (q : ℤ) (r : ℕ) :
    let P := (((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
      (pullback g).mapHomologicalComplex (.up ℤ)).obj K)
    Set.range g ⊆ K.singleDegreeHomologyRankLocus q r ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank S r, Nonempty (E.obj.obj ≅ P.homology q)) ∧
      ∀ i : ℤ, i ≠ q → IsZero (P.homology i) := by
  let P := (((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
    (pullback g).mapHomologicalComplex (.up ℤ)).obj K)
  let D (i : ℤ) := P.homology i
  let W := K.singleDegreeHomologyRankLocus q r
  let 𝒰 := S.affineOpenCover
  have chart (i : 𝒰.I₀) : Set.range (𝒰.f i ≫ g) ⊆ W ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (𝒰.X i)) r,
        Nonempty (E.obj.obj ≅ (pullback (𝒰.f i)).obj (D q))) ∧
      ∀ j : ℤ, j ≠ q → IsZero ((pullback (𝒰.f i)).obj (D j)) :=
    range_subset_singleDegreeHomologyRankLocus_iff_affineChart g K b hfin hproj q r
      (𝒰.f i)
  constructor
  · intro h
    have h𝒰 (i : 𝒰.I₀) := (chart i).mp (by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp]
      exact (Set.range_comp_subset_range (𝒰.f i) g).trans h)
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
        ((restrictFunctorOpensRangeIsoPullback k).app (D j))
  · rintro ⟨⟨E, ⟨iso⟩⟩, hz⟩ _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := 𝒰.covers x
    let k := 𝒰.f (𝒰.idx x)
    have h := (chart (𝒰.idx x)).mpr ⟨⟨(FiniteLocallyFreeSheaf.FixedRank.pullback k).obj E,
      ⟨eqToIso (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj]) ≪≫ (pullback k).mapIso iso⟩⟩,
      fun j hj ↦ (pullback k).map_isZero (hz j hj)⟩
    exact h ⟨y, by rw [Scheme.Hom.comp_apply, hy]⟩

/-- Given a bounded finite projective complex concentrated in nonnegative degrees, a comparison
of the pulled-back complex's homology with the higher direct images of a module identifies the
image condition with fixed rank and vanishing of those higher direct images. Only the comparison
over the chosen base is needed. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff_higherDirectImage_fixedRank
    {S X : Scheme.{u}} (g : S ⟶ Spec A) {f : X ⟶ S} (M : X.Modules)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ) [K.IsStrictlyGE 0] [K.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite A (K.X i)) (hproj : ∀ i, Module.Projective A (K.X i))
    (hmodel : ∀ j : ℕ, Nonempty
      (((((tilde.functor A).mapHomologicalComplex (.up ℤ) ⋙
        (pullback g).mapHomologicalComplex (.up ℤ)).obj K).homology (j : ℤ)) ≅
        (f.higherDirectImage j).obj M)) (q r : ℕ) :
    Set.range g ⊆ K.singleDegreeHomologyRankLocus (q : ℤ) r ↔
      (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
        Nonempty (E.obj.obj ≅ (f.higherDirectImage q).obj M)) ∧
      ∀ j : ℕ, j ≠ q → IsZero ((f.higherDirectImage j).obj M) := by
  let L := ((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K
  let P := ((pullback g).mapHomologicalComplex (.up ℤ)).obj L
  let e (j : ℕ) := (hmodel j).some
  refine (range_subset_singleDegreeHomologyRankLocus_iff_homology g K b hfin hproj q r).trans ?_
  constructor
  · rintro ⟨⟨E, ⟨iso⟩⟩, hz⟩
    exact ⟨⟨E, ⟨iso ≪≫ e q⟩⟩, fun j hj ↦ (hz j (by exact_mod_cast hj)).of_iso (e j).symm⟩
  · rintro ⟨⟨E, ⟨iso⟩⟩, hz⟩
    refine ⟨⟨E, ⟨iso ≪≫ (e q).symm⟩⟩, fun i hi ↦ ?_⟩
    by_cases h : 0 ≤ i
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact (hz j (by exact_mod_cast hi)).of_iso (e j)
    · exact CochainComplex.isZero_of_isGE P 0 i (lt_of_not_ge h)

/-- For a bounded finite projective model concentrated in nonnegative degrees, the image of a
Cartesian base change lies in the single-degree rank locus exactly when the corresponding higher
direct image is finite locally free of that rank and all other higher direct images vanish. -/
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
      ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj ((pullback g').obj M)) :=
  range_subset_singleDegreeHomologyRankLocus_iff_higherDirectImage_fixedRank g
    ((pullback g').obj M) K b hfin hproj (hmodel.nonempty_iso H) q r

/-- For a quasi-compact family with affine diagonal over a Noetherian affine base with
quasi-coherent, base-flat coefficients of finite cohomology, the points whose scheme-theoretic
fibres have cohomology of rank `r` in degree
`q` and zero in the other degrees form an open locus, equal to the rank locus of the model.
For every Cartesian base change, its image lies in that open exactly when the chosen higher
direct image is finite locally free of the given rank and the other higher direct images vanish. -/
theorem exists_open_range_subset_iff_higherDirectImage_fixedRank
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
    [IsAffineHom (Limits.pullback.diagonal (X ↘ Spec (.of R)))]
    (M : X.Modules) [M.IsQuasicoherent] (hflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfinite : ∀ n : ℕ, Module.Finite R (Cohomology M n)) (q r : ℕ) :
    ∃ W : (Spec (.of R)).Opens,
      (∀ p : Spec (.of R), p ∈ W ↔
        ∀ j : ℕ, letI := (X ↘ Spec (.of R)).fiberOverSpecResidueField p
          Module.rank ((Spec (.of R)).residueField p)
            (Cohomology ((pullback ((X ↘ Spec (.of R)).fiberι p)).obj M) j) =
              if j = q then (r : Cardinal) else 0) ∧
      (∀ {S X' : Scheme.{u}} {g : S ⟶ Spec (.of R)}
        {g' : X' ⟶ X} {f' : X' ⟶ S}, IsPullback g' f' (X ↘ Spec (.of R)) g →
        (Set.range g ⊆ W ↔
          (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
            Nonempty (E.obj.obj ≅ (f'.higherDirectImage q).obj ((pullback g').obj M))) ∧
          ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj ((pullback g').obj M)))) ∧
      ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
        K.IsStrictlyGE 0 ∧ K.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
        K.ComputesHigherDirectImages (X ↘ Spec (.of R)) M ∧
        W.carrier = K.singleDegreeHomologyRankLocus (q : ℤ) r := by
  obtain ⟨K, b, h₀, hb, hK, hmodel⟩ :=
    exists_finite_projective_complex_higherDirectImage M hflat hfinite
  let : K.IsStrictlyGE 0 := h₀
  let : K.IsStrictlyLE b := hb
  have hfin (i : ℤ) : Module.Finite R (K.X i) := (hK i).1
  have hproj (i : ℤ) : Module.Projective R (K.X i) := (hK i).2
  have : QuasiSeparated (X ↘ Spec (.of R)) := ⟨inferInstance⟩
  refine ⟨⟨K.singleDegreeHomologyRankLocus (q : ℤ) r,
      K.isOpen_singleDegreeHomologyRankLocus 0 b hfin hproj q r⟩,
    ?_, ?_, K, b, h₀, hb, hK, hmodel, rfl⟩
  · intro p
    exact mem_singleDegreeHomologyRankLocus_iff_rank_cohomology_fiber
      (A := .of R) _ M K hmodel p q r
  · intro S X' g g' f' H
    exact range_subset_singleDegreeHomologyRankLocus_iff_of_isPullback H M K b hfin hproj hmodel q r

/-- For a proper family over a Noetherian affine base with finitely presented, base-flat
coefficients, the points whose scheme-theoretic fibres have cohomology of rank `r` in degree
`q` and zero in the other degrees form an open locus, equal to the rank locus of the model.
For every Cartesian base change, its image lies in that open exactly when the chosen higher
direct image is finite locally free of the given rank and the other higher direct images vanish. -/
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
      (∀ {S X' : Scheme.{u}} {g : S ⟶ Spec (.of R)}
        {g' : X' ⟶ X} {f' : X' ⟶ S}, IsPullback g' f' (X ↘ Spec (.of R)) g →
        (Set.range g ⊆ W ↔
          (∃ E : FiniteLocallyFreeSheaf.FixedRank S r,
            Nonempty (E.obj.obj ≅ (f'.higherDirectImage q).obj ((pullback g').obj M))) ∧
          ∀ j : ℕ, j ≠ q → IsZero ((f'.higherDirectImage j).obj ((pullback g').obj M)))) ∧
      ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ),
        K.IsStrictlyGE 0 ∧ K.IsStrictlyLE b ∧
        (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
        K.ComputesHigherDirectImages (X ↘ Spec (.of R)) M ∧
        W.carrier = K.singleDegreeHomologyRankLocus (q : ℤ) r := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  exact exists_open_range_subset_iff_higherDirectImage_fixedRank M hflat
    (finite_cohomology_of_isProper R M) q r

end TauCeti.AlgebraicGeometry
