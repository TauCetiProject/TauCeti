/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.CategoryTheory.Sites.ComparableTopologies
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact

/-!
# Points of fpqc and fppf covers and restriction to the étale site

Every point of a scheme lies in the image of some member of any fpqc covering sieve.
This applies in particular to fppf covering sieves. Zariski coverings are fppf coverings
since open immersions are flat and locally of finite presentation.

The étale topology is coarser than the fppf topology, since étale morphisms are flat and locally
of finite presentation, and hence also coarser than the fpqc topology. So on the big site
`Over S` of a scheme `S` the identity functor is continuous from the étale to the fppf and to the
fpqc topology, and Mathlib's `sheafPushforwardContinuous` regards fppf and fpqc sheaves on
`Over S` as étale sheaves. The forgetful functor `S.Etale ⥤ Over S` from the small étale site is
therefore also continuous for the fpqc topology on `Over S`, so a sheaf on the big fpqc site over
`S` restricts to a sheaf on the small étale site of `S`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ofArrows_mem_fpqcTopology`: a single flat, surjective and
  quasi-compact morphism generates an fpqc covering sieve.
* `TauCeti.AlgebraicGeometry.Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage`: every fpqc covering
  sieve contains an fpqc covering family of flat morphisms.
* `TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology`: the flat arrows of
  an fpqc covering sieve are jointly surjective on points.
* `TauCeti.AlgebraicGeometry.Scheme.exists_flat_isPullback_of_mem_fpqcTopology`: refine a family
  of pullback squares over an fpqc covering sieve to one over a small flat covering family.
* `TauCeti.AlgebraicGeometry.Scheme.exists_spec_ofArrows_mem_fpqcTopology`: every fpqc covering
  sieve contains a small flat covering family of affine schemes.
* `TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology`: fpqc covering sieves
  and families are jointly surjective on points.
* `AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fppfTopology`: fppf covering sieves of a
  scheme are jointly surjective.
* `TauCeti.AlgebraicGeometry.Scheme.exists_field_of_mem_fpqcTopology`: an fpqc covering sieve of the
  spectrum of a field `K` contains `Spec L ⟶ Spec K` for some field extension `L` of `K`.
* `TauCeti.AlgebraicGeometry.Scheme.exists_isOpenMap_mem_range_of_mem_fppfTopology`: the open maps
  in an fppf covering sieve are jointly surjective on points.
* `AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology`: Zariski coverings are fppf
  coverings.
* `AlgebraicGeometry.Scheme.ofArrows_opens_mem_fppfTopology`: the inclusions of an open cover
  generate an fppf covering sieve.
* `AlgebraicGeometry.Scheme.etaleTopology_le_fppfTopology`: étale coverings are fppf coverings.
* the instances `(𝟭 (Over S)).IsContinuous (etaleTopology.over S) (fppfTopology.over S)` and
  `(𝟭 (Over S)).IsContinuous (etaleTopology.over S) (fpqcTopology.over S)`.
* `AlgebraicGeometry.Scheme.restrictSmallEtale S`: the restriction functor from sheaves on the big
  fpqc site over `S` to sheaves on the small étale site of `S`.
* `AlgebraicGeometry.Scheme.isSheaf_fpqcTopology_over_of_isSheafFor_singleton`: a presheaf of sets
  on the big site `Over S` is an fpqc sheaf once it is a Zariski sheaf and satisfies the sheaf
  condition for every flat surjective morphism of affine `S`-schemes (Stacks, Tag 022H).
* `AlgebraicGeometry.Scheme.Hom.isSheafFor_singleton_counit_fpqc`: an fpqc sheaf satisfies the
  sheaf condition along base changes of a flat, surjective, quasi-compact morphism.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe v u

/-- A single flat, surjective and quasi-compact morphism generates an fpqc covering sieve. -/
theorem Hom.ofArrows_mem_fpqcTopology {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f]
    [QuasiCompact f] : Sieve.ofArrows (fun _ : Unit ↦ X) (fun _ ↦ f) ∈ fpqcTopology Y := by
  rw [Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
  exact Precoverage.generate_mem_toGrothendieck f.singleton_mem_fpqcPrecoverage

/-- Fpqc covering families admit small refinements. -/
instance fpqcPrecoverage_small : Precoverage.Small.{u} fpqcPrecoverage.{u} := by
  -- Use the smallness instance for the precoverage associated to flat morphisms.
  change Precoverage.Small.{u} (propQCPrecoverage (show MorphismProperty Scheme.{u} from @Flat))
  infer_instance

/-- Every fpqc covering sieve contains an fpqc covering family of flat morphisms. The other arrows
of the sieve need not be flat. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage
    {X : Scheme.{u}} {S : Sieve X} (hS : S ∈ fpqcTopology X) :
    ∃ (ι : Type u) (Y : ι → Scheme.{u}) (g : ∀ i, Y i ⟶ X), (∀ i, Flat (g i)) ∧ (∀ i, S (g i)) ∧
      Presieve.ofArrows Y g ∈ fpqcPrecoverage X := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨Q, hQ, hle⟩ := hS
  obtain ⟨𝒰, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hQ
  let 𝒱 := 𝒰.restrictIndexOfSmall
  have h𝒱 : 𝒱.presieve₀ ∈ propQCPrecoverage @Flat X := by
    rw [← fpqcPrecoverage]
    exact 𝒱.mem₀
  exact ⟨𝒱.I₀, 𝒱.X, 𝒱.f, fun i ↦ (propQCPrecoverage_le_precoverage _ h𝒱).2 ⟨i⟩,
    fun i ↦ hle _ _ ⟨_⟩, 𝒱.mem₀⟩

/-- Every fpqc covering sieve contains a small family of flat morphisms from affine schemes
which generates a covering sieve. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_spec_ofArrows_mem_fpqcTopology
    {X : Scheme.{u}} {S : Sieve X} (hS : S ∈ fpqcTopology X) :
    ∃ (ι : Type u) (R : ι → CommRingCat.{u}) (g : ∀ i, Spec (R i) ⟶ X),
      (∀ i, Flat (g i)) ∧ (∀ i, S (g i)) ∧
        Sieve.ofArrows (fun i ↦ Spec (R i)) g ∈ fpqcTopology X := by
  obtain ⟨κ, Y, f, hflat, hf, hcover⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage hS
  let V (k : κ) := (Y k).affineOpenCover
  refine ⟨Σ k, (V k).I₀, fun i ↦ (V i.1).X i.2, fun i ↦ (V i.1).f i.2 ≫ f i.1,
    fun _ ↦ inferInstance, fun i ↦ S.downward_closed (hf i.1) _, ?_⟩
  have h := fpqcTopology.bindOfArrows (Precoverage.generate_mem_toGrothendieck hcover)
    fun k ↦ zariskiTopology_le_fpqcTopology _ (V k).openCover.mem_grothendieckTopology
  rwa [Presieve.bindOfArrows_ofArrows] at h

open Limits in
/-- A family generating an fpqc covering sieve has a small flat refinement. Given pullback
squares over the original family, pulling them back along the factorization maps gives pullback
squares over this refinement. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_flat_isPullback_of_mem_fpqcTopology
    {X Y : Scheme.{u}} {p : X ⟶ Y} {ι : Type v} {X' Y' : ι → Scheme.{u}}
    {p' : ∀ i, X' i ⟶ Y' i} {a : ∀ i, X' i ⟶ X} {g : ∀ i, Y' i ⟶ Y}
    (hg : Sieve.ofArrows Y' g ∈ Scheme.fpqcTopology Y)
    (H : ∀ i, IsPullback (a i) (p' i) p (g i)) :
    ∃ (κ : Type u) (Z : κ → Scheme.{u}) (q : ∀ k, Z k ⟶ Y) (i : κ → ι)
      (l : ∀ k, Z k ⟶ Y' (i k)), (∀ k, Flat (q k)) ∧ Presieve.ofArrows Z q ∈ fpqcPrecoverage Y ∧
        (∀ k, q k = l k ≫ g (i k)) ∧
        ∀ k, IsPullback (pullback.fst (p' (i k)) (l k) ≫ a (i k))
          (pullback.snd (p' (i k)) (l k)) p (q k) := by
  obtain ⟨κ, Z, q, hq, hmem, hcover⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage hg
  choose i l hl using fun k ↦ (Sieve.mem_ofArrows_iff _ _ _).mp (hmem k)
  refine ⟨κ, Z, q, i, l, hq, hcover, hl, fun k ↦ ?_⟩
  rw [hl]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (H (i k))

-- The point-lifting results adapt `Scheme.exists_mem_range_of_mem_hTopology`
-- and `Scheme.jointlySurjective_of_mem_hTopology` from `Sites/Big/H.lean`.
/-- Every point of a scheme lifts along some flat arrow of any fpqc covering sieve. The other arrows
of the sieve need not be flat. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology
    {X : Scheme.{u}} {S : Sieve X} (hS : S ∈ fpqcTopology X) (x : X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), Flat g ∧ S g ∧ x ∈ Set.range g := by
  obtain ⟨ι, Y, g, hflat, hS, hg⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage hS
  rw [fpqcPrecoverage] at hg
  let P : MorphismProperty Scheme.{u} := @Flat
  have hg' : Presieve.ofArrows Y g ∈ precoverage P X := propQCPrecoverage_le_precoverage _ hg
  obtain ⟨_, _, ⟨i⟩, y, hy⟩ := JointlySurjective.exists_eq _ hg' x
  exact ⟨_, _, hflat i, hS i, y, hy⟩

/-- Every point of a scheme lifts along some arrow of any fpqc covering sieve. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology
    {X : Scheme.{u}} {S : Sieve X} (hS : S ∈ fpqcTopology X) (x : X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), S g ∧ x ∈ Set.range g :=
  have ⟨Y, g, _, hg, hx⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology hS x
  ⟨Y, g, hg, hx⟩

/-- Every family generating an fpqc covering sieve is jointly surjective on scheme points. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology
    {X : Scheme.{u}} {ι : Type v} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X}
    (hf : Sieve.ofArrows Y f ∈ fpqcTopology X) (x : X) : ∃ i, x ∈ Set.range (f i) := by
  obtain ⟨_, _, hg, y, hy⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology hf x
  obtain ⟨i, a, e⟩ := Sieve.ofArrows.exists hg
  exact ⟨i, a y, by rw [← Hom.comp_apply, ← e, hy]⟩

/-- **Fppf covers are jointly surjective.** Every point of a scheme lies in the image of some
member of any fppf covering sieve. -/
theorem exists_mem_range_of_mem_fppfTopology {T : Scheme.{u}} {S : Sieve T}
    (hS : S ∈ fppfTopology T) (t : T) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ T), S g ∧ t ∈ Set.range g :=
  TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology
    (fppfTopology_le_fpqcTopology _ hS) t

/-- Every fpqc covering sieve of the spectrum of a field `K` contains the morphism `Spec L ⟶ Spec K`
of some field extension. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_field_of_mem_fpqcTopology
    {K : Type u} [Field K] {R : Sieve (Spec (.of K))}
    (hR : R ∈ Scheme.fpqcTopology (Spec (.of K))) :
    ∃ (L : Type u) (_ : Field L) (i : K →+* L), R (Spec.map (CommRingCat.ofHom i)) := by
  obtain ⟨V, g, hg, v, -⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology hR
      (IsLocalRing.closedPoint K)
  obtain ⟨i, hi⟩ := Spec.map_surjective (V.fromSpecResidueField v ≫ g)
  refine ⟨V.residueField v, inferInstance, i.hom, ?_⟩
  rw [CommRingCat.ofHom_hom, hi]
  exact R.downward_closed hg _

/-- Every point of a scheme `T` lies in the image of an open map `g : V ⟶ T` belonging to a given
fppf covering sieve of `T`. -/
theorem _root_.TauCeti.AlgebraicGeometry.Scheme.exists_isOpenMap_mem_range_of_mem_fppfTopology
    {T : Scheme.{u}} {R : Sieve T} (hR : R ∈ Scheme.fppfTopology T) (t : T) :
    ∃ (V : Scheme.{u}) (g : V ⟶ T), IsOpenMap g ∧ R g ∧ t ∈ Set.range g := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨Q, ⟨hs, hQ⟩, hle⟩ := hR
  obtain ⟨_, _, hg, hv⟩ := hs t
  cases hg with
  | @of V g hg =>
  obtain ⟨_, _⟩ := hQ hg
  exact ⟨V, g, g.isOpenMap, hle _ _ hg, hv⟩

/-- **Zariski coverings are fppf coverings**: the big Zariski topology is coarser than the big
fppf topology, as open immersions are flat and locally of finite presentation. Combined with
`AlgebraicGeometry.Scheme.Cover.mem_grothendieckTopology`, the sieve generated by an open cover is
an fppf covering sieve. -/
theorem zariskiTopology_le_fppfTopology : zariskiTopology.{u} ≤ fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono zariskiPrecoverage_le_fppfPrecoverage

/-- The sieve generated by the inclusions of an open cover is an fppf covering sieve. -/
theorem ofArrows_opens_mem_fppfTopology {X : Scheme.{u}} {I : Type*}
    (U : I → X.Opens) (hU : ⨆ i, U i = ⊤) :
    Sieve.ofArrows _ (fun i ↦ (U i).ι) ∈ fppfTopology X :=
  zariskiTopology_le_fppfTopology _ (openCoverOfIsOpenCover _ _ (.mk hU)).mem_grothendieckTopology

/-- The sieve generated by the inclusions of an open cover is an fpqc covering sieve. -/
theorem ofArrows_opens_mem_fpqcTopology {X : Scheme.{u}} {I : Type*}
    (U : I → X.Opens) (hU : ⨆ i, U i = ⊤) :
    Sieve.ofArrows _ (fun i ↦ (U i).ι) ∈ fpqcTopology X :=
  fppfTopology_le_fpqcTopology _ (ofArrows_opens_mem_fppfTopology U hU)

/-- **Étale coverings are fppf coverings**: the big étale topology is coarser than the big fppf
topology, as étale morphisms are flat and locally of finite presentation. -/
theorem etaleTopology_le_fppfTopology : etaleTopology.{u} ≤ fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono (precoverage_mono fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩)

/-- Every sheaf on the big fppf site `Over S` is a sheaf for the étale topology, which is
coarser. -/
instance (S : Scheme.{u}) :
    (𝟭 (Over S)).IsContinuous (etaleTopology.over S) (fppfTopology.over S) :=
  TauCeti.CategoryTheory.isContinuous_id_of_le
    (GrothendieckTopology.over_mono etaleTopology_le_fppfTopology S)

/-- A sheaf on the big fpqc site over a scheme is a sheaf for the coarser fppf topology. -/
instance (S : Scheme.{u}) :
    (𝟭 (Over S)).IsContinuous (fppfTopology.over S) (fpqcTopology.over S) :=
  TauCeti.CategoryTheory.isContinuous_id_of_le
    (GrothendieckTopology.over_mono fppfTopology_le_fpqcTopology S)

/-- Every sheaf on the big fpqc site `Over S` is a sheaf for the étale topology, which is
coarser. -/
instance (S : Scheme.{u}) :
    (𝟭 (Over S)).IsContinuous (etaleTopology.over S) (fpqcTopology.over S) :=
  TauCeti.CategoryTheory.isContinuous_id_of_le <| GrothendieckTopology.over_mono
    (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology) S

/-- The forgetful functor from the small étale site of `S` to the big site `Over S` is continuous
for the small étale topology and the fpqc topology on `Over S`: it is continuous for the étale
topology on `Over S`, which is coarser than the fpqc topology. -/
instance isContinuous_etaleForget_fpqcTopology (S : Scheme.{u}) :
    (Etale.forget S).IsContinuous (smallEtaleTopology S) (fpqcTopology.over S) :=
  Functor.isContinuous_comp (Etale.forget S) (𝟭 (Over S)) (smallEtaleTopology S)
    (etaleTopology.over S) (fpqcTopology.over S)

/-- The restriction of sheaves on the big fpqc site over `S` to the small étale site of `S`, along
the forgetful functor `S.Etale ⥤ Over S`. -/
noncomputable abbrev restrictSmallEtale (S : Scheme.{u}) {A : Type*} [Category.{v} A] :
    Sheaf (fpqcTopology.over S) A ⥤ Sheaf (smallEtaleTopology S) A :=
  (Etale.forget S).sheafPushforwardContinuous A (smallEtaleTopology S) (fpqcTopology.over S)

/-- **fpqc sheaves on the big site** (Stacks, Tag 022H). A presheaf of sets on the big site
`Over S` is a sheaf for the fpqc topology if it is a sheaf for the Zariski topology and satisfies
the sheaf condition for every morphism `g : Z ⟶ Y` of affine `S`-schemes whose underlying
morphism is flat and surjective. This is Mathlib's
`AlgebraicGeometry.isSheaf_type_propQCTopology_iff` for the associated presheaf
`T ↦ Σ (h : T ⟶ S), P (T, h)` on all schemes (`CategoryTheory.Over.sigmaPresheaf`). -/
theorem isSheaf_fpqcTopology_over_of_isSheafFor_singleton {S : Scheme.{u}}
    (P : (Over S)ᵒᵖ ⥤ Type v) (hZ : Presieve.IsSheaf (zariskiTopology.over S) P)
    (hP : ∀ ⦃Y Z : Over S⦄ (g : Z ⟶ Y) [IsAffine Y.left] [IsAffine Z.left] [Flat g.left]
      [Surjective g.left], Presieve.IsSheafFor P (.singleton g)) :
    Presieve.IsSheaf (fpqcTopology.over S) P := by
  have hS (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical] :
      Presieve.IsSheaf J (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  -- Default instance search does not match Mathlib's generic source-locality instance here;
  -- apply that existing instance explicitly rather than declaring a specialized copy for `Flat`.
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  rw [Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _ (hS _), fpqcTopology_eq_propQCTopology]
  refine (isSheaf_type_propQCTopology_iff (P := @Flat) _).2 ⟨?_, fun {R R'} f hf hs ↦ ?_⟩
  · rwa [← Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _ (hS _)]
  · have : Flat (Spec.map f) := hf
    rw [Presieve.isSheafFor_iff_generate, ← Presieve.ofArrows_pUnit.{0}]
    refine Over.isSheafFor_sigmaPresheaf (Sieve.ofArrows _ fun _ ↦ Spec.map f) ?_ fun h ↦ ?_
    · refine GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fpqcTopology) _ _ ?_
      rw [Sieve.ofArrows, Presieve.ofArrows_pUnit, fpqcTopology_eq_propQCTopology]
      exact (Spec.map f).generate_singleton_mem_propQCTopology (P := @Flat) inferInstance
    · -- Over `(Spec R, h)`, the sieve is generated by the single morphism `Spec.map f` over `S`.
      let g : Over.mk (Spec.map f ≫ h) ⟶ Over.mk h := Over.homMk (Spec.map f) rfl
      have hsieve :
          (Sieve.overEquiv (Over.mk h)).symm (Sieve.ofArrows _ fun _ : PUnit.{1} ↦ Spec.map f) =
            Sieve.ofArrows _ fun _ : PUnit.{1} ↦ g :=
        (Sieve.overEquiv _).symm_apply_eq.mpr
          (Sieve.overEquiv_ofArrows (fun _ : PUnit.{1} ↦ Over.mk (Spec.map f ≫ h)) fun _ ↦ g).symm
      rw [hsieve, Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.ofArrows_pUnit]
      have : IsAffine (Over.mk h).left := inferInstanceAs (IsAffine (Spec R))
      have : IsAffine (Over.mk (Spec.map f ≫ h)).left := inferInstanceAs (IsAffine (Spec R'))
      have : Flat g.left := inferInstanceAs (Flat (Spec.map f))
      have : Surjective g.left := inferInstanceAs (Surjective (Spec.map f))
      exact hP g

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Limits Opposite

universe v u

variable {S S' : Scheme.{u}} (p : S' ⟶ S)

/-- An fpqc sheaf satisfies the sheaf condition for base changes of a flat, surjective,
quasi-compact morphism. -/
theorem isSheafFor_singleton_counit_fpqc [Surjective p] [Flat p] [QuasiCompact p]
    {F : (Over S)ᵒᵖ ⥤ Type v} (hF : Presieve.IsSheaf (fpqcTopology.over S) F) (T : Over S) :
    Presieve.IsSheafFor F (.singleton ((Over.mapPullbackAdj p).counit.app T)) := by
  rw [← Presieve.ofArrows_pUnit.{0}]
  apply hF.isSheafFor_ofArrows_over
  apply Precoverage.generate_mem_toGrothendieck
  rw [Presieve.ofArrows_pUnit, Over.mapPullbackAdj_counit_app]
  exact (pullback.fst T.hom p).singleton_mem_fpqcPrecoverage

end AlgebraicGeometry.Scheme.Hom
