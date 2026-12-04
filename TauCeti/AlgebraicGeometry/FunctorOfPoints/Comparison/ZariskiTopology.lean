/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Basic

/-!
# The algebraic Zariski topology is induced from LRS-schemes

The algebraic Zariski topology on `(CommAlgCat R)ᵒᵖ` is defined without schemes, by finite
principal-localization families whose denominators generate the unit ideal. This comparison
module shows that it agrees with the topology induced along Mathlib's relative spectrum functor
`algSpec` from the Zariski topology on LRS-schemes over `Spec R`. The comparison is not an input
to the native theory.

## Main declarations

* `TauCeti.CommAlgCat.isCoverDense_algSpec_zariskiTopology`: relative spectra are cover-dense
  among LRS-schemes over `Spec R` for the Zariski topology.
* `TauCeti.CommAlgCat.zariskiTopology_eq_induced`: the algebraic Zariski topology is the topology
  induced along `algSpec`.
* `TauCeti.CommAlgCat.isContinuous_algSpec_zariskiTopology`,
  `TauCeti.CommAlgCat.isDenseSubsite_algSpec_zariskiTopology`: `algSpec` is continuous, and the
  algebraic Zariski site is a dense subsite of LRS-schemes over `Spec R`.

## References

* [The Stacks Project, Tag 020W](https://stacks.math.columbia.edu/tag/020W), the big Zariski site.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- The relative spectrum of the principal localization `A ⟶ A[1/g]` is the morphism
`Spec A[1/g] ⟶ Spec A` induced by the algebra map. -/
theorem algSpec_map_principalLocalizationMap_op_left (A : CommAlgCat.{u} R) (g : A) :
    ((algSpec (CommRingCat.of R)).map (principalLocalizationMap A g).op).left =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) := by
  rw [algSpec_map_left]
  congr 1
  ext a
  exact principalLocalizationMap_apply A g a

/-- The range of `Spec A[1/g] ⟶ Spec A` is the basic open set `D(g)`. -/
theorem range_algSpec_map_principalLocalizationMap_op_left (A : CommAlgCat.{u} R) (g : A) :
    Set.range ((algSpec (CommRingCat.of R)).map (principalLocalizationMap A g).op).left =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) := by
  rw [algSpec_map_principalLocalizationMap_op_left]
  -- The underlying map of `Spec.map φ` is `PrimeSpectrum.comap φ` by definition.
  exact PrimeSpectrum.localization_away_comap_range (Localization.Away g) g

end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable (R : Type u) [CommRing R]

/-- Relative spectra are cover-dense among schemes over `Spec R` for the Zariski topology. -/
instance isCoverDense_algSpec_zariskiTopology :
    (algSpec (CommRingCat.of R)).IsCoverDense
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) :=
  isCoverDense_algSpec_of_le R le_rfl

variable {R}

/-- A sieve `S` on `A` contains `f : Y ⟶ op A` iff the sieve on `Spec A` underlying its image
along `algSpec` contains the underlying scheme morphism of `algSpec.map f`. -/
theorem mem_iff_overEquiv_functorPushforward_algSpec {A : CommAlgCat.{u} R} (S : Sieve (op A))
    {Y : (CommAlgCat.{u} R)ᵒᵖ} (f : Y ⟶ op A) :
    S f ↔ Sieve.overEquiv _ (S.functorPushforward (algSpec (CommRingCat.of R)))
      ((algSpec (CommRingCat.of R)).map f).left := by
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [← Sieve.overEquiv_symm_iff, OrderIso.symm_apply_apply]
  conv_lhs => rw [← (Sieve.fullyFaithfulFunctorGaloisCoinsertion
    (algSpec (CommRingCat.of R)) (op A)).u_l_eq S]
  rw [Sieve.functorPullback_apply, Presieve.functorPullback_mem]

/-- The image along `algSpec` of an algebraic Zariski covering sieve covers in the Zariski topology
on LRS-schemes over `Spec R`. -/
theorem functorPushforward_algSpec_mem_of_mem_zariskiTopology {A : CommAlgCat.{u} R}
    {S : Sieve (op A)} (hS : S ∈ zariskiTopology R (op A)) :
    S.functorPushforward (algSpec (CommRingCat.of R)) ∈
      Scheme.zariskiTopology.over (Spec (CommRingCat.of R))
        ((algSpec (CommRingCat.of R)).obj (op A)) := by
  obtain ⟨n, f, hf, hS⟩ := exists_away_of_mem_zariskiTopology hS
  rw [GrothendieckTopology.mem_over_iff]
  let 𝒰 := Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of A) f hf
  refine GrothendieckTopology.superset_covering _ ?_ 𝒰.openCover.mem_grothendieckTopology
  rintro Z _ ⟨Y, g, _, ⟨i⟩, rfl⟩
  have := Sieve.downward_closed _
    ((mem_iff_overEquiv_functorPushforward_algSpec S (principalLocalizationMap A (f i)).op).1
      (hS i)) g
  rwa [algSpec_map_principalLocalizationMap_op_left] at this

/-- A sieve on `A` whose image along `algSpec` covers in the Zariski topology on LRS-schemes over
`Spec R` is an algebraic Zariski covering sieve. -/
theorem mem_zariskiTopology_of_functorPushforward_algSpec_mem {A : CommAlgCat.{u} R}
    {S : Sieve (op A)}
    (hS : S.functorPushforward (algSpec (CommRingCat.of R)) ∈
      Scheme.zariskiTopology.over (Spec (CommRingCat.of R))
        ((algSpec (CommRingCat.of R)).obj (op A))) :
    S ∈ zariskiTopology R (op A) := by
  -- Each point of `Spec A` lies in a basic open `D(g)` factoring through the cover; the principal
  -- localizations at such `g` lie in `S`, and the `g` generate the unit ideal because no maximal
  -- ideal contains all of them.
  rw [GrothendieckTopology.mem_over_iff] at hS
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hS
  suffices hT : Ideal.span {g : A | S (principalLocalizationMap A g).op} = ⊤ by
    obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite _).1 hT
    refine mem_zariskiTopology_of_away_mem (fun i ↦ (s.equivFin.symm i : A)) ?_
      (fun i ↦ hsT (s.equivFin.symm i).property)
    rw [← hs]
    congr 1
    ext a
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s.equivFin.symm i).property,
      fun ha ↦ ⟨s.equivFin ⟨a, ha⟩, by simp⟩⟩
  by_contra hT
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hT
  let x : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (a := x) (𝒰.covers x) (𝒰.f (𝒰.idx x)).opensRange.is_open'
  refine hxg (hle (Ideal.subset_span
    ((mem_iff_overEquiv_functorPushforward_algSpec S (principalLocalizationMap A g).op).2 ?_)))
  rw [← IsOpenImmersion.lift_fac (𝒰.f (𝒰.idx x))
    ((algSpec (CommRingCat.of R)).map (principalLocalizationMap A g).op).left
    ((range_algSpec_map_principalLocalizationMap_op_left A g).trans_subset hgU)]
  exact Sieve.downward_closed _ (by apply h𝒰; exact Presieve.ofArrows.mk _) _

variable (R) in
/-- **The algebraic Zariski topology is induced from LRS-schemes.** A sieve on `A` covers in the
algebraic Zariski topology of `(CommAlgCat R)ᵒᵖ` iff its image along `algSpec` covers `Spec A` in
the Zariski topology on LRS-schemes over `Spec R`. -/
theorem zariskiTopology_eq_induced :
    zariskiTopology R = (algSpec (CommRingCat.of R)).inducedTopology
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) := by
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  ext ⟨A⟩ S
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  exact ⟨functorPushforward_algSpec_mem_of_mem_zariskiTopology,
    mem_zariskiTopology_of_functorPushforward_algSpec_mem⟩

variable (R)

/-- The relative spectrum functor is continuous for the algebraic Zariski topology: restricting a
Zariski sheaf on LRS-schemes over `Spec R` along `algSpec` gives an algebraic Zariski sheaf. -/
instance isContinuous_algSpec_zariskiTopology :
    (algSpec (CommRingCat.of R)).IsContinuous (zariskiTopology R)
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) := by
  rw [zariskiTopology_eq_induced]
  infer_instance

/-- The algebraic Zariski site `(CommAlgCat R)ᵒᵖ` is a dense subsite of LRS-schemes over `Spec R`
with the Zariski topology. -/
instance isDenseSubsite_algSpec_zariskiTopology :
    (algSpec (CommRingCat.of R)).IsDenseSubsite (zariskiTopology R)
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) := by
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  rw [zariskiTopology_eq_induced]
  infer_instance

end TauCeti.CommAlgCat
