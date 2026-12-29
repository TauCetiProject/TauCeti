/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Realization
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.FramedTorus
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Incidence
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.StructureChange

/-!
# Perturbing `J` to make all curves of a configuration regular

Let `X` be a closed four-manifold with an almost complex structure `J` compatible with a two-form
`σ`, and let `y i` be finitely many distinct points of `X`. Taubes's count of the curves through the
points is defined when two conditions hold for every component `S` of the configurations it counts:

* if `S` is a torus of square zero, its normal operator is nondegenerate on all finite covers
  (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`);
* otherwise the normal Cauchy–Riemann operator of `S`, together with the evaluation at the points
  on `S`, is bijective, so that the sign `TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign`
  of `S` is nonzero. This requires the number of these points to be half the index
  `[S] · [S] - κ · [S]`.

This file shows that both conditions can be achieved at once for finitely many pairwise disjoint
embedded `J`-holomorphic images, by a `C^∞`-small change of `J` among the structures compatible with
`σ`. The new structure equals `J` on the images and outside a given neighbourhood of them, so the
images do not move. A configuration in a class `A` whose components have multiplicity one and the
right numbers of points then has weight `1` or `-1` in the count for the new structure.

Only the given images are made regular. The new structure may have further pseudoholomorphic curves,
about which nothing is claimed.

## Proof

One image is made regular by `TauCeti.NormallyFramedTorus.`
`exists_compatible_mem_nhds_isNondegenerateOnCovers` or by `TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero`. For several images the structure is
changed near one image at a time, away from the others. This keeps the images already treated
regular, since both conditions depend only on the structure near the image
(`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_eventuallyEq`,
`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_congr`). The index of the images does not
change, by the adjunction formula
(`TauCeti.SmoothAlmostComplexStructure.intersectionForm_canonicalClass_congr`).

## Main results

* `TauCeti.IsEmbeddedPseudoholomorphicImage.exists_compatible_mem_nhds_regular`: the perturbation
  for one image.
* `TauCeti.exists_compatible_mem_nhds_forall_regular`: the perturbation for finitely many disjoint
  images.
* `TauCeti.exists_compatible_mem_nhds_isUnit_prod_embeddedCurveWeight`: a configuration with
  components of multiplicity one and of the expected dimension can be made to count with weight
  `1` or `-1`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2.
-/

public section

noncomputable section

open Bundle Set Module Function TopologicalSpace TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {σ : SmoothTwoForm I X}

variable [CompactSpace X] (hE : finrank ℝ E = 4)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "B[" J "]" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

variable {κ : Type*}
  (e : κ → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : κ → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (e i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
  {P : Type*} [Finite P] {y : P → X}

include hcover

/-- **One image can be made regular.** Let `J` be compatible with `σ`, let `S` be an embedded
`J`-holomorphic image in a closed four-manifold and `y i` finitely many distinct points. In every
`C^∞` neighbourhood `𝒰` of `J` there is a structure `J'` compatible with `σ`, equal to `J` on `S`
and outside a given neighbourhood `O` of `S`, for which `S` is regular: every framed torus with
image `S` is nondegenerate on all finite covers, and if `S` is not a square-zero torus image and
the number of the points on `S` is half the index `[S] · [S] - κ · [S]`, then `S` has nonzero sign
through them. -/
theorem IsEmbeddedPseudoholomorphicImage.exists_compatible_mem_nhds_regular {S : Set X}
    (hS : IsEmbeddedPseudoholomorphicImage J S) (h₀ : σ.Compatible J) {O : Set X} (hO : IsOpen O)
    (hSO : S ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding = S →
        T.IsNondegenerateOnCovers) ∧
      (S ∉ squareZeroTorusImages J B[J] →
        2 * ({i | y i ∈ S}.ncard : ℤ) = B[J] (embeddedCurveClass J S) (embeddedCurveClass J S) -
          B[J] (J.canonicalClass G' hE) (embeddedCurveClass J S) →
        J'.pointIncidenceSign hE y S ≠ 0) := by
  intro 𝒰 h𝒰
  let := frameTopology e U hU
  by_cases hT : S ∈ squareZeroTorusImages J B[J]
  · obtain ⟨T, rfl⟩ := (mem_squareZeroTorusImages_iff_exists_normallyFramedTorus _ hE).1 hT
    obtain ⟨J', hJ', hσ, hJO, hJS, T', hr, hT'⟩ :=
      T.exists_compatible_mem_nhds_isNondegenerateOnCovers e U hU hcover h₀ hO hSO 𝒰 h𝒰
    exact ⟨J', hJ', hσ, hJO, hJS, fun T'' hr' ↦
      (NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq (hr'.trans hr.symm)).2 hT',
      fun h ↦ absurd hT h⟩
  -- No framed torus has image `S`, for any structure equal to `J` on `S`.
  have key (J' : SmoothAlmostComplexStructure I X)
      (hJS : ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) (T : NormallyFramedTorus J' hE)
      (hr : range T.toSmoothEmbedding = S) : T.IsNondegenerateOnCovers :=
    absurd ((mem_squareZeroTorusImages_congr hJS).1
      ((mem_squareZeroTorusImages_iff_exists_normallyFramedTorus _ hE).2 ⟨T, hr⟩)) hT
  by_cases hd : 2 * ({i | y i ∈ S}.ncard : ℤ) =
      B[J] (embeddedCurveClass J S) (embeddedCurveClass J S) -
        B[J] (J.canonicalClass G' hE) (embeddedCurveClass J S)
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    choose x hx using fun i : {i // y i ∈ range C.toFun} ↦ i.property
    have hx' : C.toFun ∘ x = fun i : {i // y i ∈ range C.toFun} ↦ y i := funext hx
    have hxi : Injective x := fun i j hij ↦
      Subtype.ext (hy ((hx i).symm.trans ((congrArg C.toFun hij).trans (hx j))))
    rw [embeddedCurveClass_range, Set.ncard_ofPred] at hd
    obtain ⟨J', hJ', hσ, hJO, hJS, hne⟩ :=
      C.exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero G' hE e U hU hcover h₀ hO hSO
        hxi hd 𝒰 h𝒰
    refine ⟨J', hJ', hσ, hJO, hJS, key J' hJS, fun _ _ ↦ ?_⟩
    rwa [pointIncidenceSign_def, ← hx']
  · exact ⟨J, mem_of_mem_nhds h𝒰, h₀, by simp, by simp, key J (by simp),
      fun _ h ↦ absurd h hd⟩

variable {ι : Type*} [Finite ι] {S : ι → Set X}

/-- The perturbation of finitely many disjoint images, for the images indexed by a finite set `s`.
The structure is not changed on the other images either. -/
private theorem exists_compatible_mem_forall_mem_regular
    (hS : ∀ i, IsEmbeddedPseudoholomorphicImage J (S i)) (hd : Pairwise (Disjoint on S))
    (h₀ : σ.Compatible J) {O : Set X} (hO : IsOpen O) (hSO : ∀ i, S i ⊆ O) (hy : Injective y)
    (s : Finset ι) :
    letI := frameTopology e U hU
    ∀ 𝒰, IsOpen 𝒰 → J ∈ 𝒰 → ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ i, (∀ z ∈ S i, J'.toEndomorphism z = J.toEndomorphism z) ∧ (i ∈ s →
        (∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding = S i →
          T.IsNondegenerateOnCovers) ∧
        (S i ∉ squareZeroTorusImages J B[J] →
          2 * ({p | y p ∈ S i}.ncard : ℤ) =
            B[J] (embeddedCurveClass J (S i)) (embeddedCurveClass J (S i)) -
              B[J] (J.canonicalClass G' hE) (embeddedCurveClass J (S i)) →
          J'.pointIncidenceSign hE y (S i) ≠ 0)) := by
  classical
  intro 𝒰 h𝒰 hJ𝒰
  let := frameTopology e U hU
  induction s using Finset.induction_on with
  | empty => exact ⟨J, hJ𝒰, h₀, by simp, by simp⟩
  | insert i s his ih =>
    obtain ⟨J₁, hJ₁𝒰, hσ₁, hO₁, hS₁⟩ := ih
    -- Separate the `i`-th image from the others, and change `J₁` only near the `i`-th image.
    obtain ⟨Vi, V', hVi, hV', hSVi, hSV', hVd⟩ := SeparatedNhds.of_isCompact_isCompact
      (hS i).isCompact ((toFinite {j | j ≠ i}).isCompact_biUnion fun j _ ↦ (hS j).isCompact)
      (disjoint_iUnion₂_right.2 fun j hj ↦ hd (Ne.symm hj))
    have hJi := (hS₁ i).1
    have hoJ := hσ₁.tames.orientation_congr h₀.tames hE
    obtain ⟨J₂, hJ₂𝒰, hσ₂, hO₂, hJ₂i, hT₂, hne₂⟩ :=
      ((isEmbeddedPseudoholomorphicImage_congr hJi).2 (hS i)).exists_compatible_mem_nhds_regular
        hE G' e U hU hcover hσ₁ (hO.inter hVi) (subset_inter (hSO i) hSVi) hy 𝒰
        (h𝒰.mem_nhds hJ₁𝒰)
    refine ⟨J₂, hJ₂𝒰, hσ₂, fun z hz ↦ (hO₂ z fun h ↦ hz h.1).trans (hO₁ z hz), fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · -- The index of the `i`-th image for `J₁` is that for `J`.
      rw [mem_squareZeroTorusImages_congr hJi, embeddedCurveClass_congr hJi, hoJ,
        intersectionForm_canonicalClass_congr G' hE hoJ (hS j) hJi] at hne₂
      exact ⟨fun z hz ↦ (hJ₂i z hz).trans (hJi z hz), fun _ ↦ ⟨hT₂, hne₂⟩⟩
    · -- Near the `j`-th image `J₂` is `J₁`, so both conditions are unchanged.
      have hSjV' : S j ⊆ V' := fun z hz ↦ hSV' (mem_biUnion hj hz)
      have hJV' (z : X) (hz : z ∈ V') : J₂.toEndomorphism z = J₁.toEndomorphism z :=
        hO₂ z fun h ↦ hVd.le_bot ⟨h.2, hz⟩
      have hnear : ∀ᶠ z in 𝓝ˢ (S j), J₂.toEndomorphism z = J₁.toEndomorphism z :=
        Filter.mem_of_superset (hV'.mem_nhdsSet.2 hSjV') hJV'
      refine ⟨fun z hz ↦ (hJV' z (hSjV' hz)).trans ((hS₁ j).1 z hz), fun hjs ↦ ?_⟩
      obtain ⟨hT₁, hne₁⟩ := (hS₁ j).2 ((Finset.mem_insert.1 hjs).resolve_left hj)
      refine ⟨fun T hr ↦ ?_, fun hj₀ hjd ↦ ?_⟩
      · obtain ⟨T₁, hΛ, hr₁, hν, hμ⟩ := T.exists_torusCoeff_eq_of_eventuallyEq (J' := J₁)
          (hr ▸ hnear.mono fun _ ↦ Eq.symm)
        exact (NormallyFramedTorus.isNondegenerateOnCovers_iff_of_torusCoeff_eq hΛ hν hμ).1
          (hT₁ T₁ (hr₁.trans hr))
      · rw [pointIncidenceSign_congr hnear]
        exact hne₁ hj₀ hjd

/-- **Finitely many disjoint images can be made regular at once.** Let `J` be compatible with `σ`,
let `S i` be finitely many pairwise disjoint embedded `J`-holomorphic images in a closed
four-manifold and `y p` finitely many distinct points. In every `C^∞` neighbourhood `𝒰` of `J` there
is a structure `J'` compatible with `σ`, equal to `J` on the `S i` and outside a given neighbourhood
`O` of them, for which every `S i` is regular: every framed torus with image `S i` is nondegenerate
on all finite covers, and if `S i` is not a square-zero torus image and the number of the points on
`S i` is half the index `[S i] · [S i] - κ · [S i]`, then `S i` has nonzero sign through them. The
`C^∞` topology `TauCeti.SmoothAlmostComplexStructure.frameTopology` is formed with any family of
trivializations `e i` over open sets `U i` covering `X`. -/
theorem exists_compatible_mem_nhds_forall_regular
    (hS : ∀ i, IsEmbeddedPseudoholomorphicImage J (S i)) (hd : Pairwise (Disjoint on S))
    (h₀ : σ.Compatible J) {O : Set X} (hO : IsOpen O) (hSO : ∀ i, S i ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ i, (∀ z ∈ S i, J'.toEndomorphism z = J.toEndomorphism z) ∧
        (∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding = S i →
          T.IsNondegenerateOnCovers) ∧
        (S i ∉ squareZeroTorusImages J B[J] →
          2 * ({p | y p ∈ S i}.ncard : ℤ) =
            B[J] (embeddedCurveClass J (S i)) (embeddedCurveClass J (S i)) -
              B[J] (J.canonicalClass G' hE) (embeddedCurveClass J (S i)) →
          J'.pointIncidenceSign hE y (S i) ≠ 0) := by
  intro 𝒰 h𝒰
  let := frameTopology e U hU
  have := Fintype.ofFinite ι
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  obtain ⟨J', hJ', hσ, hJO, h⟩ := exists_compatible_mem_forall_mem_regular hE G' e U hU hcover
    hS hd h₀ hO hSO hy Finset.univ 𝒰' ho hJ𝒰'
  exact ⟨J', h𝒰' hJ', hσ, hJO, fun i ↦ ⟨(h i).1, (h i).2 (Finset.mem_univ i)⟩⟩

/-- **Configurations of the expected dimension can be made to count.** Let `J` be compatible with
`σ`, let `y p` be finitely many distinct points of the closed four-manifold `X`, and let `l` be a
configuration of embedded `J`-holomorphic images through the points in the class `A`, with all
multiplicities one, such that every component `S` other than the square-zero tori contains exactly
`([S] · [S] - κ · [S]) / 2` of the points. In every `C^∞` neighbourhood `𝒰` of `J` there is a
structure `J'` compatible with `σ`, equal to `J` on the components and outside a given neighbourhood
`O` of them, for which `l` is still a configuration through the points in the class `A`, its framed
tori are nondegenerate on all finite covers, and its weight in Taubes's count is `1` or `-1`. -/
theorem exists_compatible_mem_nhds_isUnit_prod_embeddedCurveWeight {A : secondHomology X}
    {l : Set X →₀ ℕ}
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {p | y p ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hl₁ : ∀ S ∈ l.support, l S = 1)
    (hld : ∀ S ∈ l.support, S ∉ squareZeroTorusImages J B[J] →
      2 * ({p | y p ∈ S}.ncard : ℤ) = B[J] (embeddedCurveClass J S) (embeddedCurveClass J S) -
        B[J] (J.canonicalClass G' hE) (embeddedCurveClass J S))
    (h₀ : σ.Compatible J) {O : Set X} (hO : IsOpen O) (hlO : ∀ S ∈ l.support, S ⊆ O)
    (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ S ∈ l.support, ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
      l ∈ pointConfigurations Disjoint (embeddedCurveClass J')
        (fun S ↦ (toFinite {p | y p ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J' S} A ∧
      (∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding ∈ l.support →
        T.IsNondegenerateOnCovers) ∧
      IsUnit (l.prod (embeddedCurveWeight J' hE B[J'] fun S ↦ J'.pointIncidenceSign hE y S)) := by
  intro 𝒰 h𝒰
  obtain ⟨hlS, hlp, -⟩ := mem_compatibleConfigurations.1 (pointConfigurations_subset hl)
  obtain ⟨J', hJ', hσ, hJO, h⟩ := exists_compatible_mem_nhds_forall_regular hE G' e U hU hcover
    (S := fun S : l.support ↦ (S : Set X)) (fun S ↦ hlS S.property)
    (fun S S' hne ↦ hlp S.property S'.property (Subtype.coe_injective.ne hne)) h₀ hO
    (fun S ↦ hlO S S.property) hy 𝒰 h𝒰
  have hJS (S) (hS : S ∈ l.support) := (h ⟨S, hS⟩).1
  refine ⟨J', hJ', hσ, hJO, hJS, (mem_pointConfigurations_embeddedCurveClass_congr hJS).2 hl,
    fun T hT ↦ (h ⟨_, hT⟩).2.1 T rfl, ?_⟩
  refine IsUnit.prod_iff.2 fun S hS ↦ ?_
  rw [hl₁ S hS]
  by_cases hT : S ∈ squareZeroTorusImages J' B[J']
  · rw [embeddedCurveWeight_one_of_mem hT]
    split_ifs <;> simp
  · rw [embeddedCurveWeight_one_of_notMem hT]
    rw [hσ.tames.orientation_congr h₀.tames hE, mem_squareZeroTorusImages_congr (hJS S hS)] at hT
    have hne := (h ⟨S, hS⟩).2.2 hT (hld S hS hT)
    generalize J'.pointIncidenceSign hE y S = s at hne
    cases s <;> simp_all

end TauCeti
